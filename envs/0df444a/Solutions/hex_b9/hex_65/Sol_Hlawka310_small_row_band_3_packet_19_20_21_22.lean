-- Prove2me | solution 1 for Hlawka310.small_row_band_3_packet_19_20_21_22
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:33:22.782694+00:00
-- url     : https://prove2.me/submissions/5eea4619-ef26-4474-b69d-8b2f35052ab1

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

def smallRowParametersB3T19Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)]⟩,(9013527273129/8000000000000:ℚ),(7470335273129/8000000000000:ℚ),(-81597/125000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (85987307/1606092000:ℚ) (19025707148,19590890102)⟩,⟨powerIntervalFromScaled (951285357287231/500000000000000000:ℚ) (1004699120,1018602498), powerIntervalFromScaled (1061381827658912221/1000000000000000000:ℚ) (10913428377155,10914854759591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871839930935312221/1000000000000000000:ℚ) (8174718225953,8177178246780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (915142267526012221/1000000000000000000:ℚ) (8778254177164,8779962074860)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (19025707148,19590890102), powerIntervalFromScaled (477677323/3212184000:ℚ) (169353902566,172612350637)⟩,⟨powerIntervalFromScaled (34111964716353313/40000000000000000:ℚ) (7913715338991,7916480314174), powerIntervalFromScaled (1071601879368934721/1000000000000000000:ℚ) (11067965501446,11069644802335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143), powerIntervalFromScaled (232871063/535364000:ℚ) (1683906655958,1697983047438)⟩,⟨powerIntervalFromScaled (28010481929149313/40000000000000000:ℚ) (5923971756425,5928604155618), powerIntervalFromScaled (998932483946934721/1000000000000000000:ℚ) (9984316958763,9984340354238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1244949531293,1257129474433)⟩,⟨powerIntervalFromScaled (29773896221169313/40000000000000000:ℚ) (6480021803931,6484220455615), powerIntervalFromScaled (1045508663571934721/1000000000000000000:ℚ) (10674787576379,10675829849390)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (169353902566,172612350637), powerIntervalFromScaled (853453743/4282912000:ℚ) (316813288637,321965235811)⟩,⟨powerIntervalFromScaled (259158989481873941/250000000000000000:ℚ) (10542127493503,10542959684513), powerIntervalFromScaled (43175679256248621/40000000000000000:ℚ) (11186223201206,11188098229972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1683906655958,1697983047438), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1998521942815,2013615920599)⟩,⟨powerIntervalFromScaled (216867722362173941/250000000000000000:ℚ) (8114590428224,8117121818331), powerIntervalFromScaled (37117468242680621/40000000000000000:ℚ) (8959190175039,8960660335449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1244949531293,1257129474433), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1628950452258,1642822143575)⟩,⟨powerIntervalFromScaled (226137566787773941/250000000000000000:ℚ) (8629359809631,8631259178280), powerIntervalFromScaled (38873296741340621/40000000000000000:ℚ) (9588832671098,9589433741126)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665)⟩ ![
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (316813288637,321965235811), powerIntervalFromScaled (1154074879/5139494400:ℚ) (409082671842,415238819685)⟩,⟨powerIntervalFromScaled (263568516962738359/250000000000000000:ℚ) (10806360963869,10807614036768), powerIntervalFromScaled (214955591574183381/200000000000000000:ℚ) (11116131649463,11117890442690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1998521942815,2013615920599), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2166628300542,2182168200575)⟩,⟨powerIntervalFromScaled (219395282440488359/250000000000000000:ℚ) (8253945259878,8256310235203), powerIntervalFromScaled (181321418490623381/200000000000000000:ℚ) (8658209401302,8660071967934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1628950452258,1642822143575), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1841661274958,1856279444134)⟩,⟨powerIntervalFromScaled (227542501351513359/250000000000000000:ℚ) (8708256522670,8710054906915), powerIntervalFromScaled (188712848301763381/200000000000000000:ℚ) (9181784500912,9182954724804)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (409082671842,415238819685), powerIntervalFromScaled (1605006583/6424368000:ℚ) (514000229308,521178928495)⟩,⟨powerIntervalFromScaled (210788721591504323/200000000000000000:ℚ) (10801391279919,10802636346873), powerIntervalFromScaled (268402998537602397/250000000000000000:ℚ) (11098441735213,11100171297009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2166628300542,2182168200575), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2341985184520,2357925134488)⟩,⟨powerIntervalFromScaled (174053797471644323/200000000000000000:ℚ) (8153082196507,8155567974643), powerIntervalFromScaled (224464357820102397/250000000000000000:ℚ) (8535697509449,8537715364686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1841661274958,1856279444134), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2068329845953,2083616736348)⟩,⟨powerIntervalFromScaled (179539965434444323/200000000000000000:ℚ) (8533495870973,8535516493002), powerIntervalFromScaled (232588533459702397/250000000000000000:ℚ) (8993509127865,8994933577485)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (514000229308,521178928495), powerIntervalFromScaled (3859665103/12848736000:ℚ) (762526471867,771752478805)⟩,⟨powerIntervalFromScaled (518534144624668081/500000000000000000:ℚ) (10548579233895,10549421584374), powerIntervalFromScaled (1073302029541983139/1000000000000000000:ℚ) (11093740485311,11095462285699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2341985184520,2357925134488), powerIntervalFromScaled (232871063/428291200:ℚ) (2714597478846,2731188515981)⟩,⟨powerIntervalFromScaled (420562342765868081/500000000000000000:ℚ) (7755031416785,7757975548933), powerIntervalFromScaled (890503534020783139/1000000000000000000:ℚ) (8433161382149,8435307191964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2068329845953,2083616736348), powerIntervalFromScaled (6802222079/12848736000:ℚ) (2563961252898,2580319911695)⟩,⟨powerIntervalFromScaled (428105772980168081/500000000000000000:ℚ) (7960292109806,7963003593919), powerIntervalFromScaled (917869067877483139/1000000000000000000:ℚ) (8816716996323,8818374818100)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (762526471867,771752478805), powerIntervalFromScaled (18788821/53536400:ℚ) (1063740710949,1074937656364)⟩,⟨powerIntervalFromScaled (203424856839439257/200000000000000000:ℚ) (10252265127539,10252647032010), powerIntervalFromScaled (525718676406762769/500000000000000000:ℚ) (10763724194554,10764908692916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2714597478846,2731188515981), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (162250267834559257/200000000000000000:ℚ) (7353691259591,7357066668150), powerIntervalFromScaled (428115126057812769/500000000000000000:ℚ) (7960547673656,7963258863143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/12848736000:ℚ) (2563961252898,2580319911695), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (162250267834559257/200000000000000000:ℚ) (7353691259591,7357066668150), powerIntervalFromScaled (435646937355212769/500000000000000000:ℚ) (8167195516851,8169664503025)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1063740710949,1074937656364), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1828752886528,1843329181275)⟩,⟨powerIntervalFromScaled (377342832749/400000000000:ℚ) (9178822377753,9179996646239), powerIntervalFromScaled (517381195887631919/500000000000000000:ℚ) (10514182538758,10514970793547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (698613189/1070728000:ℚ) (4010082504046,4027242039634)⟩,⟨powerIntervalFromScaled (3624828980183/5000000000000:ℚ) (6233599362894,6237999400367), powerIntervalFromScaled (414736134674131919/500000000000000000:ℚ) (7597674512739,7600791521965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (51477517/75580800:ℚ) (4396034248939,4412949994335)⟩,⟨powerIntervalFromScaled (1372790001133/2000000000000:ℚ) (5752390262238,5757141106426), powerIntervalFromScaled (414736134674131919/500000000000000000:ℚ) (7597674512739,7600791521965)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1828752886528,1843329181275), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2816880180874,2833606564783)⟩,⟨powerIntervalFromScaled (214374770546772603/250000000000000000:ℚ) (7977888571664,7980579741230), powerIntervalFromScaled (250918057459651059/250000000000000000:ℚ) (10053928451641,10054009301233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4010082504046,4027242039634), powerIntervalFromScaled (232871063/321218400:ℚ) (5024285823610,5040471768780)⟩,⟨powerIntervalFromScaled (159203140446847603/250000000000000000:ℚ) (5152266261018,5157369735319), powerIntervalFromScaled (196384817021701059/250000000000000000:ℚ) (7013760812956,7017476015952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4396034248939,4412949994335), powerIntervalFromScaled (837540147/1070728000:ℚ) (5911785316183,5926323979200)⟩,⟨powerIntervalFromScaled (137056835186347603/250000000000000000:ℚ) (4134347947182,4139803284634), powerIntervalFromScaled (186736023399376059/250000000000000000:ℚ) (6513267894755,6517438294314)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2816880180874,2833606564783), powerIntervalFromScaled (310303069/513949440:ℚ) (3396663636011,3413845677991)⟩,⟨powerIntervalFromScaled (844352641842165279/1000000000000000000:ℚ) (7798804421865,7801699612972), powerIntervalFromScaled (940673703650589347/1000000000000000000:ℚ) (9140481041444,9141707533852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5024285823610,5040471768780), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5577241339328,5592479407994)⟩,⟨powerIntervalFromScaled (626489268841865279/1000000000000000000:ℚ) (5029999312682,5035162213602), powerIntervalFromScaled (719933139376989347/1000000000000000000:ℚ) (6170113906227,6174563494840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5911785316183,5926323979200), powerIntervalFromScaled (10700133701/12848736000:ℚ) (6759765476146,6772146441642)⟩,⟨powerIntervalFromScaled (508522565477065279/1000000000000000000:ℚ) (3701925784730,3707421965843), powerIntervalFromScaled (631183190119689347/1000000000000000000:ℚ) (5085476824831,5090613304694)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3396663636011,3413845677991), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4034556958555,4051706018587)⟩,⟨powerIntervalFromScaled (816096324385260241/1000000000000000000:ℚ) (7418318400095,7421626522153), powerIntervalFromScaled (463810357464771451/500000000000000000:ℚ) (8954707313575,8956183430431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5577241339328,5592479407994), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6161049300141,6175009158078)⟩,⟨powerIntervalFromScaled (603766010436160241/1000000000000000000:ℚ) (4764201232863,4769477870802), powerIntervalFromScaled (354781472298921451/500000000000000000:ℚ) (6039953793230,6044501915194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/12848736000:ℚ) (6759765476146,6772146441642), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7668533551011,7678052007329)⟩,⟨powerIntervalFromScaled (453461725511060241/1000000000000000000:ℚ) (3128182691395,3133614776747), powerIntervalFromScaled (295655265458021451/500000000000000000:ℚ) (4620476797626,4625805793146)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4034556958555,4051706018587), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4731218724105,4747793740863)⟩,⟨powerIntervalFromScaled (791145188362672237/1000000000000000000:ℚ) (7087435909686,7091079512752), powerIntervalFromScaled (459043755864059877/500000000000000000:ℚ) (8819800574651,8821454370976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6161049300141,6175009158078), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6775911360491,6788246222238)⟩,⟨powerIntervalFromScaled (587099940225172237/1000000000000000000:ℚ) (4572209668053,4577554760397), powerIntervalFromScaled (352719138784759877/500000000000000000:ℚ) (5988430610008,5993016584784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7668533551011,7678052007329), powerIntervalFromScaled (159992501/171316480:ℚ) (8638593488420,8644503068086)⟩,⟨powerIntervalFromScaled (401474255640372237/1000000000000000000:ℚ) (2615661289686,2620903435184), powerIntervalFromScaled (277344926241259877/500000000000000000:ℚ) (4206162096321,4211603912460)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4731218724105,4747793740863), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5487265030163,5502675462158)⟩,⟨powerIntervalFromScaled (769679724161310259/1000000000000000000:ℚ) (6806666630717,6810576872382), powerIntervalFromScaled (36487910984678687/40000000000000000:ℚ) (8736781081253,8738542692459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6775911360491,6788246222238), powerIntervalFromScaled (232871063/267682000:ℚ) (7422021435438,7432368614630)⟩,⟨powerIntervalFromScaled (576710408914110259/1000000000000000000:ℚ) (4453807069344,4459188410746), powerIntervalFromScaled (28309140439134687/40000000000000000:ℚ) (6017021596463,6021586647452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8638593488420,8644503068086), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755)⟩,⟨powerIntervalFromScaled (352753319001610259/1000000000000000000:ℚ) (2162799348543,2167749076592), powerIntervalFromScaled (20858411927418687/40000000000000000:ℚ) (3841150039296,3846640901941)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5487265030163,5502675462158), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6303275015461,6316883425844)⟩,⟨powerIntervalFromScaled (751851726480287779/1000000000000000000:ℚ) (6576249855292,6580366040595), powerIntervalFromScaled (56878565004077543/62500000000000000:ℚ) (8706668319743,8708468747364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7422021435438,7432368614630), powerIntervalFromScaled (232871063/256974720:ℚ) (8099566315933,8107547734823)⟩,⟨powerIntervalFromScaled (572785295582387779/1000000000000000000:ℚ) (4409334185094,4414727934838), powerIntervalFromScaled (44786337471108793/62500000000000000:ℚ) (6127948064601,6132430026218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10760780962855,10764485887674)⟩,⟨powerIntervalFromScaled (307091480297287779/1000000000000000000:ℚ) (1764202406246,1768777751714), powerIntervalFromScaled (30733815274258793/62500000000000000:ℚ) (3523804389883,3529295933691)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6303275015461,6316883425844), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7179795347414,7190919696017)⟩,⟨powerIntervalFromScaled (368896024887942617/500000000000000000:ℚ) (6396334106277,6400602745460), powerIntervalFromScaled (227939293398698927/250000000000000000:ℚ) (8730580628090,8732350244569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8099566315933,8107547734823), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8808726211925,8813948874675)⟩,⟨powerIntervalFromScaled (287744565955042617/500000000000000000:ℚ) (4439954303282,4445339581117), powerIntervalFromScaled (183032010886898927/250000000000000000:ℚ) (6324306130824,6328633699474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10760780962855,10764485887674), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11911428670755,11921214221279)⟩,⟨powerIntervalFromScaled (132381298624842617/500000000000000000:ℚ) (1418722006683,1422864259128), powerIntervalFromScaled (116501644713848927/250000000000000000:ℚ) (3256173693544,3261632762896)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7179795347414,7190919696017), powerIntervalFromScaled (7553774919/8565824000:ℚ) (7640909771840,7650522951870)⟩,⟨powerIntervalFromScaled (48443079989904601/62500000000000000:ℚ) (6877081731208,6880926697205), powerIntervalFromScaled (217371900987681881/250000000000000000:ℚ) (8142327313920,8144825863710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8808726211925,8813948874675), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9175216426553,9178907797275)⟩,⟨powerIntervalFromScaled (38890674706123351/62500000000000000:ℚ) (4980072090141,4985257988460), powerIntervalFromScaled (176648629374906881/250000000000000000:ℚ) (6002859526256,6007434966888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11911428670755,11921214221279), powerIntervalFromScaled (1679202277/1511616000:ℚ) (12510050652439,12523210582624)⟩,⟨powerIntervalFromScaled (17988782297692101/62500000000000000:ℚ) (1603940661159,1608329034477), powerIntervalFromScaled (99081067904156881/250000000000000000:ℚ) (2566504703796,2571721173245)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (7553774919/8565824000:ℚ) (7640909771840,7650522951870), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8117343922355,8125259613979)⟩,⟨powerIntervalFromScaled (773008607056690899/1000000000000000000:ℚ) (6849970634292,6853840860531), powerIntervalFromScaled (871267953709194409/1000000000000000000:ℚ) (8166838472830,8169307884261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9175216426553,9178907797275), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9549675234288,9551731667916)⟩,⟨powerIntervalFromScaled (630361401662990899/1000000000000000000:ℚ) (5075750063890,5080891241673), powerIntervalFromScaled (717837288237894409/1000000000000000000:ℚ) (6143736678831,6148206569205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1679202277/1511616000:ℚ) (12510050652439,12523210582624), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13124267175196,13141029974091)⟩,⟨powerIntervalFromScaled (271431571045490899/1000000000000000000:ℚ) (1471543842004,1475759776531), powerIntervalFromScaled (384353865649294409/1000000000000000000:ℚ) (2453405872496,2458557880840)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8117343922355,8125259613979), powerIntervalFromScaled (1409448743/1511616000:ℚ) (8609158546939,8615185397324)⟩,⟨powerIntervalFromScaled (771941748198291077/1000000000000000000:ℚ) (6836082774491,6839965878525), powerIntervalFromScaled (437020442853484589/500000000000000000:ℚ) (8205061962694,8207485716037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9549675234288,9551731667916), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932123516487,9932439622453)⟩,⟨powerIntervalFromScaled (640216325685391077/1000000000000000000:ℚ) (5192784903903,5197867724260), powerIntervalFromScaled (365403877256834589/500000000000000000:ℚ) (6307553784330,6311894883965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13124267175196,13141029974091), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13754123928539,13774722326280)⟩,⟨powerIntervalFromScaled (255988055302691077/1000000000000000000:ℚ) (1350170375786,1354212602704), powerIntervalFromScaled (186674280211434589/500000000000000000:ℚ) (2350873502633,2355960348802)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (1409448743/1511616000:ℚ) (8609158546939,8615185397324), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9116412954309,9120354681705)⟩,⟨powerIntervalFromScaled (96487477426930937/125000000000000000:ℚ) (6835537149523,6839420758640), powerIntervalFromScaled (175562992061509689/200000000000000000:ℚ) (8257177230815,8259538304726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932123516487,9932439622453), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10321050490850,10322581824526)⟩,⟨powerIntervalFromScaled (81459638141668437/125000000000000000:ℚ) (5329957682872,5334967100265), powerIntervalFromScaled (149103692670549689/200000000000000000:ℚ) (6495008440582,6499194388223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13754123928539,13774722326280), powerIntervalFromScaled (762384863/642436800:ℚ) (14399665725764,14424336623144)⟩,⟨powerIntervalFromScaled (30187703158943437/125000000000000000:ℚ) (1239399066769,1243268541126), powerIntervalFromScaled (72663684429509689/200000000000000000:ℚ) (2258653381688,2263675919470)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9116412954309,9120354681705), powerIntervalFromScaled (5051986501/5139494400:ℚ) (9639165085709,9640820578682)⟩,⟨powerIntervalFromScaled (386446714173246979/500000000000000000:ℚ) (6848470859208,6852342478168), powerIntervalFromScaled (110324792249065593/125000000000000000:ℚ) (8323380993853,8325661737104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10321050490850,10322581824526), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10717582807516,10721070390866)⟩,⟨powerIntervalFromScaled (332434223564046979/500000000000000000:ℚ) (5489250596294,5494168171988), powerIntervalFromScaled (95266823042303093/125000000000000000:ℚ) (6708840656068,6712839777861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14399665725764,14424336623144), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15060936539291,15089920939969)⟩,⟨powerIntervalFromScaled (113991696108896979/500000000000000000:ℚ) (1138804881135,1142504667538), powerIntervalFromScaled (44284132605878093/125000000000000000:ℚ) (2176505588564,2181466110213)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (5051986501/5139494400:ℚ) (9639165085709,9640820578682), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10176634993497,10177471581335)⟩,⟨powerIntervalFromScaled (7748490596481449/10000000000000000:ℚ) (6873949923436,6877797815591), powerIntervalFromScaled (27762462932958717/31250000000000000:ℚ) (8403888011005,8406070010853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10717582807516,10721070390866), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11122054821081,11127609139587)⟩,⟨powerIntervalFromScaled (6798353038229449/10000000000000000:ℚ) (5671788285078,5676592147574), powerIntervalFromScaled (12196203776155921/15625000000000000:ℚ) (6948489335454,6952267007527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15060936539291,15089920939969), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15737979533869,15771522479066)⟩,⟨powerIntervalFromScaled (2154439698750449/10000000000000000:ℚ) (1047962570901,1051497719338), powerIntervalFromScaled (10819427140514967/31250000000000000:ℚ) (2104207829820,2109109943850)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10176634993497,10177471581335), powerIntervalFromScaled (8853078793/8565824000:ℚ) (10727848682495,10731387841910)⟩,⟨powerIntervalFromScaled (777673491815811079/1000000000000000000:ℚ) (6910801523570,6914614849432), powerIntervalFromScaled (55956719168827317/62500000000000000:ℚ) (8500098826477,8502161314481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11122054821081,11127609139587), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11534484503714,11542217696359)⟩,⟨powerIntervalFromScaled (696590506370911079/1000000000000000000:ℚ) (5878385884846,5883050484791), powerIntervalFromScaled (50047845246427317/62500000000000000:ℚ) (7214441598709,7217959098219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15737979533869,15771522479066), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16430837097804,16469187603351)⟩,⟨powerIntervalFromScaled (203893515671711079/1000000000000000000:ℚ) (966450611516,969828024407), powerIntervalFromScaled (21198315791502317/62500000000000000:ℚ) (2041558718866,2046407222592)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (8853078793/8565824000:ℚ) (10727848682495,10731387841910), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11294511306412,11300968085920)⟩,⟨powerIntervalFromScaled (781541145335232921/1000000000000000000:ℚ) (6961366487250,6965131907188), powerIntervalFromScaled (180686901572370549/200000000000000000:ℚ) (8613722741808,8615641997834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11534484503714,11542217696359), powerIntervalFromScaled (232871063/214145600:ℚ) (11954889559969,11964915397953)⟩,⟨powerIntervalFromScaled (715146414131932921/1000000000000000000:ℚ) (6109923802690,6114419470630), powerIntervalFromScaled (164554185147990549/200000000000000000:ℚ) (7507646050054,7510859787816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16430837097804,16469187603351), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17139550872376,17182961867979)⟩,⟨powerIntervalFromScaled (193341767129332921/1000000000000000000:ℚ) (893855505096,897083796881), powerIntervalFromScaled (66627133266190549/200000000000000000:ℚ) (1988380967448,1993181714830)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11294511306412,11300968085920), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11876671480003,11886265402851)⟩,⟨powerIntervalFromScaled (786460538887376949/1000000000000000000:ℚ) (7025851601147,7029555132759), powerIntervalFromScaled (18252431820753121/20000000000000000:ℚ) (8742746656360,8744500559347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11954889559969,11964915397953), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12383287435209,12395721301283)⟩,⟨powerIntervalFromScaled (735514949044176949/1000000000000000000:ℚ) (6367345374638,6371637877119), powerIntervalFromScaled (16931675313639121/20000000000000000:ℚ) (7829105755971,7831966853511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17139550872376,17182961867979), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17864161779579,17912890050176)⟩,⟨powerIntervalFromScaled (183798074154876949/1000000000000000000:ℚ) (829776486295,832865837100), powerIntervalFromScaled (6562352688825121/20000000000000000:ℚ) (1944524450738,1949284215983)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11876671480003,11886265402851), powerIntervalFromScaled (56366732443/51394944000:ℚ) (12173578065468,12184824257705)⟩,⟨powerIntervalFromScaled (822690619784566829/1000000000000000000:ℚ) (7506569269040,7509784154014), powerIntervalFromScaled (13879888266675391/15625000000000000:ℚ) (8402693066465,8404876540370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12383287435209,12395721301283), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12600489062733,12614170709489)⟩,⟨powerIntervalFromScaled (779755974606166829/1000000000000000000:ℚ) (6938012871959,6941800485745), powerIntervalFromScaled (409009401145813/488281250000000:ℚ) (7708017632297,7711013918441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17864161779579,17912890050176), powerIntervalFromScaled (4008056491/3023232000:ℚ) (18232441255833,18283925647499)⟩,⟨powerIntervalFromScaled (212780480805166829/1000000000000000000:ℚ) (1028979690026,1032478979635), powerIntervalFromScaled (4524434673587891/15625000000000000:ℚ) (1618236853547,1622642844489)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (56366732443/51394944000:ℚ) (12173578065468,12184824257705), powerIntervalFromScaled (950273073/856582400:ℚ) (12474376818275,12487331802846)⟩,⟨powerIntervalFromScaled (826475737882596179/1000000000000000000:ℚ) (7557375565035,7560536070144), powerIntervalFromScaled (3489004488478103/3906250000000000:ℚ) (8470505538743,8472604960922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12600489062733,12614170709489), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12819695323625,12834654192020)⟩,⟨powerIntervalFromScaled (791743498965196179/1000000000000000000:ℚ) (7095313646507,7098949525915), powerIntervalFromScaled (26577939041371699/31250000000000000:ℚ) (7882302550415,7885103370925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4008056491/3023232000:ℚ) (18232441255833,18283925647499), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18604710048304,18659016177419)⟩,⟨powerIntervalFromScaled (209307300425296179/1000000000000000000:ℚ) (1004393288120,1007845353739), powerIntervalFromScaled (8978088437934199/31250000000000000:ℚ) (1599670382592,1604053456652)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12474376818275,12487331802846), powerIntervalFromScaled (57666036317/51394944000:ℚ) (12779073541172,12793794378503)⟩,⟨powerIntervalFromScaled (830529403629964771/1000000000000000000:ℚ) (7611907746533,7615009317133), powerIntervalFromScaled (4491626748420473/5000000000000000:ℚ) (8542235128597,8544244763037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12819695323625,12834654192020), powerIntervalFromScaled (232871063/205579776:ℚ) (13040908329169,13057174056050)⟩,⟨powerIntervalFromScaled (804191435875264771/1000000000000000000:ℚ) (7259843484910,7263315092839), powerIntervalFromScaled (4318967495745473/5000000000000000:ℚ) (8064091351261,8066682168637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18604710048304,18659016177419), powerIntervalFromScaled (23145421407/17131648000:ℚ) (18980973081366,19038167030593)⟩,⟨powerIntervalFromScaled (206092138420964771/1000000000000000000:ℚ) (981803409859,985211293163), powerIntervalFromScaled (1426460133405973/5000000000000000:ℚ) (1583277602277,1587640174836)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (57666036317/51394944000:ℚ) (12779073541172,12793794378503), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13087673979667,13104218263073)⟩,⟨powerIntervalFromScaled (20871313839979261/25000000000000000:ℚ) (7670203026538,7673240951531), powerIntervalFromScaled (903734284287786341/1000000000000000000:ℚ) (8617923137939,8619837056015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13040908329169,13057174056050), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13264130175885,13281732592808)⟩,⟨powerIntervalFromScaled (20427528015641761/25000000000000000:ℚ) (7431743955384,7435037993857), powerIntervalFromScaled (877550805488086341/1000000000000000000:ℚ) (8253526151899,8255891633003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (18980973081366,19038167030593), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19361235239098,19421383554068)⟩,⟨powerIntervalFromScaled (5078400612491761/25000000000000000:ℚ) (961179048536,964545915201), powerIntervalFromScaled (283544330268386341/1000000000000000000:ℚ) (1569045386896,1573389954384)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13087673979667,13104218263073), powerIntervalFromScaled (1156183141/1007744000:ℚ) (13400183823224,13418609674416)⟩,⟨powerIntervalFromScaled (839446108149495357/1000000000000000000:ℚ) (7732300041341,7735269443411), powerIntervalFromScaled (909412771883809183/1000000000000000000:ℚ) (8697612190405,8699424261348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13264130175885,13281732592808), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13489362945754,13508332077812)⟩,⟨powerIntervalFromScaled (830473867809895357/1000000000000000000:ℚ) (7611159801625,7614262184501), powerIntervalFromScaled (891767152262009183/1000000000000000000:ℚ) (8450751955151,8452875945209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19361235239098,19421383554068), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19745501365980,19808671052035)⟩,⟨powerIntervalFromScaled (200439970387595357/1000000000000000000:ℚ) (942491500859,945820631382), powerIntervalFromScaled (282056645940709183/1000000000000000000:ℚ) (1556962955355,1561292086060)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1156183141/1007744000:ℚ) (13400183823224,13418609674416), powerIntervalFromScaled (232871063/200761500:ℚ) (13716608706429,13736974771101)⟩,⟨powerIntervalFromScaled (422155485988664247/500000000000000000:ℚ) (7798238852396,7801134678187), powerIntervalFromScaled (457680808838912769/500000000000000000:ℚ) (8781346228137,8783050109470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13489362945754,13508332077812), powerIntervalFromScaled (232871063/200761500:ℚ) (13716608706429,13736974771101)⟩,⟨powerIntervalFromScaled (422155485988664247/500000000000000000:ℚ) (7798238852396,7801134678187), powerIntervalFromScaled (453221852712412769/500000000000000000:ℚ) (8655916565750,8657782062489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19745501365980,19808671052035), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (99002485215064247/500000000000000000:ℚ) (925714517500,929009298013), powerIntervalFromScaled (140414931701112769/500000000000000000:ℚ) (1547021950560,1551338275364)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T19Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T19Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (683772251018612221/1000000000000000000:ℚ) (5720119754223,5724892028876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871839930935312221/1000000000000000000:ℚ) (8174718225953,8177178246780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (829171175430312221/1000000000000000000:ℚ) (7593622148075,7596743545586)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4344872463583,4361829938932)⟩,⟨powerIntervalFromScaled (17355094363173313/40000000000000000:ℚ) (2931681238136,2937056557086), powerIntervalFromScaled (612969309061327763/1000000000000000000:ℚ) (4871298097420,4876531502351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (707103064118,715910889143), powerIntervalFromScaled (232871063/642436800:ℚ) (1139908906677,1151535406577)⟩,⟨powerIntervalFromScaled (30196272492593313/40000000000000000:ℚ) (6615554874553,6619636769968), powerIntervalFromScaled (918745131139227763/1000000000000000000:ℚ) (8829085684626,8830727350016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3250701992512,3267816324895)⟩,⟨powerIntervalFromScaled (21731148819321313/40000000000000000:ℚ) (4079624618128,4085089010642), powerIntervalFromScaled (743725457273527763/1000000000000000000:ℚ) (6472066906717,6476272280702)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4344872463583,4361829938932), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4651524291310,4668190670220)⟩,⟨powerIntervalFromScaled (260636927223678549/500000000000000000:ℚ) (3839132062795,3844623057005), powerIntervalFromScaled (599625827397739759/1000000000000000000:ℚ) (4716271476632,4721566303908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1139908906677,1151535406577), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1397817564182,1410729393528)⟩,⟨powerIntervalFromScaled (423509991058278549/500000000000000000:ℚ) (7835034483660,7837888890010), powerIntervalFromScaled (920122183088339759/1000000000000000000:ℚ) (8848538769176,8850154972054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3250701992512,3267816324895), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3691943923344,3709174525395)⟩,⟨powerIntervalFromScaled (308587734464928549/500000000000000000:ℚ) (4920496911330,4925709273031), powerIntervalFromScaled (709042874504839759/1000000000000000000:ℚ) (6033449583071,6038002519795)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4651524291310,4668190670220), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494)⟩,⟨powerIntervalFromScaled (534457731712610653/1000000000000000000:ℚ) (3982659333293,3988137070273), powerIntervalFromScaled (604490361227734721/1000000000000000000:ℚ) (4772602743370,4777876118606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1397817564182,1410729393528), powerIntervalFromScaled (232871063/535364000:ℚ) (1683906655958,1697983047438)⟩,⟨powerIntervalFromScaled (863219973518210653/1000000000000000000:ℚ) (8056224600861,8058824633444), powerIntervalFromScaled (929861033940534721/1000000000000000000:ℚ) (8986505444662,8987939238651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3691943923344,3709174525395), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422)⟩,⟨powerIntervalFromScaled (614988365219810653/1000000000000000000:ℚ) (4894894977602,4900118381794), powerIntervalFromScaled (700448398024334721/1000000000000000000:ℚ) (5926288474418,5930919223130)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5132450144233,5148472082288)⟩,⟨powerIntervalFromScaled (138496318319948941/250000000000000000:ℚ) (4198313340925,4203756724493), powerIntervalFromScaled (587136675616870989/1000000000000000000:ℚ) (4572630075005,4577975030417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1683906655958,1697983047438), powerIntervalFromScaled (232871063/513949440:ℚ) (1837627895367,1852233026081)⟩,⟨powerIntervalFromScaled (220902294725123941/250000000000000000:ℚ) (8337393019811,8339656660187), powerIntervalFromScaled (915680045500270989/1000000000000000000:ℚ) (8785835538229,8787533585367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4410188699255,4427092407267)⟩,⟨powerIntervalFromScaled (156530810195473941/250000000000000000:ℚ) (5025681400252,5030846319400), powerIntervalFromScaled (667749066410370989/1000000000000000000:ℚ) (5524234564345,5529131038943)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5132450144233,5148472082288), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5298369036922,5314118801569)⟩,⟨powerIntervalFromScaled (551990830388531291/1000000000000000000:ℚ) (4176121386491,4181569083237), powerIntervalFromScaled (23323294289580621/40000000000000000:ℚ) (4526306289734,4531665985202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/513949440:ℚ) (1837627895367,1852233026081), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1998521942815,2013615920599)⟩,⟨powerIntervalFromScaled (882041118485531291/1000000000000000000:ℚ) (8315660175415,8317950327558), powerIntervalFromScaled (36502583285044621/40000000000000000:ℚ) (8741944131916,8743699072212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4410188699255,4427092407267), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4664756619698,4681408267320)⟩,⟨powerIntervalFromScaled (615261883813431291/1000000000000000000:ℚ) (4898094413424,4903316448556), powerIntervalFromScaled (26212340069492621/40000000000000000:ℚ) (5373659236213,5378644155332)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5298369036922,5314118801569), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5467102886039,5482551001923)⟩,⟨powerIntervalFromScaled (136885712406788359/250000000000000000:ℚ) (4126764763918,4132221421017), powerIntervalFromScaled (115324476608483381/200000000000000000:ℚ) (4452808143803,4458189771216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1998521942815,2013615920599), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2166628300542,2182168200575)⟩,⟨powerIntervalFromScaled (219395282440488359/250000000000000000:ℚ) (8253945259878,8256310235203), powerIntervalFromScaled (181321418490623381/200000000000000000:ℚ) (8658209401302,8660071967934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4664756619698,4681408267320), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4926948148043,4943272401763)⟩,⟨powerIntervalFromScaled (150367677410788359/250000000000000000:ℚ) (4737610042601,4742896861231), powerIntervalFromScaled (127996724952963381/200000000000000000:ℚ) (5190011587850,5195095836957)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5467102886039,5482551001923), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5638657470941,5653773993316)⟩,⟨powerIntervalFromScaled (108136820295084323/200000000000000000:ℚ) (4051025787944,4056494477680), powerIntervalFromScaled (141952493182677397/250000000000000000:ℚ) (4353167427506,4358575890735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2166628300542,2182168200575), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2341985184520,2357925134488)⟩,⟨powerIntervalFromScaled (174053797471644323/200000000000000000:ℚ) (8153082196507,8155567974643), powerIntervalFromScaled (224464357820102397/250000000000000000:ℚ) (8535697509449,8537715364686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4926948148043,4943272401763), powerIntervalFromScaled (157715779/214145600:ℚ) (5196790608883,5212709929521)⟩,⟨powerIntervalFromScaled (116958101570984323/200000000000000000:ℚ) (4545804885354,4551158462259), powerIntervalFromScaled (155456361632577397/250000000000000000:ℚ) (4975070473737,4980258634854)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (3/32:ℚ) (63098426821,64609862790)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5638657470941,5653773993316), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5813038499144,5827793018943)⟩,⟨powerIntervalFromScaled (265732117617768081/500000000000000000:ℚ) (3949922902105,3955404352804), powerIntervalFromScaled (556708706411722651/1000000000000000000:ℚ) (4228677309677,4234114508273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2341985184520,2357925134488), powerIntervalFromScaled (6753260827/12848736000:ℚ) (2524629611762,2540920871672)⟩,⟨powerIntervalFromScaled (430075724981318081/500000000000000000:ℚ) (8014176972462,8016826065634), powerIntervalFromScaled (886375935053822651/1000000000000000000:ℚ) (8375783593070,8378000194747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5196790608883,5212709929521), powerIntervalFromScaled (9695817803/12848736000:ℚ) (5474310740116,5489745423984)⟩,⟨powerIntervalFromScaled (282634497365718081/500000000000000000:ℚ) (4324571039981,4329986579667), powerIntervalFromScaled (600895392617522651/1000000000000000000:ℚ) (4730952418867,4736241751615)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (63098426821,64609862790), powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235)⟩ ![
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5813038499144,5827793018943), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5990251608231,6004613257017)⟩,⟨powerIntervalFromScaled (51994268468133449/100000000000000000:ℚ) (3824733977173,3830225864080), powerIntervalFromScaled (543398202558383139/1000000000000000000:ℚ) (4080943140248,4086407327411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/12848736000:ℚ) (2524629611762,2540920871672), powerIntervalFromScaled (232871063/428291200:ℚ) (2714597478846,2731188515981)⟩,⟨powerIntervalFromScaled (84728515878493449/100000000000000000:ℚ) (7838639267388,7841489602091), powerIntervalFromScaled (872239091296583139/1000000000000000000:ℚ) (8180218633202,8182672092269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/12848736000:ℚ) (5474310740116,5489745423984), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5759534719538,5774402937853)⟩,⟨powerIntervalFromScaled (54296371659773449/100000000000000000:ℚ) (4076149104204,4081614034961), powerIntervalFromScaled (577270978461183139/1000000000000000000:ℚ) (4460170142420,4465549654112)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5990251608231,6004613257017), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (97590054595219257/200000000000000000:ℚ) (3483958825925,3489447515928), powerIntervalFromScaled (264332419588562769/500000000000000000:ℚ) (3919387346049,3924871895772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2714597478846,2731188515981), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (162250267834559257/200000000000000000:ℚ) (7353691259591,7357066668150), powerIntervalFromScaled (428115126057812769/500000000000000000:ℚ) (7960547673656,7963258863143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5759534719538,5774402937853), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (97590054595219257/200000000000000000:ℚ) (3483958825925,3489447515928), powerIntervalFromScaled (275868264023212769/500000000000000000:ℚ) (4173294493487,4178742727041)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7113311299885,7124642354462)⟩,⟨powerIntervalFromScaled (2076128822769/5000000000000:ℚ) (2748369001380,2753673644418), powerIntervalFromScaled (252908417404831919/500000000000000000:ℚ) (3673017422431,3678513737360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (698613189/1070728000:ℚ) (4010082504046,4027242039634)⟩,⟨powerIntervalFromScaled (3624828980183/5000000000000:ℚ) (6233599362894,6237999400367), powerIntervalFromScaled (414736134674131919/500000000000000000:ℚ) (7597674512739,7600791521965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7634060705725,7643697299759)⟩,⟨powerIntervalFromScaled (3633202700241/10000000000000:ℚ) (2258670262774,2263692812835), powerIntervalFromScaled (252908417404831919/500000000000000000:ℚ) (3673017422431,3678513737360)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7113311299885,7124642354462), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7510566207435,7520620040900)⟩,⟨powerIntervalFromScaled (97199433643847603/250000000000000000:ℚ) (2495202268595,2500378987595), powerIntervalFromScaled (112062730048011641/250000000000000000:ℚ) (3075502713632,3080921438654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4010082504046,4027242039634), powerIntervalFromScaled (4424550197/6424368000:ℚ) (4501972658157,4518793193351)⟩,⟨powerIntervalFromScaled (172245104832572603/250000000000000000:ℚ) (5784258161577,5788987577600), powerIntervalFromScaled (189643449943986641/250000000000000000:ℚ) (6662830969487,6666871159736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7634060705725,7643697299759), powerIntervalFromScaled (1179165737/1284873600:ℚ) (8321639798801,8328787257411)⟩,⟨powerIntervalFromScaled (76995253231072603/250000000000000000:ℚ) (1771716944692,1776300506909), powerIntervalFromScaled (99043994902011641/250000000000000000:ℚ) (2565093675489,2570309387276)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7510566207435,7520620040900), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7919340865829,7927978287610)⟩,⟨powerIntervalFromScaled (14650191983047379/40000000000000000:ℚ) (2285529142936,2290570992967), powerIntervalFromScaled (108872724436976059/250000000000000000:ℚ) (2947716371875,2953097042955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/6424368000:ℚ) (4501972658157,4518793193351), powerIntervalFromScaled (232871063/321218400:ℚ) (5024285823610,5040471768780)⟩,⟨powerIntervalFromScaled (26200218058367379/40000000000000000:ℚ) (5370007859940,5374994846315), powerIntervalFromScaled (184087563168926059/250000000000000000:ℚ) (6377974358476,6382258134072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/1284873600:ℚ) (8321639798801,8328787257411), powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192)⟩,⟨powerIntervalFromScaled (10181502768719379/40000000000000000:ℚ) (1338943250884,1342968606914), powerIntervalFromScaled (88595884652826059/250000000000000000:ℚ) (2177503042978,2182464345074)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7919340865829,7927978287610), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8339675288054,8346753796063)⟩,⟨powerIntervalFromScaled (351061830034965279/1000000000000000000:ℚ) (2147576725715,2152514313872), powerIntervalFromScaled (430427635155089347/1000000000000000000:ℚ) (2897492241242,2902855710480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5024285823610,5040471768780), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5577241339328,5592479407994)⟩,⟨powerIntervalFromScaled (626489268841865279/1000000000000000000:ℚ) (5029999312682,5035162213602), powerIntervalFromScaled (719933139376989347/1000000000000000000:ℚ) (6170113906227,6174563494840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9791983314710,9792945221668)⟩,⟨powerIntervalFromScaled (206442687474465279/1000000000000000000:ℚ) (984258401185,987671123413), powerIntervalFromScaled (318272730348789347/1000000000000000000:ℚ) (1859396169996,1864072136245)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8339675288054,8346753796063), powerIntervalFromScaled (355453673/377904000:ℚ) (8771608653891,8776982494690)⟩,⟨powerIntervalFromScaled (343568676774960241/1000000000000000000:ℚ) (2080556690860,2085438898093), powerIntervalFromScaled (216659774862621451/500000000000000000:ℚ) (2926144306391,2931517746864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5577241339328,5592479407994), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6161049300141,6175009158078)⟩,⟨powerIntervalFromScaled (603766010436160241/1000000000000000000:ℚ) (4764201232863,4769477870802), powerIntervalFromScaled (354781472298921451/500000000000000000:ℚ) (6039953793230,6044501915194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9791983314710,9792945221668), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10572323930305,10575086722522)⟩,⟨powerIntervalFromScaled (163758253991760241/1000000000000000000:ℚ) (700300624048,703085971172), powerIntervalFromScaled (144044373529821451/500000000000000000:ℚ) (1606137681585,1610528774701)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8771608653891,8776982494690), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9215179346559,9218699573051)⟩,⟨powerIntervalFromScaled (344054605143872237/1000000000000000000:ℚ) (2084882298359,2089768176273), powerIntervalFromScaled (222191171097259877/500000000000000000:ℚ) (3036577685824,3041985674525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6161049300141,6175009158078), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6775911360491,6788246222238)⟩,⟨powerIntervalFromScaled (587099940225172237/1000000000000000000:ℚ) (4572209668053,4577554760397), powerIntervalFromScaled (352719138784759877/500000000000000000:ℚ) (5988430610008,5993016584784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10572323930305,10575086722522), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11383434706101,11390361688030)⟩,⟨powerIntervalFromScaled (126888393645972237/1000000000000000000:ℚ) (481385731810,483570913246), powerIntervalFromScaled (132155407276559877/500000000000000000:ℚ) (1415166013225,1419303200923)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9215179346559,9218699573051), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9441340475868,9443877057234)⟩,⟨powerIntervalFromScaled (375559564653710259/1000000000000000000:ℚ) (2371360191799,2376460582776), powerIntervalFromScaled (430712550788096723/1000000000000000000:ℚ) (2900311082486,2905675551411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6775911360491,6788246222238), powerIntervalFromScaled (10944939961/12848736000:ℚ) (7095048561422,7106435891146)⟩,⟨powerIntervalFromScaled (609303681262510259/1000000000000000000:ℚ) (4828550831245,4833801918177), powerIntervalFromScaled (674639349394896723/1000000000000000000:ℚ) (5608201710553,5613046194264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11383434706101,11390361688030), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11800934632712,11810112658780)⟩,⟨powerIntervalFromScaled (138936004499110259/1000000000000000000:ℚ) (550022482179,552409293130), powerIntervalFromScaled (213887014833896723/1000000000000000000:ℚ) (1036852574464,1040366799046)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9441340475868,9443877057234), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755)⟩,⟨powerIntervalFromScaled (191670825981787793/500000000000000000:ℚ) (2443917179496,2449063430477), powerIntervalFromScaled (17647423977626687/40000000000000000:ℚ) (3004532330239,3009930921349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/12848736000:ℚ) (7095048561422,7106435891146), powerIntervalFromScaled (232871063/267682000:ℚ) (7422021435438,7432368614630)⟩,⟨powerIntervalFromScaled (303649370938037793/500000000000000000:ℚ) (4805220913857,4810481413082), powerIntervalFromScaled (27032591635410687/40000000000000000:ℚ) (5622566366926,5627401767636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11800934632712,11810112658780), powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245)⟩,⟨powerIntervalFromScaled (63369555357287793/500000000000000000:ℚ) (480553726263,482736377624), powerIntervalFromScaled (8209047350250687/40000000000000000:ℚ) (975747294897,979143201949)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902437468503,9902891147374)⟩,⟨powerIntervalFromScaled (393250954327287779/1000000000000000000:ℚ) (2537312212181,2542512769568), powerIntervalFromScaled (453788442542522751/1000000000000000000:ℚ) (3131495233580,3136928114531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7422021435438,7432368614630), powerIntervalFromScaled (11410682087/12848736000:ℚ) (7756853113551,7766065615387)⟩,⟨powerIntervalFromScaled (606933507525987779/1000000000000000000:ℚ) (4800974855051,4806237049162), powerIntervalFromScaled (678628797692122751/1000000000000000000:ℚ) (5657003005389,5661816408553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12659911265333,12673937373860)⟩,⟨powerIntervalFromScaled (116146331678687779/1000000000000000000:ℚ) (422708462845,424709698972), powerIntervalFromScaled (198188835480822751/1000000000000000000:ℚ) (926977971815,930275354922)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902437468503,9902891147374), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136736122289,10137382465567)⟩,⟨powerIntervalFromScaled (202622181906951343/500000000000000000:ℚ) (2651835333886,2657095491378), powerIntervalFromScaled (29283737264452543/62500000000000000:ℚ) (3282217592939,3287681223408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/12848736000:ℚ) (7756853113551,7766065615387), powerIntervalFromScaled (232871063/256974720:ℚ) (8099566315933,8107547734823)⟩,⟨powerIntervalFromScaled (304113918444151343/500000000000000000:ℚ) (4816027580047,4821283740363), powerIntervalFromScaled (42693639482902543/62500000000000000:ℚ) (5711835943096,5716613675181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12659911265333,12673937373860), powerIntervalFromScaled (429003239/377904000:ℚ) (13101422294507,13118048619086)⟩,⟨powerIntervalFromScaled (53588874231001343/500000000000000000:ℚ) (375625173620,377470045560), powerIntervalFromScaled (12049526034265043/62500000000000000:ℚ) (890125872527,893346270755)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136736122289,10137382465567), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10373478562978,10375264480244)⟩,⟨powerIntervalFromScaled (209678785676592617/500000000000000000:ℚ) (2788650626233,2793972324255), powerIntervalFromScaled (48552205693999319/100000000000000000:ℚ) (3458511541973,3463998053860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8099566315933,8107547734823), powerIntervalFromScaled (232871063/251936000:ℚ) (8450183367386,8456835447487)⟩,⟨powerIntervalFromScaled (305600237314442617/500000000000000000:ℚ) (4850655542079,4855897555804), powerIntervalFromScaled (68923903757559319/100000000000000000:ℚ) (5787448986286,5792176242328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13101422294507,13118048619086), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13550970944679,13570317021384)⟩,⟨powerIntervalFromScaled (49926158619592617/500000000000000000:ℚ) (338511354632,340226781893), powerIntervalFromScaled (18905343971819319/100000000000000000:ℚ) (864874181436,868040515827)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10373478562978,10375264480244), powerIntervalFromScaled (52569184253/51394944000:ℚ) (10492937611221,10495308264595)⟩,⟨powerIntervalFromScaled (447733234166790717/1000000000000000000:ℚ) (3070284662608,3075701991291), powerIntervalFromScaled (482981652419601277/1000000000000000000:ℚ) (3431952424874,3437436365296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/251936000:ℚ) (8450183367386,8456835447487), powerIntervalFromScaled (23985719489/25697472000:ℚ) (8628462708512,8634412702627)⟩,⟨powerIntervalFromScaled (633822790363590717/1000000000000000000:ℚ) (5116759577937,5121880760616), powerIntervalFromScaled (675311171978801277/1000000000000000000:ℚ) (5616410380270,5621249680221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13550970944679,13570317021384), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13778764563956,13799515825099)⟩,⟨powerIntervalFromScaled (117312478116390717/1000000000000000000:ℚ) (428959813203,430981199248), powerIntervalFromScaled (165232414249501277/1000000000000000000:ℚ) (709584002566,712392266698)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (52569184253/51394944000:ℚ) (10492937611221,10495308264595), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10613122554990,10616087972662)⟩,⟨powerIntervalFromScaled (892149789892029/1953125000000000:ℚ) (3161885313939,3167325250397), powerIntervalFromScaled (123197728504698927/250000000000000000:ℚ) (3534865353433,3540357569831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23985719489/25697472000:ℚ) (8628462708512,8634412702627), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8808726211925,8813948874675)⟩,⟨powerIntervalFromScaled (19906081319481839/31250000000000000:ℚ) (5154430715307,5159533098289), powerIntervalFromScaled (169809601072423927/250000000000000000:ℚ) (5664471964315,5669280555094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13778764563956,13799515825099), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14008573783691,14030760689824)⟩,⟨powerIntervalFromScaled (1801772198570607/15625000000000000:ℚ) (418261473088,420248291108), powerIntervalFromScaled (41052054686323927/250000000000000000:ℚ) (703130089803,705922441166)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10613122554990,10616087972662), powerIntervalFromScaled (3125461699/3023232000:ℚ) (10734033899027,10737604155536)⟩,⟨powerIntervalFromScaled (29148822466992101/62500000000000000:ℚ) (3260020563244,3265480325825), powerIntervalFromScaled (100630192296526843/200000000000000000:ℚ) (3644605814553,3650101930038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8808726211925,8813948874675), powerIntervalFromScaled (1630097441/1713164800:ℚ) (8990976563390,8995446425703)⟩,⟨powerIntervalFromScaled (40037308278448351/62500000000000000:ℚ) (5197321973367,5202402451562), powerIntervalFromScaled (136718119157826843/200000000000000000:ℚ) (5717886803177,5722660550677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14008573783691,14030760689824), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14240400639762,14264053841263)⟩,⟨powerIntervalFromScaled (7108511931198351/62500000000000000:ℚ) (409881788632,411841244830), powerIntervalFromScaled (32721167722506843/200000000000000000:ℚ) (699343033331,702126006101)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125461699/3023232000:ℚ) (10734033899027,10737604155536), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10855672145735,10859857361786)⟩,⟨powerIntervalFromScaled (59567100722062431/125000000000000000:ℚ) (3364867921816,3370343995115), powerIntervalFromScaled (128515937197356881/250000000000000000:ℚ) (3761353914810,3766848765161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1713164800:ℚ) (8990976563390,8995446425703), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9175216426553,9178907797275)⟩,⟨powerIntervalFromScaled (80578970278449931/125000000000000000:ℚ) (5245497408943,5250552654114), powerIntervalFromScaled (172092370588281881/250000000000000000:ℚ) (5776722671338,5781457177969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14240400639762,14264053841263), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14474247154390,14499397490360)⟩,⟨powerIntervalFromScaled (14072849114887431/125000000000000000:ℚ) (403788287148,405727685648), powerIntervalFromScaled (40856768678981881/250000000000000000:ℚ) (698220434532,701000621313)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10855672145735,10859857361786), powerIntervalFromScaled (53696513513/51394944000:ℚ) (10978037795206,10982848137484)⟩,⟨powerIntervalFromScaled (487249754706190899/1000000000000000000:ℚ) (3476611399795,3482099489494), powerIntervalFromScaled (32845699253271907/62500000000000000:ℚ) (3885295714084,3890783304022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9175216426553,9178907797275), powerIntervalFromScaled (24917203741/25697472000:ℚ) (9361448443330,9364335410806)⟩,⟨powerIntervalFromScaled (649101027373990899/1000000000000000000:ℚ) (5299025431293,5304051865841), powerIntervalFromScaled (43348547498159407/62500000000000000:ℚ) (5841051383894,5845741963360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14474247154390,14499397490360), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14710115336335,14736793833513)⟩,⟨powerIntervalFromScaled (111855185103290899/1000000000000000000:ℚ) (399959302178,401886026647), powerIntervalFromScaled (10229605449178157/62500000000000000:ℚ) (699769258594,702553288436)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (53696513513/51394944000:ℚ) (10978037795206,10982848137484), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11101131345241,11106577026231)⟩,⟨powerIntervalFromScaled (498522084652679837/1000000000000000000:ℚ) (3595441252303,3600936239986), powerIntervalFromScaled (537555151372594409/1000000000000000000:ℚ) (4016622986958,4022096446489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24917203741/25697472000:ℚ) (9361448443330,9364335410806), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9549675234288,9551731667916)⟩,⟨powerIntervalFromScaled (654006620484179837/1000000000000000000:ℚ) (5357978813213,5362972583711), powerIntervalFromScaled (699214086560194409/1000000000000000000:ℚ) (5910948791001,5915590442875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14710115336335,14736793833513), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14948007181091,14976245052776)⟩,⟨powerIntervalFromScaled (111555281998179837/1000000000000000000:ℚ) (398384478906,400305974767), powerIntervalFromScaled (164347397259694409/1000000000000000000:ℚ) (704006009132,706800525344)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11101131345241,11106577026231), powerIntervalFromScaled (54260178143/51394944000:ℚ) (11224953291372,11231044569178)⟩,⟨powerIntervalFromScaled (510355831012891077/1000000000000000000:ℚ) (3721553724879,3727049622876), powerIntervalFromScaled (68767184071328291/125000000000000000:ℚ) (4155532985227,4160984526101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9549675234288,9551731667916), powerIntervalFromScaled (25382945867/25697472000:ℚ) (9739899399017,9741098950779)⟩,⟨powerIntervalFromScaled (659350392852791077/1000000000000000000:ℚ) (5422434691030,5427391641503), powerIntervalFromScaled (88160385458240791/125000000000000000:ℚ) (5986494763309,5991082147449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14948007181091,14976245052776), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15187924671066,15217753316061)⟩,⟨powerIntervalFromScaled (111684956324591077/1000000000000000000:ℚ) (399065169064,400988926043), powerIntervalFromScaled (20681236123203291/125000000000000000:ℚ) (710956830926,713768468545)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912), powerIntervalFromScaled (91/128:ℚ) (4818581895164,4835049562975)⟩ ![
    ⟨⟨powerIntervalFromScaled (54260178143/51394944000:ℚ) (11224953291372,11231044569178), powerIntervalFromScaled (108802188601/102789888000:ℚ) (11287137567213,11293555504423)⟩,⟨powerIntervalFromScaled (264511284050736603/500000000000000000:ℚ) (3923285199620,3928769373469), powerIntervalFromScaled (22017535001197111/40000000000000000:ℚ) (4158873410258,4164324337758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25382945867/25697472000:ℚ) (9739899399017,9741098950779), powerIntervalFromScaled (16999587599/17131648000:ℚ) (9835761303270,9836522466061)⟩,⟨powerIntervalFromScaled (337362935968836603/500000000000000000:ℚ) (5609258671740,5614102488987), powerIntervalFromScaled (27957750570617111/40000000000000000:ℚ) (5907590995760,5912235026375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15187924671066,15217753316061), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15308643648981,15339279512867)⟩,⟨powerIntervalFromScaled (62225083628536603/500000000000000000:ℚ) (467854418750,469998182356), powerIntervalFromScaled (6165649482421111/40000000000000000:ℚ) (640707900959,643341641101)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4818581895164,4835049562975), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (108802188601/102789888000:ℚ) (11287137567213,11293555504423), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11349504126886,11356251305053)⟩,⟨powerIntervalFromScaled (133862882807612279/250000000000000000:ℚ) (3993546447367,3999022860110), powerIntervalFromScaled (278530760610584589/500000000000000000:ℚ) (4232616007560,4238052379970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16999587599/17131648000:ℚ) (9835761303270,9836522466061), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932123516487,9932439622453)⟩,⟨powerIntervalFromScaled (169458174872612279/250000000000000000:ℚ) (5647253875284,5652073537850), powerIntervalFromScaled (351099573807734589/500000000000000000:ℚ) (5948068081253,5952683247702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15308643648981,15339279512867), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15429869775770,15461320777337)⟩,⟨powerIntervalFromScaled (31236146000512279/250000000000000000:ℚ) (470588287746,472740466121), powerIntervalFromScaled (77455456522184589/500000000000000000:ℚ) (645414662724,648060669215)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11349504126886,11356251305053), powerIntervalFromScaled (109365853231/102789888000:ℚ) (11412053031705,11419132038034)⟩,⟨powerIntervalFromScaled (67752760472818437/125000000000000000:ℚ) (4065765486733,4071231999204), powerIntervalFromScaled (28191257052833941/50000000000000000:ℚ) (4308348636814,4313768065543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9932123516487,9932439622453), powerIntervalFromScaled (3027323819/3023232000:ℚ) (10028850712401,10028986357878)⟩,⟨powerIntervalFromScaled (85129581474768437/125000000000000000:ℚ) (5686522598749,5691316896256), powerIntervalFromScaled (35278160104828941/50000000000000000:ℚ) (5989989029965,5994573869479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15429869775770,15461320777337), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15551603295634,15583877376571)⟩,⟨powerIntervalFromScaled (15693443741105937/125000000000000000:ℚ) (473929256929,476091686430), powerIntervalFromScaled (7789428808413941/50000000000000000:ℚ) (650795204777,653455170650)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5048056125565,5064206951780), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (109365853231/102789888000:ℚ) (11412053031705,11419132038034), powerIntervalFromScaled (54823842773/51394944000:ℚ) (11474784342846,11482197770183)⟩,⟨powerIntervalFromScaled (109746892841107897/200000000000000000:ℚ) (4139969017879,4145423363736), powerIntervalFromScaled (285364725804200047/500000000000000000:ℚ) (4386097736910,4391497703980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3023232000:ℚ) (10028850712401,10028986357878), powerIntervalFromScaled (8616229331/8565824000:ℚ) (10125756027207,10126350145400)⟩,⟨powerIntervalFromScaled (136863845336767897/200000000000000000:ℚ) (5726844996282,5731612827134), powerIntervalFromScaled (354524841769400047/500000000000000000:ℚ) (6033534725180,6038087598945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15551603295634,15583877376571), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15673844451992,15706949576819)⟩,⟨powerIntervalFromScaled (25251856708387897/200000000000000000:ℚ) (477882599679,480057113716), powerIntervalFromScaled (78387212607750047/500000000000000000:ℚ) (656855975107,659531585441)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (95/128:ℚ) (5283225895601,5299001517867)⟩ ![
    ⟨⟨powerIntervalFromScaled (54823842773/51394944000:ℚ) (11474784342846,11482197770183), powerIntervalFromScaled (109929517861/102789888000:ℚ) (11537698121348,11545448568169)⟩,⟨powerIntervalFromScaled (555588908681017659/1000000000000000000:ℚ) (4216184052928,4221623835868), powerIntervalFromScaled (577774667883743723/1000000000000000000:ℚ) (4465890039259,4471267894622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8616229331/8565824000:ℚ) (10125756027207,10126350145400), powerIntervalFromScaled (51930247049/51394944000:ℚ) (10223155857018,10224215195782)⟩,⟨powerIntervalFromScaled (687712245919717659/1000000000000000000:ℚ) (5768619614024,5773359578321), powerIntervalFromScaled (712677499447643723/1000000000000000000:ℚ) (6078952509912,6083471544200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15673844451992,15706949576819), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15796593487484,15830537643491)⟩,⟨powerIntervalFromScaled (127080001148817659/1000000000000000000:ℚ) (482454300478,484642728205), powerIntervalFromScaled (157868656969143723/1000000000000000000:ℚ) (663604037415,666296967848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5283225895601,5299001517867), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (109929517861/102789888000:ℚ) (11537698121348,11545448568169), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11600794428113,11608884498515)⟩,⟨powerIntervalFromScaled (562585651169529169/1000000000000000000:ℚ) (4294437908680,4299860599671), powerIntervalFromScaled (116992200573329689/200000000000000000:ℚ) (4547752560882,4553105519750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51930247049/51394944000:ℚ) (10223155857018,10224215195782), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10321050490850,10322581824526)⟩,⟨powerIntervalFromScaled (691215918568429169/1000000000000000000:ℚ) (5811858252697,5816568898529), powerIntervalFromScaled (143283045859929689/200000000000000000:ℚ) (6125860000250,6130343553765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15796593487484,15830537643491), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15919850643976,15954641841160)⟩,⟨powerIntervalFromScaled (128009916905029169/1000000000000000000:ℚ) (487651049168,489855214129), powerIntervalFromScaled (31814293250609689/200000000000000000:ℚ) (671047064775,673758979978)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11600794428113,11608884498515), powerIntervalFromScaled (110493182491/102789888000:ℚ) (11664073323907,11672505627597)⟩,⟨powerIntervalFromScaled (284862461727496979/500000000000000000:ℚ) (4374758199447,4380161133963), powerIntervalFromScaled (592288667557275701/1000000000000000000:ℚ) (4631712597609,4637037737788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10321050490850,10322581824526), powerIntervalFromScaled (698613189/685265920:ℚ) (10419440216594,10421450345919)⟩,⟨powerIntervalFromScaled (347415225811396979/500000000000000000:ℚ) (5856572971533,5861252793282), powerIntervalFromScaled (720263061283575701/1000000000000000000:ℚ) (6174269409384,6178715784275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15919850643976,15954641841160), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16043616162568,16079262433567)⟩,⟨powerIntervalFromScaled (64524621428996979/500000000000000000:ℚ) (493480233678,495701952427), powerIntervalFromScaled (160383045970975701/1000000000000000000:ℚ) (679193332285,681925884419)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5524108197747,5539448876629), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (110493182491/102789888000:ℚ) (11664073323907,11672505627597), powerIntervalFromScaled (55387507403/51394944000:ℚ) (11727534869364,11736312021643)⟩,⟨powerIntervalFromScaled (577006955187431443/1000000000000000000:ℚ) (4457172829994,4462553205256), powerIntervalFromScaled (29987893550540747/50000000000000000:ℚ) (4717797717389,4723091976623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/685265920:ℚ) (10419440216594,10421450345919), powerIntervalFromScaled (26314430119/25697472000:ℚ) (10518325321024,10520821073045)⟩,⟨powerIntervalFromScaled (698556050047231443/1000000000000000000:ℚ) (5902776086729,5907423523370), powerIntervalFromScaled (36211059087105747/50000000000000000:ℚ) (6224193194898,6228600635101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16043616162568,16079262433567), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16167890283595,16204399683631)⟩,⟨powerIntervalFromScaled (130198188988631443/1000000000000000000:ℚ) (499949931319,502191011999), powerIntervalFromScaled (8090179357235747/50000000000000000:ℚ) (688051708808,690806535937)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984)⟩ ![
    ⟨⟨powerIntervalFromScaled (55387507403/51394944000:ℚ) (11727534869364,11736312021643), powerIntervalFromScaled (6532755713/6046464000:ℚ) (11791179124979,11800303746740)⟩,⟨powerIntervalFromScaled (292215986961823369/500000000000000000:ℚ) (4541709988576,4547064860811), powerIntervalFromScaled (37960551273414731/62500000000000000:ℚ) (4806035753713,4811295927041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26314430119/25697472000:ℚ) (10518325321024,10520821073045), powerIntervalFromScaled (52861731301/51394944000:ℚ) (10617706089808,10620694317793)⟩,⟨powerIntervalFromScaled (351196458409173369/500000000000000000:ℚ) (5950480169815,5955093603205), powerIntervalFromScaled (45518110950539731/62500000000000000:ℚ) (6275644056983,6280010746559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16167890283595,16204399683631), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16292673246635,16330053853449)⟩,⟨powerIntervalFromScaled (65728481626373369/500000000000000000:ℚ) (507068898739,509331139617), powerIntervalFromScaled (10208329934470981/62500000000000000:ℚ) (697631647835,700410372326)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5770719719522,5785564359984), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (6532755713/6046464000:ℚ) (11791179124979,11800303746740), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11855006151118,11864480868826)⟩,⟨powerIntervalFromScaled (296000102584088209/500000000000000000:ℚ) (4628398140131,4633724421835), powerIntervalFromScaled (76890215115690593/125000000000000000:ℚ) (4896454799165,4901677536289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52861731301/51394944000:ℚ) (10617706089808,10620694317793), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10717582807516,10721070390866)⟩,⟨powerIntervalFromScaled (353170626482088209/500000000000000000:ℚ) (5999698045909,6004275799080), powerIntervalFromScaled (91558628055328093/125000000000000000:ℚ) (6328634936559,6332958998033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16292673246635,16330053853449), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16417965290513,16456225204306)⟩,⟨powerIntervalFromScaled (66412885810088209/500000000000000000:ℚ) (514846560634,517131748594), powerIntervalFromScaled (20621538594990593/125000000000000000:ℚ) (707943177574,710747404447)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11855006151118,11864480868826), powerIntervalFromScaled (111620511751/102789888000:ℚ) (11919016008009,11928843453700)⟩,⟨powerIntervalFromScaled (5997118724116449/10000000000000000:ℚ) (4717266019568,4722560476774), powerIntervalFromScaled (311508388052047783/500000000000000000:ℚ) (4989083199085,4994265001743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10717582807516,10721070390866), powerIntervalFromScaled (53327473427/51394944000:ℚ) (10817955757630,10821949601796)⟩,⟨powerIntervalFromScaled (7104012576020449/10000000000000000:ℚ) (6050442791883,6054983127326), powerIntervalFromScaled (368379555232147783/500000000000000000:ℚ) (6383179013334,6387458506028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16417965290513,16456225204306), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16543766653307,16582913996679)⟩,⟨powerIntervalFromScaled (1343048181137449/10000000000000000:ℚ) (523292997343,525602906334), powerIntervalFromScaled (83360431082297783/500000000000000000:ℚ) (718996890309,721828205574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6023076855082,6037363027214), powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783)⟩ ![
    ⟨⟨powerIntervalFromScaled (111620511751/102789888000:ℚ) (11919016008009,11928843453700), powerIntervalFromScaled (55951172033/51394944000:ℚ) (11983208755752,11993391567014)⟩,⟨powerIntervalFromScaled (303783598584671029/500000000000000000:ℚ) (4808342625200,4813601874771), powerIntervalFromScaled (631054187549970127/1000000000000000000:ℚ) (5083949545362,5089086764723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53327473427/51394944000:ℚ) (10817955757630,10821949601796), powerIntervalFromScaled (5356034449/5139494400:ℚ) (10918825222552,10923332258945)⟩,⟨powerIntervalFromScaled (357286563988121029/500000000000000000:ℚ) (6102727734444,6107228852401), powerIntervalFromScaled (741160212587870127/1000000000000000000:ℚ) (6439289703767,6443522622137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16543766653307,16582913996679), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16670077572354,16710120490239)⟩,⟨powerIntervalFromScaled (67947152423421029/500000000000000000:ℚ) (532418931418,534755320858), powerIntervalFromScaled (168579123020170127/1000000000000000000:ℚ) (730803931132,733663900077)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6151415073691,6165398188783), powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176)⟩ ![
    ⟨⟨powerIntervalFromScaled (55951172033/51394944000:ℚ) (11983208755752,11993391567014), powerIntervalFromScaled (112184176381/102789888000:ℚ) (12047584454312,12058125274279)⟩,⟨powerIntervalFromScaled (615566399017160379/1000000000000000000:ℚ) (4901657212295,4906877719213), powerIntervalFromScaled (79904269391840293/125000000000000000:ℚ) (5181082670356,5186171504415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/5139494400:ℚ) (10918825222552,10923332258945), powerIntervalFromScaled (17931071851/17131648000:ℚ) (11020191483613,11025218669521)⟩,⟨powerIntervalFromScaled (718857059492960379/1000000000000000000:ℚ) (6156566448119,6161026484861), powerIntervalFromScaled (93209063556840293/125000000000000000:ℚ) (6496980658991,6501164930956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16670077572354,16710120490239), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16796898284252,16837844943863)⟩,⟨powerIntervalFromScaled (137594432058760379/1000000000000000000:ℚ) (542235713297,544600326427), powerIntervalFromScaled (21318409184315293/125000000000000000:ℚ) (743375986101,746266151559)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6281195716151,6294859675176), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (112184176381/102789888000:ℚ) (12047584454312,12058125274279), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12112143163525,12123044640865)⟩,⟨powerIntervalFromScaled (623709695628132119/1000000000000000000:ℚ) (4997239286771,5002417361446), powerIntervalFromScaled (10118076203037171/15625000000000000:ℚ) (5280511640940,5285548131932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17931071851/17131648000:ℚ) (11020191483613,11025218669521), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11122054821081,11127609139587)⟩,⟨powerIntervalFromScaled (723253245755932119/1000000000000000000:ℚ) (6211972753174,6216389779284), powerIntervalFromScaled (23446755439508717/31250000000000000:ℚ) (6556265762635,6560399247914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16796898284252,16837844943863), powerIntervalFromScaled (548302621/428291200:ℚ) (16924229024865,16966087615634)⟩,⟨powerIntervalFromScaled (139405398151232119/1000000000000000000:ℚ) (552755306207,555149868401), powerIntervalFromScaled (2697273343755921/15625000000000000:ℚ) (756725269910,759647150491)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12112143163525,12123044640865), powerIntervalFromScaled (112747841011/102789888000:ℚ) (12176884943093,12188149731999)⟩,⟨powerIntervalFromScaled (631997302806911079/1000000000000000000:ℚ) (5095118599017,5100250394609), powerIntervalFromScaled (656022549560958629/1000000000000000000:ℚ) (5382265752677,5387245784505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11122054821081,11127609139587), powerIntervalFromScaled (54258957679/51394944000:ℚ) (11224415514173,11230503974066)⟩,⟨powerIntervalFromScaled (727761878600211079/1000000000000000000:ℚ) (6268960713452,6273332732107), powerIntervalFromScaled (755031383805358629/1000000000000000000:ℚ) (6617159128619,6621239617062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16924229024865,16966087615634), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17052070029332,17094848762847)⟩,⟨powerIntervalFromScaled (141327399722111079/1000000000000000000:ℚ) (563990270392,566416487417), powerIntervalFromScaled (174813963426958629/1000000000000000000:ℚ) (770864513149,773819601439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6545092142344,6558068847941), powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276)⟩ ![
    ⟨⟨powerIntervalFromScaled (112747841011/102789888000:ℚ) (12176884943093,12188149731999), powerIntervalFromScaled (56514836663/51394944000:ℚ) (12241809852593,12253440612771)⟩,⟨powerIntervalFromScaled (80053679315361317/125000000000000000:ℚ) (5195325137847,5200406647592), powerIntervalFromScaled (166157841898411311/250000000000000000:ℚ) (5486374524132,5491293819803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54258957679/51394944000:ℚ) (11224415514173,11230503974066), powerIntervalFromScaled (9081971457/8565824000:ℚ) (11327273841058,11333903476755)⟩,⟨powerIntervalFromScaled (91547893515561317/125000000000000000:ℚ) (6327544634133,6331869579381), powerIntervalFromScaled (189969577621411311/250000000000000000:ℚ) (6679675098870,6683700308790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17052070029332,17094848762847), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17180421532068,17224128642017)⟩,⟨powerIntervalFromScaled (17920078949786317/125000000000000000:ℚ) (575953746795,578413303029), powerIntervalFromScaled (44278214742436311/250000000000000000:ℚ) (785806949210,788796709944)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6679211820244,6691820109276), powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896)⟩ ![
    ⟨⟨powerIntervalFromScaled (56514836663/51394944000:ℚ) (12241809852593,12253440612771), powerIntervalFromScaled (113311505641/102789888000:ℚ) (12306917951468,12318917348127)⟩,⟨powerIntervalFromScaled (162251575736098909/250000000000000000:ℚ) (5297889124606,5302916179165), powerIntervalFromScaled (84172940525943253/125000000000000000:ℚ) (5592867691297,5597721810373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9081971457/8565824000:ℚ) (11327273841058,11333903476755), powerIntervalFromScaled (10944939961/10278988800:ℚ) (11430630078870,11437807950330)⟩,⟨powerIntervalFromScaled (184279310681023909/250000000000000000:ℚ) (6387739059453,6392014794491), powerIntervalFromScaled (95604640670130753/125000000000000000:ℚ) (6743828240996,6747795817502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17180421532068,17224128642017), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17309283766769,17353927508880)⟩,⟨powerIntervalFromScaled (36376321717273909/250000000000000000:ℚ) (588659440309,591153996908), powerIntervalFromScaled (22440294532505753/125000000000000000:ℚ) (801566300925,804592169128)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6814781710908,6827004845896), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (113311505641/102789888000:ℚ) (12306917951468,12318917348127), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12372209299034,12384580002877)⟩,⟨powerIntervalFromScaled (164432029617421063/250000000000000000:ℚ) (5402841007394,5407809272206), powerIntervalFromScaled (42642450681508567/62500000000000000:ℚ) (5701775202172,5706559538235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/10278988800:ℚ) (11430630078870,11437807950330), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11534484503714,11542217696359)⟩,⟨powerIntervalFromScaled (185491087280371063/250000000000000000:ℚ) (6449558770333,6453783085785), powerIntervalFromScaled (48119249885246067/62500000000000000:ℚ) (6809633345911,6813540859241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17309283766769,17353927508880), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17438656966419,17484245618402)⟩,⟨powerIntervalFromScaled (36940389229296063/250000000000000000:ℚ) (602121602692,604652795717), powerIntervalFromScaled (11377664335877317/62500000000000000:ℚ) (818156767006,821220146100)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12372209299034,12384580002877), powerIntervalFromScaled (113875170271/102789888000:ℚ) (12437683954480,12450428641691)⟩,⟨powerIntervalFromScaled (666595089758132921/1000000000000000000:ℚ) (5510211455429,5515116428085), powerIntervalFromScaled (345659308799208651/500000000000000000:ℚ) (5813127211447,5817836989579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11534484503714,11542217696359), powerIntervalFromScaled (18396813977/17131648000:ℚ) (11638837390674,11647133015304)⟩,⟨powerIntervalFromScaled (746924652396832921/1000000000000000000:ℚ) (6513018781975,6517189394171), powerIntervalFromScaled (387545548565208651/500000000000000000:ℚ) (6877105425412,6880950369263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17438656966419,17484245618402), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17568541363292,17615083224781)⟩,⟨powerIntervalFromScaled (150129631449132921/1000000000000000000:ℚ) (616355015250,618924453749), powerIntervalFromScaled (92336925429958651/500000000000000000:ℚ) (835593008322,838695268218)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7090279745951,7101681734358), powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678)⟩ ![
    ⟨⟨powerIntervalFromScaled (113875170271/102789888000:ℚ) (12437683954480,12450428641691), powerIntervalFromScaled (57078501293/51394944000:ℚ) (12503341976865,12516463329102)⟩,⟨powerIntervalFromScaled (675607423760948319/1000000000000000000:ℚ) (5620031353565,5624868361186), powerIntervalFromScaled (350250966323381191/500000000000000000:ℚ) (5926954075335,5931584349608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18396813977/17131648000:ℚ) (11638837390674,11647133015304), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11743689013824,11752554206540)⟩,⟨powerIntervalFromScaled (751998336017148319/1000000000000000000:ℚ) (6578134341391,6582248890640), powerIntervalFromScaled (390193294513681191/500000000000000000:ℚ) (6946259709719,6950039499586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17568541363292,17615083224781), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17698937188959,17746440581454)⟩,⟨powerIntervalFromScaled (152609698525748319/1000000000000000000:ℚ) (631374971399,633984235447), powerIntervalFromScaled (93708095882781191/500000000000000000:ℚ) (853890134114,857032609266)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7230211660126,7241177345678), powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723)⟩ ![
    ⟨⟨powerIntervalFromScaled (57078501293/51394944000:ℚ) (12503341976865,12516463329102), powerIntervalFromScaled (114438834901/102789888000:ℚ) (12569183425123,12582684129505)⟩,⟨powerIntervalFromScaled (342382662875124447/500000000000000000:ℚ) (5732331796916,5737095993558), powerIntervalFromScaled (709829342873950987/1000000000000000000:ℚ) (6043286346528,6047831997510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11743689013824,11752554206540), powerIntervalFromScaled (55656184057/51394944000:ℚ) (11849039646232,11858481568352)⟩,⟨powerIntervalFromScaled (378592790932774447/500000000000000000:ℚ) (6644920924898,6648976973770), powerIntervalFromScaled (785794639178050987/1000000000000000000:ℚ) (7017111644975,7020823616484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17698937188959,17746440581454), powerIntervalFromScaled (67426411961/51394944000:ℚ) (17829844674290,17878317941101)⟩,⟨powerIntervalFromScaled (77600972295324447/500000000000000000:ℚ) (647197259173,649847897877), powerIntervalFromScaled (190269821664550987/1000000000000000000:ℚ) (873063688174,876247675615)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7371601327172,7382113351723), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (114438834901/102789888000:ℚ) (12569183425123,12582684129505), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12635208358060,12649091107159)⟩,⟨powerIntervalFromScaled (173517249836989817/250000000000000000:ℚ) (5847144085643,5851830449700), powerIntervalFromScaled (143860206719810549/200000000000000000:ℚ) (6162154769278,6166610501554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55656184057/51394944000:ℚ) (11849039646232,11858481568352), powerIntervalFromScaled (232871063/214145600:ℚ) (11954889559969,11964915397953)⟩,⟨powerIntervalFromScaled (190621642567139817/250000000000000000:ℚ) (6713394235558,6717389267158), powerIntervalFromScaled (158263082297630549/200000000000000000:ℚ) (7089676890723,7093318297968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (17829844674290,17878317941101), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17961264049461,18010715555651)⟩,⟨powerIntervalFromScaled (39476638624689817/250000000000000000:ℚ) (663838143775,666531673234), powerIntervalFromScaled (38646981736470549/200000000000000000:ℚ) (893129635053,896356392403)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12635208358060,12649091107159), powerIntervalFromScaled (115002499531/102789888000:ℚ) (12701416834357,12715684326187)⟩,⟨powerIntervalFromScaled (703518646553776949/1000000000000000000:ℚ) (5964499719855,5969103051492), powerIntervalFromScaled (145783437732152591/200000000000000000:ℚ) (6283590274600,6287950614307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11954889559969,11964915397953), powerIntervalFromScaled (56121926183/51394944000:ℚ) (12061239026118,12071855991486)⟩,⟨powerIntervalFromScaled (767901480023876949/1000000000000000000:ℚ) (6783570200591,6787501616838), powerIntervalFromScaled (159389813693972591/200000000000000000:ℚ) (7163971317341,7167539331222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17961264049461,18010715555651), powerIntervalFromScaled (22630718029/17131648000:ℚ) (18093195543958,18143633676283)⟩,⟨powerIntervalFromScaled (160723711544176949/1000000000000000000:ℚ) (681314350244,684052251483), powerIntervalFromScaled (39262323904132591/200000000000000000:ℚ) (914104346340,917375089800)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7658761298139,7668313317195), powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348)⟩ ![
    ⟨⟨powerIntervalFromScaled (115002499531/102789888000:ℚ) (12701416834357,12715684326187), powerIntervalFromScaled (57642165923/51394944000:ℚ) (12767808912569,12782463850576)⟩,⟨powerIntervalFromScaled (713114467772236891/1000000000000000000:ℚ) (6084430394650,6088945313239), powerIntervalFromScaled (184669497610618903/250000000000000000:ℚ) (6407623975614,6411883267990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56121926183/51394944000:ℚ) (12061239026118,12071855991486), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12168088314783,12179303644037)⟩,⟨powerIntervalFromScaled (773430488426136891/1000000000000000000:ℚ) (6855464968733,6859330088643), powerIntervalFromScaled (200673942816593903/250000000000000000:ℚ) (7240011003462,7243502710026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22630718029/17131648000:ℚ) (18093195543958,18143633676283), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18225639386578,18277072553436)⟩,⟨powerIntervalFromScaled (163653597486236891/1000000000000000000:ℚ) (699643046295,702426763161), powerIntervalFromScaled (49875029870593903/250000000000000000:ℚ) (936004587067,939320489384)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7804535255767,7813580628348), powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115)⟩ ![
    ⟨⟨powerIntervalFromScaled (57642165923/51394944000:ℚ) (12767808912569,12782463850576), powerIntervalFromScaled (115566164161/102789888000:ℚ) (12834384651128,12849429744180)⟩,⟨powerIntervalFromScaled (722856661839588823/1000000000000000000:ℚ) (6206967995292,6211388936867), powerIntervalFromScaled (149716723979258087/200000000000000000:ℚ) (6534287162997,6538439569944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12168088314783,12179303644037), powerIntervalFromScaled (18862556103/17131648000:ℚ) (12275437695092,12287258649639)⟩,⟨powerIntervalFromScaled (779073771293688823/1000000000000000000:ℚ) (6929094907600,6932890965561), powerIntervalFromScaled (161711135934978087/200000000000000000:ℚ) (7317812233364,7321224632147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18225639386578,18277072553436), powerIntervalFromScaled (68357896213/51394944000:ℚ) (18358595805440,18411032436811)⟩,⟨powerIntervalFromScaled (166696392576488823/1000000000000000000:ℚ) (718841825412,721672762441), powerIntervalFromScaled (40560114499078087/200000000000000000:ℚ) (958847502267,962209690689)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7951774274145,7960295038115), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (115566164161/102789888000:ℚ) (12834384651128,12849429744180), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12901144108340,12916582070716)⟩,⟨powerIntervalFromScaled (146549085209891501/200000000000000000:ℚ) (6332144592507,6336465807234), powerIntervalFromScaled (15172685131321121/20000000000000000:ℚ) (6663611300560,6667650798223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18862556103/17131648000:ℚ) (12275437695092,12287258649639), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12383287435209,12395721301283)⟩,⟨powerIntervalFromScaled (156966300598551501/200000000000000000:ℚ) (7004476600977,7008200745037), powerIntervalFromScaled (16290579043393121/20000000000000000:ℚ) (7397391494345,7400721496719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68357896213/51394944000:ℚ) (18358595805440,18411032436811), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18492065027983,18545513575376)⟩,⟨powerIntervalFromScaled (33970455116691501/200000000000000000:ℚ) (738928690224,741808210481), powerIntervalFromScaled (4124262822697121/20000000000000000:ℚ) (982650603722,986060157929)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12901144108340,12916582070716), powerIntervalFromScaled (116129828791/102789888000:ℚ) (12968087342388,12983920893771)⟩,⟨powerIntervalFromScaled (742780956177966829/1000000000000000000:ℚ) (6459992437907,6464207987569), powerIntervalFromScaled (768830078611238711/1000000000000000000:ℚ) (6795628020949,6799548397312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12383287435209,12395721301283), powerIntervalFromScaled (11410682087/10278988800:ℚ) (12491637802337,12504691890923)⟩,⟨powerIntervalFromScaled (790703856462766829/1000000000000000000:ℚ) (7081626846129,7085276136276), powerIntervalFromScaled (820615745924338711/1000000000000000000:ℚ) (7478765474088,7482009901602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18492065027983,18545513575376), powerIntervalFromScaled (68823638339/51394944000:ℚ) (18626047280975,18680516217369)⟩,⟨powerIntervalFromScaled (173121423818166829/1000000000000000000:ℚ) (759922036228,762851459123), powerIntervalFromScaled (209737986646938711/1000000000000000000:ℚ) (1007431756945,1010889706972)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8250654649666,8258071716919), powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896)⟩ ![
    ⟨⟨powerIntervalFromScaled (116129828791/102789888000:ℚ) (12968087342388,12983920893771), powerIntervalFromScaled (58205830553/51394944000:ℚ) (13035214411332,13051446276796)⟩,⟨powerIntervalFromScaled (376481723254292577/500000000000000000:ℚ) (6590543959555,6594647715048), powerIntervalFromScaled (24349101963397657/31250000000000000:ℚ) (6930369121464,6934163973955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/10278988800:ℚ) (12491637802337,12504691890923), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12600489062733,12614170709489)⟩,⟨powerIntervalFromScaled (398345501619642577/500000000000000000:ℚ) (7160562651053,7164134057502), powerIntervalFromScaled (3229750847007129/3906250000000000:ℚ) (7561951058004,7565106640740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68823638339/51394944000:ℚ) (18626047280975,18680516217369), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18760542790512,18816040610307)⟩,⟨powerIntervalFromScaled (88252006578742577/500000000000000000:ℚ) (781840635882,784821234966), powerIntervalFromScaled (3333988577656641/15625000000000000:ℚ) (1033209168405,1036716492551)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8402299551891,8409137236896), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (58205830553/51394944000:ℚ) (13035214411332,13051446276796), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13170020285537,13187056975906)⟩,⟨powerIntervalFromScaled (756503220576596179/1000000000000000000:ℚ) (6636123112451,6640186925071), powerIntervalFromScaled (1576213895437489/1953125000000000:ℚ) (7297417658802,7300850966926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12600489062733,12614170709489), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12819695323625,12834654192020)⟩,⟨powerIntervalFromScaled (791743498965196179/1000000000000000000:ℚ) (7095313646507,7098949525915), powerIntervalFromScaled (26577939041371699/31250000000000000:ℚ) (7882302550415,7885103370925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18760542790512,18816040610307), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19031074480296,19088655635488)⟩,⟨powerIntervalFromScaled (166343354618396179/1000000000000000000:ℚ) (716605797450,719431274760), powerIntervalFromScaled (1831942785515581/7812500000000000:ℚ) (1186873535322,1190655995774)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13170020285537,13187056975906), powerIntervalFromScaled (58769495183/51394944000:ℚ) (13305562192997,13323414673029)⟩,⟨powerIntervalFromScaled (777567374177364771/1000000000000000000:ℚ) (6909415822591,6913230453535), powerIntervalFromScaled (4143805014789473/5000000000000000:ℚ) (7588102827834,7591230197000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12819695323625,12834654192020), powerIntervalFromScaled (232871063/205579776:ℚ) (13040908329169,13057174056050)⟩,⟨powerIntervalFromScaled (804191435875264771/1000000000000000000:ℚ) (7259843484910,7263315092839), powerIntervalFromScaled (4318967495745473/5000000000000000:ℚ) (8064091351261,8066682168637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19031074480296,19088655635488), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19303661892904,19363360616740)⟩,⟨powerIntervalFromScaled (173572779806264771/1000000000000000000:ℚ) (762835219147,765771497756), powerIntervalFromScaled (1213277917409973/5000000000000000:ℚ) (1248111357691,1251994939111)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9023618014760,9027951223400), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (58769495183/51394944000:ℚ) (13305562192997,13323414673029), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13441840593820,13460519871061)⟩,⟨powerIntervalFromScaled (19980559820009261/25000000000000000:ℚ) (7194021005461,7197559007040), powerIntervalFromScaled (851085419105286341/1000000000000000000:ℚ) (7890357754644,7893149401078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13040908329169,13057174056050), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13264130175885,13281732592808)⟩,⟨powerIntervalFromScaled (20427528015641761/25000000000000000:ℚ) (7431743955384,7435037993857), powerIntervalFromScaled (877550805488086341/1000000000000000000:ℚ) (8253526151899,8255891633003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19303661892904,19363360616740), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19578306813466,19640157508591)⟩,⟨powerIntervalFromScaled (4531465726184261/25000000000000000:ℚ) (812984215861,816035954355), powerIntervalFromScaled (251275449114586341/1000000000000000000:ℚ) (1313803355576,1317790421866)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13441840593820,13460519871061), powerIntervalFromScaled (59333159813/51394944000:ℚ) (13578855946199,13598373070827)⟩,⟨powerIntervalFromScaled (821469768508395357/1000000000000000000:ℚ) (7490205584682,7493437875296), powerIntervalFromScaled (873996110468509183/1000000000000000000:ℚ) (8204444305455,8206868798706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13264130175885,13281732592808), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13489362945754,13508332077812)⟩,⟨powerIntervalFromScaled (830473867809895357/1000000000000000000:ℚ) (7611159801625,7614262184501), powerIntervalFromScaled (891767152262009183/1000000000000000000:ℚ) (8450751955151,8452875945209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19578306813466,19640157508591), powerIntervalFromScaled (35459738953/25697472000:ℚ) (19855011016809,19919048254416)⟩,⟨powerIntervalFromScaled (189402250149495357/1000000000000000000:ℚ) (867220087087,870391490050), powerIntervalFromScaled (260349488503909183/1000000000000000000:ℚ) (1384108757340,1388201139091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9668600848526,9670123614207), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (59333159813/51394944000:ℚ) (13578855946199,13598373070827), powerIntervalFromScaled (232871063/200761500:ℚ) (13716608706429,13736974771101)⟩,⟨powerIntervalFromScaled (422155485988664247/500000000000000000:ℚ) (7798238852396,7801134678187), powerIntervalFromScaled (448747202690162769/500000000000000000:ℚ) (8530626519440,8532650746104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13489362945754,13508332077812), powerIntervalFromScaled (232871063/200761500:ℚ) (13716608706429,13736974771101)⟩,⟨powerIntervalFromScaled (422155485988664247/500000000000000000:ℚ) (7798238852396,7801134678187), powerIntervalFromScaled (453221852712412769/500000000000000000:ℚ) (8655916565750,8657782062489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (19855011016809,19919048254416), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (99002485215064247/500000000000000000:ℚ) (925714517500,929009298013), powerIntervalFromScaled (134939449159662769/500000000000000000:ℚ) (1459190816131,1463389776974)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T19Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T19Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T19Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T19Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T19Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T19Pack4Fast.wy smallRowParametersB3T19Pack4Fast.wz smallRowParametersB3T19Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T20Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9080729273129/8000000000000:ℚ),(2624617273129/8000000000000:ℚ),(-51183/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4478674100742,4495516583095), powerIntervalFromScaled (28611583/66920500:ℚ) (1622941996759,1636790785679)⟩,⟨powerIntervalFromScaled (81147099837837231/500000000000000000:ℚ) (691119636688,693882138425), powerIntervalFromScaled (483978086047403021/500000000000000000:ℚ) (9532683497513,9533364634814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (85843723/377904000:ℚ) (419314517855,425575510339)⟩,⟨powerIntervalFromScaled (20965725892637231/500000000000000000:ℚ) (94589954408,95250432175), powerIntervalFromScaled (353973205254453021/500000000000000000:ℚ) (6019744092727,6024307140724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (31885837/160609200:ℚ) (314304531100,319427548148)⟩,⟨powerIntervalFromScaled (15715226554887231/500000000000000000:ℚ) (61927202237,62399059625), powerIntervalFromScaled (353973205254453021/500000000000000000:ℚ) (6019744092727,6024307140724)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1622941996759,1636790785679), powerIntervalFromScaled (44982853/267682000:ℚ) (219996389025,223955263652)⟩,⟨powerIntervalFromScaled (107729764780210311/200000000000000000:ℚ) (4028637256446,4034109100042), powerIntervalFromScaled (1035519009503212221/1000000000000000000:ℚ) (10525464937475,10526270917550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (419314517855,425575510339), powerIntervalFromScaled (3978399/1070728000:ℚ) (63075751,66705579)⟩,⟨powerIntervalFromScaled (103328502888130311/200000000000000000:ℚ) (3789113596917,3794607343975), powerIntervalFromScaled (914397481969212221/1000000000000000000:ℚ) (8767757966750,8769479486186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (314304531100,319427548148), powerIntervalFromScaled (12240313/200761500:ℚ) (25126955802,25839776622)⟩,⟨powerIntervalFromScaled (102813041467270311/200000000000000000:ℚ) (3761369597214,3766864447028), powerIntervalFromScaled (903782685750112221/1000000000000000000:ℚ) (8618601389084,8620514444937)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB3T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (219996389025,223955263652), powerIntervalFromScaled (12240313/133841000:ℚ) (59837738326,61286262462)⟩,⟨powerIntervalFromScaled (34557269069053313/40000000000000000:ℚ) (8065987713291,8068576307533), powerIntervalFromScaled (1092038316723934721/1000000000000000000:ℚ) (11379050993192,11381249177339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (63075751,66705579), powerIntervalFromScaled (1507084079/6424368000:ℚ) (449217982981,455778739298)⟩,⟨powerIntervalFromScaled (32979299161709313/40000000000000000:ℚ) (7530607111437,7533796331522), powerIntervalFromScaled (1069636482783634721/1000000000000000000:ℚ) (11038193077341,11039823399388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (25126955802,25839776622), powerIntervalFromScaled (257351689/803046000:ℚ) (875756407011,885779157970)⟩,⟨powerIntervalFromScaled (31259297487021313/40000000000000000:ℚ) (6960598068075,6964364220132), powerIntervalFromScaled (1067130094778534721/1000000000000000000:ℚ) (11000262624687,11001830721310)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (59837738326,61286262462), powerIntervalFromScaled (167385983/1070728000:ℚ) (188471394714,192001687240)⟩,⟨powerIntervalFromScaled (262408078196148941/250000000000000000:ℚ) (10736621804880,10737762844735), powerIntervalFromScaled (43613743913208621/40000000000000000:ℚ) (11353149537666,11355304027825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (449217982981,455778739298), powerIntervalFromScaled (7511550001/25697472000:ℚ) (719276389182,728177763830)⟩,⟨powerIntervalFromScaled (249003676281398941/250000000000000000:ℚ) (9941491572165,9941578665995), powerIntervalFromScaled (42056222934588621/40000000000000000:ℚ) (10763246843014,10764430575062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (875756407011,885779157970), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1299322709140,1311772548549)⟩,⟨powerIntervalFromScaled (234413806663423941/250000000000000000:ℚ) (9097412991145,9098697859637), powerIntervalFromScaled (40350069238468621/40000000000000000:ℚ) (10128675421011,10128869047100)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (188471394714,192001687240), powerIntervalFromScaled (80847089/428291200:ℚ) (282149967895,286893529109)⟩,⟨powerIntervalFromScaled (266777149227138359/250000000000000000:ℚ) (10999937466309,11001505030351), powerIntervalFromScaled (217522429452643381/200000000000000000:ℚ) (11311442646809,11313526966364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (719276389182,728177763830), powerIntervalFromScaled (16506313687/51394944000:ℚ) (879835642875,889885754749)⟩,⟨powerIntervalFromScaled (251702343586138359/250000000000000000:ℚ) (10100072017536,10100222389574), powerIntervalFromScaled (206906329563283381/200000000000000000:ℚ) (10510742538602,10511525392563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1299322709140,1311772548549), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1544657656389,1558198367344)⟩,⟨powerIntervalFromScaled (234994528271263359/250000000000000000:ℚ) (9130550496907,9131790476445), powerIntervalFromScaled (195305403164123381/200000000000000000:ℚ) (9656976920015,9657480159953)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/428291200:ℚ) (282149967895,286893529109), powerIntervalFromScaled (118424731/535364000:ℚ) (396148065514,402169940684)⟩,⟨powerIntervalFromScaled (213168901347724323/200000000000000000:ℚ) (10980823303412,10982359585437), powerIntervalFromScaled (271576316136277397/250000000000000000:ℚ) (11291504973892,11293555830218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (879835642875,889885754749), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1057724642688,1068886591179)⟩,⟨powerIntervalFromScaled (199834568337824323/200000000000000000:ℚ) (9987847404994,9987865537061), powerIntervalFromScaled (256634174261777397/250000000000000000:ℚ) (10391773124850,10392370237089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1544657656389,1558198367344), powerIntervalFromScaled (144618763/321218400:ℚ) (1812707984801,1827231634559)⟩,⟨powerIntervalFromScaled (184667667470224323/200000000000000000:ℚ) (8894025386157,8895581802116), powerIntervalFromScaled (240013623923927397/250000000000000000:ℚ) (9418551024304,9419393388762)⟩⟩]))) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (396148065514,402169940684), powerIntervalFromScaled (18788821/53536400:ℚ) (1063740710949,1074937656364)⟩,⟨powerIntervalFromScaled (503374885746718081/500000000000000000:ℚ) (10099194705430,10099343752713), powerIntervalFromScaled (544037596724412769/500000000000000000:ℚ) (11318509520505,11320605713682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1057724642688,1068886591179), powerIntervalFromScaled (747574441/1606092000:ℚ) (1946578021045,1961521059259)⟩,⟨powerIntervalFromScaled (459045715601968081/500000000000000000:ℚ) (8819855905565,8821509629644), powerIntervalFromScaled (510958767865712769/500000000000000000:ℚ) (10323234248142,10323725278144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1812707984801,1827231634559), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (400438413234518081/500000000000000000:ℚ) (7215915204368,7219431221054), powerIntervalFromScaled (473209600760062769/500000000000000000:ℚ) (9222637935519,9223752231468)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T20Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1063740710949,1074937656364), powerIntervalFromScaled (10212974/16730125:ℚ) (3477743171749,3494950074274)⟩,⟨powerIntervalFromScaled (3890974962863/5000000000000:ℚ) (6917612653313,6921419558290), powerIntervalFromScaled (270043361849126059/250000000000000000:ℚ) (11198108324677,11200003128339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1946578021045,1961521059259), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4609255960336,4625968216217)⟩,⟨powerIntervalFromScaled (6650931783783/10000000000000:ℚ) (5491977312832,5496893255793), powerIntervalFromScaled (247972429096726059/250000000000000000:ℚ) (9881047937609,9881224466854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (674132563/803046000:ℚ) (6876547517642,6888590993863)⟩,⟨powerIntervalFromScaled (4388309006137/10000000000000:ℚ) (2980997520818,2986388885350), powerIntervalFromScaled (218720831242376059/250000000000000000:ℚ) (8216685857828,8219095673681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3477743171749,3494950074274), powerIntervalFromScaled (232871063/267682000:ℚ) (7422021435438,7432368614630)⟩,⟨powerIntervalFromScaled (442500348178265279/1000000000000000000:ℚ) (3017698716435,3023101230173), powerIntervalFromScaled (41501813194102687/40000000000000000:ℚ) (10555699635737,10556553205474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4609255960336,4625968216217), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8506660524999,8513092068309)⟩,⟨powerIntervalFromScaled (334428002810365279/1000000000000000000:ℚ) (1999726211351,2004537323774), powerIntervalFromScaled (36975762039754687/40000000000000000:ℚ) (8908972759713,8910509453268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6876547517642,6888590993863), powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27906595810530687/40000000000000000:ℚ) (5891713853156,5896369092923)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB3T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7422021435438,7432368614630), powerIntervalFromScaled (151167271/133841000:ℚ) (12960152688553,12975939266107)⟩,⟨powerIntervalFromScaled (85946142453987779/1000000000000000000:ℚ) (271558368740,273024321799), powerIntervalFromScaled (199305734291529689/200000000000000000:ℚ) (9949030989823,9949106889457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8506660524999,8513092068309), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13669857019453,13689934227848)⟩,⟨powerIntervalFromScaled (14546646279887779/1000000000000000000:ℚ) (19962284432,20148413687), powerIntervalFromScaled (177612952500309689/200000000000000000:ℚ) (8399244869517,8401432595622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245), powerIntervalFromScaled (1090913437/803046000:ℚ) (19204199926669,19263123866054)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (542772317540712221/1000000000000000000:ℚ) (4074037814450,4079503070017)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12960152688553,12975939266107), powerIntervalFromScaled (674132563/535364000:ℚ) (16338221565988,16375921308446)⟩,⟨powerIntervalFromScaled (49691677685046979/500000000000000000:ℚ) (336177692945,337884783820), powerIntervalFromScaled (136040821451210549/200000000000000000:ℚ) (5676310292629,5681111225666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13669857019453,13689934227848), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16736341925955,16776856485784)⟩,⟨powerIntervalFromScaled (29644918818146979/500000000000000000:ℚ) (157367358823,158345800991), powerIntervalFromScaled (121846734833210549/200000000000000000:ℚ) (4827735605114,4832987023785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19204199926669,19263123866054), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23322797579784,23415709025317)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (302297708158503021/500000000000000000:ℚ) (4773821636005,4779094536054)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16338221565988,16375921308446), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (310778921700712769/500000000000000000:ℚ) (4971924589124,4977114169638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16736341925955,16776856485784), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (290872903702362769/500000000000000000:ℚ) (4511068215452,4516432605311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23322797579784,23415709025317), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (38449878989087231/500000000000000000:ℚ) (230613673690,231915174478), powerIntervalFromScaled (825160714335123051/1000000000000000000:ℚ) (7539712060518,7542891529469)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB3T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T20Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T20Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4478674100742,4495516583095), powerIntervalFromScaled (829583349/1070728000:ℚ) (5792246752658,5807045730036)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (290352286501912769/500000000000000000:ℚ) (4499208430639,4504576420991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3052899057456,3069872444449)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (165168416934303021/500000000000000000:ℚ) (1963881227690,1968659261330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (322836769/535364000:ℚ) (3387773698402,3404952468057)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (170247623402962769/500000000000000000:ℚ) (2053264420818,2058123157005)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5792246752658,5807045730036), powerIntervalFromScaled (461763727/535364000:ℚ) (7287007092331,7297792078451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (292615255669512221/1000000000000000000:ℚ) (1643357908756,1647794400806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3052899057456,3069872444449), powerIntervalFromScaled (739617643/1070728000:ℚ) (4530666962138,4547459694172)⟩,⟨powerIntervalFromScaled (12380643116270311/200000000000000000:ℚ) (167665000799,168691505233), powerIntervalFromScaled (566550025189712221/1000000000000000000:ℚ) (4338980341942,4344392351065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3387773698402,3404952468057), powerIntervalFromScaled (120138137/160609200:ℚ) (5372400917875,5388021374141)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (533062561095112221/1000000000000000000:ℚ) (3967391214883,3972870734109)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7287007092331,7297792078451), powerIntervalFromScaled (3788053921/4282912000:ℚ) (7689335007112,7698781827956)⟩,⟨powerIntervalFromScaled (4007286807077313/40000000000000000:ℚ) (340155865050,341877152400), powerIntervalFromScaled (206732020389789741/1000000000000000000:ℚ) (986286154056,989702866189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4530666962138,4547459694172), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4948818765717,4965112718509)⟩,⟨powerIntervalFromScaled (14941963244865313/40000000000000000:ℚ) (2352729141537,2357817225516), powerIntervalFromScaled (482366033409089741/1000000000000000000:ℚ) (3425526178235,3431009450445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5372400917875,5388021374141), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5944954583091,5959419007425)⟩,⟨powerIntervalFromScaled (10964738089201313/40000000000000000:ℚ) (1492999027883,1497244075217), powerIntervalFromScaled (398192637835389741/1000000000000000000:ℚ) (2584303804992,2589529732499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (3788053921/4282912000:ℚ) (7689335007112,7698781827956), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8103200415911,8111168413586)⟩,⟨powerIntervalFromScaled (61359975528890123/500000000000000000:ℚ) (458327396751,460441648599), powerIntervalFromScaled (220521936839827763/1000000000000000000:ℚ) (1084459171034,1088061824724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4948818765717,4965112718509), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5386688153881,5402283105381)⟩,⟨powerIntervalFromScaled (196804240939140123/500000000000000000:ℚ) (2540702769056,2545905200189), powerIntervalFromScaled (494573560979327763/1000000000000000000:ℚ) (3553671882852,3559165124291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5944954583091,5959419007425), powerIntervalFromScaled (878544601/1070728000:ℚ) (6548489874839,6561457404148)⟩,⟨powerIntervalFromScaled (138845526000790123/500000000000000000:ℚ) (1521680006736,1525963252857), powerIntervalFromScaled (394959979241927763/1000000000000000000:ℚ) (2553532544131,2558742004365)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8103200415911,8111168413586), powerIntervalFromScaled (7857940157/8565824000:ℚ) (8314472100719,8321646911301)⟩,⟨powerIntervalFromScaled (77964115169628549/500000000000000000:ℚ) (651652674405,654314858748), powerIntervalFromScaled (405241804574499/2000000000000000:ℚ) (957599455595,960959136329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5386688153881,5402283105381), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5613051364756,5628218944347)⟩,⟨powerIntervalFromScaled (212635513517328549/500000000000000000:ℚ) (2846626506316,2851971228610), powerIntervalFromScaled (948544256980499/2000000000000000:ℚ) (3341395523714,3346868374771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6548489874839,6561457404148), powerIntervalFromScaled (431016251/513949440:ℚ) (6861937379608,6874023586743)⟩,⟨powerIntervalFromScaled (150345281397528549/500000000000000000:ℚ) (1710431234086,1714946375338), powerIntervalFromScaled (716183912788899/2000000000000000:ℚ) (2211069242091,2216056411622)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (7857940157/8565824000:ℚ) (8314472100719,8321646911301), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8528642959749,8534988191682)⟩,⟨powerIntervalFromScaled (39552555498267389/250000000000000000:ℚ) (665714956882,668413284225), powerIntervalFromScaled (202665863684139759/1000000000000000000:ℚ) (957911723102,961272031500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5613051364756,5628218944347), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5844384818343,5859071657351)⟩,⟨powerIntervalFromScaled (106450468856542389/250000000000000000:ℚ) (2851849591904,2857196301336), powerIntervalFromScaled (472807937280439759/1000000000000000000:ℚ) (3326247785483,3331718426489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6861937379608,6874023586743), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7183203449963,7194317124913)⟩,⟨powerIntervalFromScaled (73069332167492389/250000000000000000:ℚ) (1640569829936,1645002965277), powerIntervalFromScaled (347919335795239759/1000000000000000000:ℚ) (2119387099378,2124301780008)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8528642959749,8534988191682), powerIntervalFromScaled (15997712629/17131648000:ℚ) (8636817090208,8642733760412)⟩,⟨powerIntervalFromScaled (168744902220810653/1000000000000000000:ℚ) (731860242819,734722761271), powerIntervalFromScaled (190976819193500639/1000000000000000000:ℚ) (877834991669,881029210929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5844384818343,5859071657351), powerIntervalFromScaled (80721761461/102789888000:ℚ) (5961919503829,5976345623850)⟩,⟨powerIntervalFromScaled (435383715877010653/1000000000000000000:ℚ) (2946650346393,2952030665710), powerIntervalFromScaled (459402633334100639/1000000000000000000:ℚ) (3188591397500,3194037173960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7183203449963,7194317124913), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7346775789058,7357368389675)⟩,⟨powerIntervalFromScaled (297281439294510653/1000000000000000000:ℚ) (1682010612321,1686492917087), powerIntervalFromScaled (325520770172100639/1000000000000000000:ℚ) (1921951461041,1926689558627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (15997712629/17131648000:ℚ) (8636817090208,8642733760412), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8745717820812,8751196681161)⟩,⟨powerIntervalFromScaled (167696940777515839/1000000000000000000:ℚ) (725191050406,728037433728), powerIntervalFromScaled (94660410689524833/500000000000000000:ℚ) (866672260670,869842480848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80721761461/102789888000:ℚ) (5961919503829,5976345623850), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6080701664708,6094853322921)⟩,⟨powerIntervalFromScaled (433331276601515839/1000000000000000000:ℚ) (2926260675389,2931634155502), powerIntervalFromScaled (228405290008474833/500000000000000000:ℚ) (3162189332927,3167629337757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7346775789058,7357368389675), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7512311526279,7522359528515)⟩,⟨powerIntervalFromScaled (290580656042115839/1000000000000000000:ℚ) (1626594258903,1631010461377), powerIntervalFromScaled (159162475747024833/500000000000000000:ℚ) (1859844502632,1864520925241)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (17/64:ℚ) (586051183643,593872011483)⟩ ![
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8745717820812,8751196681161), powerIntervalFromScaled (952094167/1007744000:ℚ) (8855345747422,8860377500167)⟩,⟨powerIntervalFromScaled (41502831706064921/250000000000000000:ℚ) (714504873044,717325211005), powerIntervalFromScaled (187029811990562533/1000000000000000000:ℚ) (851304520040,854441348155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6080701664708,6094853322921), powerIntervalFromScaled (27405636781/34263296000:ℚ) (6200732912021,6214596233979)⟩,⟨powerIntervalFromScaled (107647363360764921/250000000000000000:ℚ) (2899093099179,2904457136654), powerIntervalFromScaled (453531427600962533/1000000000000000000:ℚ) (3128889297973,3134321553476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7512311526279,7522359528515), powerIntervalFromScaled (267237269/302323200:ℚ) (7679813525762,7689293168983)⟩,⟨powerIntervalFromScaled (70779939985664921/250000000000000000:ℚ) (1565594138719,1569934311052), powerIntervalFromScaled (310370441443862533/1000000000000000000:ℚ) (1791952648588,1796558101185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (586051183643,593872011483), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (952094167/1007744000:ℚ) (8855345747422,8860377500167), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8965701462910,8970276760902)⟩,⟨powerIntervalFromScaled (163691971046873573/1000000000000000000:ℚ) (699884132134,702668446804), powerIntervalFromScaled (184108215616534721/1000000000000000000:ℚ) (831834824198,834928750195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27405636781/34263296000:ℚ) (6200732912021,6214596233979), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678)⟩,⟨powerIntervalFromScaled (427162064669273573/1000000000000000000:ℚ) (2865246620146,2870598361257), powerIntervalFromScaled (449569499156634721/1000000000000000000:ℚ) (3088806198844,3094228424079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7679813525762,7689293168983), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7849284626241,7858171915061)⟩,⟨powerIntervalFromScaled (274902455630973573/1000000000000000000:ℚ) (1499278097055,1503531577051), powerIntervalFromScaled (301661437782534721/1000000000000000000:ℚ) (1718552855169,1723077249754)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (15/64:ℚ) (448342748690,454894867936)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8965701462910,8970276760902), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9076785557200,9080895004101)⟩,⟨powerIntervalFromScaled (40185745274623941/250000000000000000:ℚ) (681434387542,684172591213), powerIntervalFromScaled (18056069028197739/100000000000000000:ℚ) (808388295612,811429649883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678), powerIntervalFromScaled (3348482369/4111595520:ℚ) (6444549046995,6457793551105)⟩,⟨powerIntervalFromScaled (105763281599523941/250000000000000000:ℚ) (2824837420259,2830173698134), powerIntervalFromScaled (44492935215887739/100000000000000000:ℚ) (3042071994059,3047481543149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7849284626241,7858171915061), powerIntervalFromScaled (7726969997/8565824000:ℚ) (8020727641530,8028998347606)⟩,⟨powerIntervalFromScaled (66483161686998941/250000000000000000:ℚ) (1427944738611,1432100064836), powerIntervalFromScaled (29220237394887739/100000000000000000:ℚ) (1639951618305,1644384008391)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (448342748690,454894867936), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9076785557200,9080895004101), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9188598617294,9192232767790)⟩,⟨powerIntervalFromScaled (4911521370585163/31250000000000000:ℚ) (659284804910,661966661164), powerIntervalFromScaled (176392155376070989/1000000000000000000:ℚ) (781112638245,784091552486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3348482369/4111595520:ℚ) (6444549046995,6457793551105), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6568337094262,6581250857977)⟩,⟨powerIntervalFromScaled (3267709959687697/7812500000000000:ℚ) (2777999073465,2783316346724), powerIntervalFromScaled (439615806396570989/1000000000000000000:ℚ) (2988835947965,2994229750068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7726969997/8565824000:ℚ) (8020727641530,8028998347606), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8194145360994,8201775024788)⟩,⟨powerIntervalFromScaled (8006701817466413/31250000000000000:ℚ) (1351925491080,1355970342746), powerIntervalFromScaled (281997946943070989/1000000000000000000:ℚ) (1556486835663,1560815355204)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9188598617294,9192232767790), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9414413968483,9417068995372)⟩,⟨powerIntervalFromScaled (141695811008231291/1000000000000000000:ℚ) (566152035262,568584304474), powerIntervalFromScaled (7098700397336621/40000000000000000:ℚ) (788120268976,791115359327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6568337094262,6581250857977), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6819680956762,6831889936202)⟩,⟨powerIntervalFromScaled (400213716925231291/1000000000000000000:ℚ) (2603601927479,2608837902733), powerIntervalFromScaled (17579746489464621/40000000000000000:ℚ) (2987615728657,2993009153320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8194145360994,8201775024788), powerIntervalFromScaled (397992053/428291200:ℚ) (8546915950362,8553189234848)⟩,⟨powerIntervalFromScaled (228083787060631291/1000000000000000000:ℚ) (1139541880535,1143242957100), powerIntervalFromScaled (11076513422536621/40000000000000000:ℚ) (1515417609027,1519692584064)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9414413968483,9417068995372), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9874817771589,9875399075659)⟩,⟨powerIntervalFromScaled (27064510563388359/250000000000000000:ℚ) (381201924088,383065757725), powerIntervalFromScaled (43269716121577397/250000000000000000:ℚ) (759647529688,762576305716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6819680956762,6831889936202), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7337482744144,7348105406691)⟩,⟨powerIntervalFromScaled (90246852287588359/250000000000000000:ℚ) (2237390786145,2242397706911), powerIntervalFromScaled (108138041414602397/250000000000000000:ℚ) (2918532559611,2923903392152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8546915950362,8553189234848), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9276273700995,9279530728813)⟩,⟨powerIntervalFromScaled (41961219234538359/250000000000000000:ℚ) (726131328426,728979992151), powerIntervalFromScaled (64957166574602397/250000000000000000:ℚ) (1380041855862,1384128293686)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9874817771589,9875399075659), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (15579523780468081/500000000000000000:ℚ) (61142993448,61610047725), powerIntervalFromScaled (70104111420662769/500000000000000000:ℚ) (557439392598,559847193499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7337482744144,7348105406691), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (196970862792912769/500000000000000000:ℚ) (2543864336093,2549068508334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9276273700995,9279530728813), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (15579523780468081/500000000000000000:ℚ) (61142993448,61610047725), powerIntervalFromScaled (100031314950362769/500000000000000000:ℚ) (939885351964,943209176044)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2572575309/16000000000:ℚ) (681702123755,684441001871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371)⟩,⟨powerIntervalFromScaled (404529036629/10000000000000:ℚ) (89729546949,90363202952), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (762740155741/2500000000000:ℚ) (1747382810216,1751939590672)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13409507440505,13427989960445)⟩,⟨powerIntervalFromScaled (64589076607610653/1000000000000000000:ℚ) (178463050902,179538934651), powerIntervalFromScaled (157061786403234721/1000000000000000000:ℚ) (658625980322,661306143684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11525997448938,11533685094213)⟩,⟨powerIntervalFromScaled (32368700219965279/1000000000000000000:ℚ) (64662657873,65151153779), powerIntervalFromScaled (135549477834689347/1000000000000000000:ℚ) (530434850566,532765502922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15253529223600,15283795990232)⟩,⟨powerIntervalFromScaled (208018606745010653/1000000000000000000:ℚ) (995319157306,998753567626), powerIntervalFromScaled (342642389381934721/1000000000000000000:ℚ) (2072319077507,2077194257174)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13409507440505,13427989960445), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13683926387192,13704090444139)⟩,⟨powerIntervalFromScaled (24319946302942389/250000000000000000:ℚ) (325773567590,327443194764), powerIntervalFromScaled (149142118169939759/1000000000000000000:ℚ) (610406613240,612960128767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11525997448938,11533685094213), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11862635532578,11872152206721)⟩,⟨powerIntervalFromScaled (34051705571860241/1000000000000000000:ℚ) (69663002483,70181468864), powerIntervalFromScaled (22767803486232611/250000000000000000:ℚ) (295683890206,297242307126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15253529223600,15283795990232), powerIntervalFromScaled (15898569661/12848736000:ℚ) (15740553173152,15774113713203)⟩,⟨powerIntervalFromScaled (70420490880317389/250000000000000000:ℚ) (1553924628351,1558249855210), powerIntervalFromScaled (356144445076339759/1000000000000000000:ℚ) (2193421174216,2198394839106)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13683926387192,13704090444139), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13961296351372,13983186445084)⟩,⟨powerIntervalFromScaled (50552780094278549/500000000000000000:ℚ) (344773021111,346510697862), powerIntervalFromScaled (311759176773499/2000000000000000:ℚ) (651353974311,654015386040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11862635532578,11872152206721), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12204419416124,12215839213342)⟩,⟨powerIntervalFromScaled (41710269574901/2000000000000000:ℚ) (33893086780,34182082307), powerIntervalFromScaled (40511762636421451/500000000000000000:ℚ) (249012986304,250389629995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/12848736000:ℚ) (15740553173152,15774113713203), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16235705280057,16272687586657)⟩,⟨powerIntervalFromScaled (153384119392278549/500000000000000000:ℚ) (1761474275594,1766046626170), powerIntervalFromScaled (769659405088099/2000000000000000:ℚ) (2457870519840,2463025218176)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13961296351372,13983186445084), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14101089096339,14123859001283)⟩,⟨powerIntervalFromScaled (29040282649183271/250000000000000000:ℚ) (422787611426,424789103533), powerIntervalFromScaled (146461337679327763/1000000000000000000:ℚ) (594351895301,596861999193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12204419416124,12215839213342), powerIntervalFromScaled (7574335791/6852659200:ℚ) (12377243827132,12389643229642)⟩,⟨powerIntervalFromScaled (26960239484772237/1000000000000000000:ℚ) (49428147099,49821532794), powerIntervalFromScaled (14881640732016729/250000000000000000:ℚ) (158291525604,159274321477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16235705280057,16272687586657), powerIntervalFromScaled (32495752511/25697472000:ℚ) (16486334206316,16525075845826)⟩,⟨powerIntervalFromScaled (85900505866308271/250000000000000000:ℚ) (2080853442656,2085735902140), powerIntervalFromScaled (386583022133627763/1000000000000000000:ℚ) (2474343800344,2479508319341)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14101089096339,14123859001283), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14241620949568,14265281916912)⟩,⟨powerIntervalFromScaled (58436278658762803/500000000000000000:ℚ) (426598090498,428611880169), powerIntervalFromScaled (147984409409700487/1000000000000000000:ℚ) (603456533229,605991334461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7574335791/6852659200:ℚ) (12377243827132,12389643229642), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12551358028357,12564755868790)⟩,⟨powerIntervalFromScaled (22068195402499513/1000000000000000000:ℚ) (36829223145,37138647421), powerIntervalFromScaled (27755984801587197/500000000000000000:ℚ) (142855443805,143764421190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32495752511/25697472000:ℚ) (16486334206316,16525075845826), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16739000924282,16779534435670)⟩,⟨powerIntervalFromScaled (177698534157612803/500000000000000000:ℚ) (2186660560685,2191628996112), powerIntervalFromScaled (399409661285500487/1000000000000000000:ℚ) (2595918968544,2601150969282)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14241620949568,14265281916912), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14382892358535,14407455681218)⟩,⟨powerIntervalFromScaled (23413694961485359/200000000000000000:ℚ) (427649362541,429666535993), powerIntervalFromScaled (148993738843735819/1000000000000000000:ℚ) (609514426844,612065546661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12551358028357,12564755868790), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12726763119927,12741178332880)⟩,⟨powerIntervalFromScaled (17633995990064181/1000000000000000000:ℚ) (26487515561,26723200222), powerIntervalFromScaled (10391563462734641/200000000000000000:ℚ) (129619427756,130463122017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16739000924282,16779534435670), powerIntervalFromScaled (10987164879/8565824000:ℚ) (16993707326497,17036065426926)⟩,⟨powerIntervalFromScaled (73361294455765359/200000000000000000:ℚ) (2290589756301,2295635189771), powerIntervalFromScaled (411854713414535819/1000000000000000000:ℚ) (2715643133562,2720933272043)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14382892358535,14407455681218), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14524903768914,14550380781497)⟩,⟨powerIntervalFromScaled (58373014134940123/500000000000000000:ℚ) (425919588817,427931192503), powerIntervalFromScaled (149486131909656561/1000000000000000000:ℚ) (612476728083,615035794796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12726763119927,12741178332880), powerIntervalFromScaled (567930197/503872000:ℚ) (12903460195735,12918911817267)⟩,⟨powerIntervalFromScaled (13660764513343439/1000000000000000000:ℚ) (18201666699,18373912456), powerIntervalFromScaled (24433447795459877/500000000000000000:ℚ) (118448268714,119235292180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10987164879/8565824000:ℚ) (16993707326497,17036065426926), powerIntervalFromScaled (331943657/256974720:ℚ) (17250455293823,17294670877703)⟩,⟨powerIntervalFromScaled (188913762533040123/500000000000000000:ℚ) (2392433535830,2397547583632), powerIntervalFromScaled (423915141530256561/1000000000000000000:ℚ) (2833299668786,2838639255935)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (29/64:ℚ) (1837835224880,1852441026827)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14524903768914,14550380781497), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14667655624590,14694057703111)⟩,⟨powerIntervalFromScaled (115902454737146037/1000000000000000000:ℚ) (421404825706,423401842451), powerIntervalFromScaled (149458499933989741/1000000000000000000:ℚ) (612310369001,614868989996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12903460195735,12918911817267), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13081450343508,13097957510647)⟩,⟨powerIntervalFromScaled (10151519312410259/1000000000000000000:ℚ) (11766034767,11885117954), powerIntervalFromScaled (46241902580753963/1000000000000000000:ℚ) (109217413923,109956421743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17250455293823,17294670877703), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17509246695595,17555352833640)⟩,⟨powerIntervalFromScaled (388457607228046037/1000000000000000000:ℚ) (2491995267495,2497170127737), powerIntervalFromScaled (435588012986889741/1000000000000000000:ℚ) (2948682381518,2954063370860)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1837835224880,1852441026827), powerIntervalFromScaled (59/128:ℚ) (1906311948012,1921133519094)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14667655624590,14694057703111), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14739309357642,14766178248070)⟩,⟨powerIntervalFromScaled (61215628322144357/500000000000000000:ℚ) (456743875974,458853193987), powerIntervalFromScaled (1770962304156341/12500000000000000:ℚ) (566041499988,568473460040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13081450343508,13097957510647), powerIntervalFromScaled (77986081233/68526592000:ℚ) (13170930657630,13187972805377)⟩,⟨powerIntervalFromScaled (201794499209909/12500000000000000:ℚ) (23264002332,23475551877), powerIntervalFromScaled (18094635731955643/500000000000000000:ℚ) (76182770190,76739509331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17509246695595,17555352833640), powerIntervalFromScaled (67087344589/51394944000:ℚ) (17639409265452,17686473136937)⟩,⟨powerIntervalFromScaled (203295181872394357/500000000000000000:ℚ) (2664788550353,2670054977841), powerIntervalFromScaled (5421330915240091/12500000000000000:ℚ) (2929984634220,2935359379236)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1906311948012,1921133519094), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14739309357642,14766178248070), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14811148367672,14838486929505)⟩,⟨powerIntervalFromScaled (121700450320203277/1000000000000000000:ℚ) (452743158790,454839974927), powerIntervalFromScaled (35296450221283693/250000000000000000:ℚ) (563160099521,565583989063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77986081233/68526592000:ℚ) (13170930657630,13187972805377), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13260734644885,13278316595140)⟩,⟨powerIntervalFromScaled (3707808137841307/250000000000000000:ℚ) (20538797451,20729421010), powerIntervalFromScaled (35137419680996723/1000000000000000000:ℚ) (72951245951,73489124624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67087344589/51394944000:ℚ) (17639409265452,17686473136937), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17770083389775,17818113328072)⟩,⟨powerIntervalFromScaled (411710441101203277/1000000000000000000:ℚ) (2714245347609,2719534853506), powerIntervalFromScaled (109787110185458693/250000000000000000:ℚ) (2984167829260,2989560183388)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (61/128:ℚ) (2047276549664,2062506439771)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14811148367672,14838486929505), powerIntervalFromScaled (41295891653/34263296000:ℚ) (14883172709669,14910983807551)⟩,⟨powerIntervalFromScaled (120838048060664101/1000000000000000000:ℚ) (448036525134,450118565651), powerIntervalFromScaled (70281388708012207/500000000000000000:ℚ) (559512059956,561925700034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13260734644885,13278316595140), powerIntervalFromScaled (235453392581/205579776000:ℚ) (13350862439540,13368989026687)⟩,⟨powerIntervalFromScaled (6818350335187793/500000000000000000:ℚ) (18154570463,18326441426), powerIntervalFromScaled (34203324218035899/1000000000000000000:ℚ) (70119285184,70640458935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17770083389775,17818113328072), powerIntervalFromScaled (13510617343/10278988800:ℚ) (17901269299058,17950273659314)⟩,⟨powerIntervalFromScaled (416731550270964101/1000000000000000000:ℚ) (2763027448522,2768338399236), powerIntervalFromScaled (222245881296162207/500000000000000000:ℚ) (3037676478426,3043084780372)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (2047276549664,2062506439771), powerIntervalFromScaled (31/64:ℚ) (2119770678262,2135192637595)⟩ ![
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (14883172709669,14910983807551), powerIntervalFromScaled (20694917879/17131648000:ℚ) (14955382438513,14983668942224)⟩,⟨powerIntervalFromScaled (23968746483589889/200000000000000000:ℚ) (442629507131,444694481853), powerIntervalFromScaled (4368986406041887/31250000000000000:ℚ) (555100173016,557501369940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (235453392581/205579776000:ℚ) (13350862439540,13368989026687), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13441314175487,13459990246365)⟩,⟨powerIntervalFromScaled (24531844907343/1953125000000000:ℚ) (16088367897,16243607781), powerIntervalFromScaled (6677458918990111/200000000000000000:ℚ) (67674783746,68181400182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13510617343/10278988800:ℚ) (17901269299058,17950273659314), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18032967223099,18082954382186)⟩,⟨powerIntervalFromScaled (84330678271369889/200000000000000000:ℚ) (2811113711854,2816444542353), powerIntervalFromScaled (14054253405923137/31250000000000000:ℚ) (3090488473729,3095911135478)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2119770678262,2135192637595), powerIntervalFromScaled (63/128:ℚ) (2193610118787,2209215771568)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (14955382438513,14983668942224), powerIntervalFromScaled (41483779863/34263296000:ℚ) (15027777608976,15056542393421)⟩,⟨powerIntervalFromScaled (7419824406709263/62500000000000000:ℚ) (436528856560,438574457387), powerIntervalFromScaled (69459909862586261/500000000000000000:ℚ) (549928331136,552314874681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13441314175487,13459990246365), powerIntervalFromScaled (236948541463/205579776000:ℚ) (13532089986253,13551320400124)⟩,⟨powerIntervalFromScaled (5801189802263739/500000000000000000:ℚ) (14318045010,14458718879), powerIntervalFromScaled (2043102237203237/62500000000000000:ℚ) (65606976932,66101175956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18032967223099,18082954382186), powerIntervalFromScaled (22672942947/17131648000:ℚ) (18165177391009,18216155747463)⟩,⟨powerIntervalFromScaled (26654729310371763/62500000000000000:ℚ) (2858483536969,2863832749710), powerIntervalFromScaled (227440577564686261/500000000000000000:ℚ) (3142582240450,3148017746217)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2193610118787,2209215771568), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (41483779863/34263296000:ℚ) (15027777608976,15056542393421), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (4698324554805313/40000000000000000:ℚ) (429742578665,431766478136), powerIntervalFromScaled (137899202607008797/1000000000000000000:ℚ) (544001550464,546371212077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (236948541463/205579776000:ℚ) (13532089986253,13551320400124), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516)⟩,⟨powerIntervalFromScaled (10763256133891203/1000000000000000000:ℚ) (12822525452,12950638692), powerIntervalFromScaled (1284425936086687/40000000000000000:ℚ) (63906547343,64390461878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22672942947/17131648000:ℚ) (18165177391009,18216155747463), powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183)⟩,⟨powerIntervalFromScaled (17247923682937313/40000000000000000:ℚ) (2905116850908,2910483014741), powerIntervalFromScaled (459926581032808797/1000000000000000000:ℚ) (3193936724674,3199383629827)⟩⟩]))

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (65/128:ℚ) (2345336962915,2361283945314)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (41671668073/34263296000:ℚ) (15173124493304,15202854484402)⟩,⟨powerIntervalFromScaled (58033099171442767/500000000000000000:ℚ) (422279970517,424279820442), powerIntervalFromScaled (136745379375512221/1000000000000000000:ℚ) (537325996948,539676527989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516), powerIntervalFromScaled (15896246023/13705318400:ℚ) (13714614364500,13734968091700)⟩,⟨powerIntervalFromScaled (10043259894687779/1000000000000000000:ℚ) (11582110567,11699607460), powerIntervalFromScaled (15825314364907233/500000000000000000:ℚ) (62565726594,63041483782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18431135371470,18484121404645)⟩,⟨powerIntervalFromScaled (217910186946292767/500000000000000000:ℚ) (2950994096268,2956375845312), powerIntervalFromScaled (464872071399812221/1000000000000000000:ℚ) (3244531381573,3249988311532)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2345336962915,2361283945314), powerIntervalFromScaled (33/64:ℚ) (2423230279069,2439334439408)⟩ ![
    ⟨⟨powerIntervalFromScaled (41671668073/34263296000:ℚ) (15173124493304,15202854484402), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15246076316174,15276293243400)⟩,⟨powerIntervalFromScaled (7158821495799953/62500000000000000:ℚ) (414151664388,416125094564), powerIntervalFromScaled (27091604073807673/200000000000000000:ℚ) (529909015797,532238145811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15896246023/13705318400:ℚ) (13714614364500,13734968091700), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13806363197203,13827285919442)⟩,⟨powerIntervalFromScaled (1888542405352327/200000000000000000:ℚ) (10578837357,10687601965), powerIntervalFromScaled (1956866809225047/62500000000000000:ℚ) (61578387957,62048110785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18431135371470,18484121404645), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18564883638842,18618886194421)⟩,⟨powerIntervalFromScaled (27521389484337453/62500000000000000:ℚ) (2996096219814,3001492252308), powerIntervalFromScaled (93943463094227673/200000000000000000:ℚ) (3294346164405,3299811813511)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2423230279069,2439334439408), powerIntervalFromScaled (67/128:ℚ) (2502480734565,2518732780463)⟩ ![
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15246076316174,15276293243400), powerIntervalFromScaled (41859556283/34263296000:ℚ) (15319213798674,15349920557355)⟩,⟨powerIntervalFromScaled (112882654697367953/1000000000000000000:ℚ) (405369676703,407314293742), powerIntervalFromScaled (134036800395167939/1000000000000000000:ℚ) (521759164596,524064599631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13806363197203,13827285919442), powerIntervalFromScaled (239938839227/205579776000:ℚ) (13898436635172,13919933261118)⟩,⟨powerIntervalFromScaled (8961929228532061/1000000000000000000:ℚ) (9796877211,9898737004), powerIntervalFromScaled (31088657199732047/1000000000000000000:ℚ) (60940127109,61405936421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18564883638842,18618886194421), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18699145059735,18754172622357)⟩,⟨powerIntervalFromScaled (444763386964167953/1000000000000000000:ℚ) (3040404661801,3045813738934), powerIntervalFromScaled (474462006895367939/1000000000000000000:ℚ) (3343361514160,3348834644528)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2502480734565,2518732780463), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (41859556283/34263296000:ℚ) (15319213798674,15349920557355), powerIntervalFromScaled (616963241/503872000:ℚ) (15392536995040,15423736485586)⟩,⟨powerIntervalFromScaled (111090438631477249/1000000000000000000:ℚ) (395947463272,397860849546), powerIntervalFromScaled (26496279720487903/200000000000000000:ℚ) (512886250423,515165671405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (13898436635172,13919933261118), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13990834810116,14012910260717)⟩,⟨powerIntervalFromScaled (1720244776892097/200000000000000000:ℚ) (9222957974,9319690536), powerIntervalFromScaled (30987277718722751/1000000000000000000:ℚ) (60648328362,61112345162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18699145059735,18754172622357), powerIntervalFromScaled (1017399767/755808000:ℚ) (18833919859885,18889980935576)⟩,⟨powerIntervalFromScaled (449083564737577249/1000000000000000000:ℚ) (3083901345930,3089322290652), powerIntervalFromScaled (95821168720287903/200000000000000000:ℚ) (3391558349817,3397037790158)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (69/128:ℚ) (2665064468265,2681583519828)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15392536995040,15423736485586), powerIntervalFromScaled (42047444493/34263296000:ℚ) (15466045959400,15497741087298)⟩,⟨powerIntervalFromScaled (27291051889129067/250000000000000000:ℚ) (385899981546,387779694287), powerIntervalFromScaled (65395749179598657/500000000000000000:ℚ) (503301371402,505552432576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13990834810116,14012910260717), powerIntervalFromScaled (241433988109/205579776000:ℚ) (14083557853389,14106217061843)⟩,⟨powerIntervalFromScaled (4180452093151343/500000000000000000:ℚ) (8846781216,8940124129), powerIntervalFromScaled (7751502733970933/250000000000000000:ℚ) (60702214137,61166562114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18833919859885,18889980935576), powerIntervalFromScaled (23138685073/17131648000:ℚ) (18969208264365,19026311380486)⟩,⟨powerIntervalFromScaled (113325623510254067/250000000000000000:ℚ) (3126568669919,3132000365722), powerIntervalFromScaled (241824263838998657/500000000000000000:ℚ) (3438918059188,3444402703618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2665064468265,2681583519828), powerIntervalFromScaled (35/64:ℚ) (2748403358592,2765041092178)⟩ ![
    ⟨⟨powerIntervalFromScaled (42047444493/34263296000:ℚ) (15466045959400,15497741087298), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15539740745782,15571934421582)⟩,⟨powerIntervalFromScaled (53551838508089559/500000000000000000:ℚ) (375243760924,377087331498), powerIntervalFromScaled (25793357427284843/200000000000000000:ℚ) (493016963141,495237290603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241433988109/205579776000:ℚ) (14083557853389,14106217061843), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14176605895990,14199853807715)⟩,⟨powerIntervalFromScaled (1648254850055157/200000000000000000:ℚ) (8661397415,8753061072), powerIntervalFromScaled (15572566792460441/500000000000000000:ℚ) (61102876030,61569684191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (18969208264365,19026311380486), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19105010497591,19163164202780)⟩,⟨powerIntervalFromScaled (228709953756339559/500000000000000000:ℚ) (3168389496635,3173830886326), powerIntervalFromScaled (97617953051244843/200000000000000000:ℚ) (3485422490283,3490911297107)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2748403358592,2765041092178), powerIntervalFromScaled (71/128:ℚ) (2833110614450,2849856861385)⟩ ![
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15539740745782,15571934421582), powerIntervalFromScaled (42235332703/34263296000:ℚ) (15613621408103,15646316547416)⟩,⟨powerIntervalFromScaled (20981713235334987/200000000000000000:ℚ) (363996982208,365801915610), powerIntervalFromScaled (992241846847959/7812500000000000:ℚ) (482046850669,484234040990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14176605895990,14199853807715), powerIntervalFromScaled (80976378997/68526592000:ℚ) (14269979068565,14293820641174)⟩,⟨powerIntervalFromScaled (128791159807207/15625000000000000:ℚ) (8663497838,8755180555), powerIntervalFromScaled (6280983760505013/200000000000000000:ℚ) (61853286520,62324691830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19105010497591,19163164202780), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19241326783324,19300539647447)⟩,⟨powerIntervalFromScaled (92287108271514987/200000000000000000:ℚ) (3209347145767,3214797230216), powerIntervalFromScaled (15388414574988711/31250000000000000:ℚ) (3531053943200,3536545933679)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2833110614450,2849856861385), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (42235332703/34263296000:ℚ) (15613621408103,15646316547416), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15687688000180,15720887523664)⟩,⟨powerIntervalFromScaled (6411162358047457/62500000000000000:ℚ) (352179567625,353943342221), powerIntervalFromScaled (2498234029709759/20000000000000000:ℚ) (470406306503,472557925485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80976378997/68526592000:ℚ) (14269979068565,14293820641174), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14363677501411,14388117704680)⟩,⟨powerIntervalFromScaled (167305608258241/20000000000000000:ℚ) (8853586557,8946991003), powerIntervalFromScaled (1986602264065043/62500000000000000:ℚ) (62958291146,63436441064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19241326783324,19300539647447), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19378157344677,19438437958769)⟩,⟨powerIntervalFromScaled (29084320953178707/62500000000000000:ℚ) (3249425385986,3254883222855), powerIntervalFromScaled (9933334899919759/20000000000000000:ℚ) (3575795162465,3581289419566)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (73/128:ℚ) (3006641070591,3023572987447)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15687688000180,15720887523664), powerIntervalFromScaled (42423220913/34263296000:ℚ) (15761940575724,15795647409080)⟩,⟨powerIntervalFromScaled (100113497796589257/1000000000000000000:ℚ) (339813283108,341533350677), powerIntervalFromScaled (61340360765207383/500000000000000000:ℚ) (458112115671,460225697242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14363677501411,14388117704680), powerIntervalFromScaled (14377899169/12092928000:ℚ) (14457701324475,14482745140317)⟩,⟨powerIntervalFromScaled (4304752672942617/500000000000000000:ℚ) (9236010057,9332859808), powerIntervalFromScaled (32287552080310743/1000000000000000000:ℚ) (64424581760,64911636571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19378157344677,19438437958769), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19515502404113,19576859380332)⟩,⟨powerIntervalFromScaled (469160432246289257/1000000000000000000:ℚ) (3288608427583,3294073130046), powerIntervalFromScaled (250400959327807383/500000000000000000:ℚ) (3619629329844,3625124996969)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (3006641070591,3023572987447), powerIntervalFromScaled (37/64:ℚ) (3095469613747,3112478267293)⟩ ![
    ⟨⟨powerIntervalFromScaled (42423220913/34263296000:ℚ) (15761940575724,15795647409080), powerIntervalFromScaled (21258582509/17131648000:ℚ) (15836379188343,15870596262303)⟩,⟨powerIntervalFromScaled (97512995848035683/1000000000000000000:ℚ) (326921854876,328595641017), powerIntervalFromScaled (120313719340823521/1000000000000000000:ℚ) (445182648636,447255693914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14377899169/12092928000:ℚ) (14457701324475,14482745140317), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14552050667359,14577703089796)⟩,⟨powerIntervalFromScaled (8975597909876479/1000000000000000000:ℚ) (9818842298,9920897295), powerIntervalFromScaled (32910929276864317/1000000000000000000:ℚ) (66260652215,66758787069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19515502404113,19576859380332), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19653362183457,19715804155025)⟩,⟨powerIntervalFromScaled (472869178686935683/1000000000000000000:ℚ) (3326880915545,3332351650984), powerIntervalFromScaled (504834508613023521/1000000000000000000:ℚ) (3662540057559,3668036337263)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3095469613747,3112478267293), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (21258582509/17131648000:ℚ) (15836379188343,15870596262303), powerIntervalFromScaled (10676263307/8565824000:ℚ) (15985814738721,16021061106174)⟩,⟨powerIntervalFromScaled (8444224966540681/100000000000000000:ℚ) (264604519336,266043236558), powerIntervalFromScaled (125343097744764557/1000000000000000000:ℚ) (472795563400,474954518345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14552050667359,14577703089796), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14741726429274,14768611095258)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4399060243299319/100000000000000000:ℚ) (101493838819,102191774852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19653362183457,19715804155025), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19930626785979,19995264731911)⟩,⟨powerIntervalFromScaled (46614054917680681/100000000000000000:ℚ) (3257549375860,3263008693898), powerIntervalFromScaled (522763460318464557/1000000000000000000:ℚ) (3855264288911,3860754187159)⟩⟩])

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (15985814738721,16021061106174), powerIntervalFromScaled (21446470719/17131648000:ℚ) (16135995078120,16172282522176)⟩,⟨powerIntervalFromScaled (78251965154698723/1000000000000000000:ℚ) (236597121226,237923291741), powerIntervalFromScaled (119964191591309283/1000000000000000000:ℚ) (443283438377,445350482291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14741726429274,14768611095258), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14932705817114,14960842847338)⟩,⟨powerIntervalFromScaled (1179775892490717/1000000000000000000:ℚ) (497802996,505221166), powerIntervalFromScaled (46156865790001277/1000000000000000000:ℚ) (108922401563,109659856030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19930626785979,19995264731911), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20209952914142,20276821618812)⟩,⟨powerIntervalFromScaled (472733169880498723/1000000000000000000:ℚ) (3325474872273,3330945397754), powerIntervalFromScaled (530418101254909283/1000000000000000000:ℚ) (3938502909332,3943985560433)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (21446470719/17131648000:ℚ) (16135995078120,16172282522176), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16286920631716,16324260975447)⟩,⟨powerIntervalFromScaled (17878708167776073/250000000000000000:ℚ) (207278345212,208481351690), powerIntervalFromScaled (3563643995430661/31250000000000000:ℚ) (411473697439,413438371213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14932705817114,14960842847338), powerIntervalFromScaled (1040238779/856582400:ℚ) (15124989855422,15154399466452)⟩,⟨powerIntervalFromScaled (46086610089357/15625000000000000:ℚ) (1913577980,1938193533), powerIntervalFromScaled (12203523357373927/250000000000000000:ℚ) (118260241717,119046298201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20209952914142,20276821618812), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20491342319827,20560476734264)⟩,⟨powerIntervalFromScaled (119727654068326073/250000000000000000:ℚ) (3389527715958,3395006911185), powerIntervalFromScaled (8400909120866893/15625000000000000:ℚ) (4017754334335,4023227643983)⟩⟩])

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16286920631716,16324260975447), powerIntervalFromScaled (21634358929/17131648000:ℚ) (16438591823067,16476996929371)⟩,⟨powerIntervalFromScaled (12845769237993157/200000000000000000:ℚ) (177002338111,178071600707), powerIntervalFromScaled (6722382369476649/62500000000000000:ℚ) (377585741358,379437293533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15124989855422,15154399466452), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15318579563381,15349282067226)⟩,⟨powerIntervalFromScaled (325835518929601/62500000000000000:ℚ) (4419193430,4470450679), powerIntervalFromScaled (10392846287886843/200000000000000000:ℚ) (129642942161,130486754140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20491342319827,20560476734264), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20774796745017,20846231986089)⟩,⟨powerIntervalFromScaled (96934203000213157/200000000000000000:ℚ) (3449606885443,3455092569228), powerIntervalFromScaled (34030101473964149/62500000000000000:ℚ) (4092905241701,4098367536808)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (21634358929/17131648000:ℚ) (16438591823067,16476996929371), powerIntervalFromScaled (10864151517/8565824000:ℚ) (16591009074128,16630490845602)⟩,⟨powerIntervalFromScaled (14098010903643119/250000000000000000:ℚ) (146195877430,147121032785), powerIntervalFromScaled (12565817825637569/125000000000000000:ℚ) (341875478054,343602880375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15318579563381,15349282067226), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15513475954883,15545491758559)⟩,⟨powerIntervalFromScaled (996670762399931/125000000000000000:ℚ) (8250817213,8338740256), powerIntervalFromScaled (13902295588506881/250000000000000000:ℚ) (143223214028,144133978243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20774796745017,20846231986089), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21060317921916,21134089271521)⟩,⟨powerIntervalFromScaled (122503133952393119/250000000000000000:ℚ) (3505617732583,3511108057743), powerIntervalFromScaled (68860798149625069/125000000000000000:ℚ) (4163848518771,4169298525310)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (10864151517/8565824000:ℚ) (16591009074128,16630490845602), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16898083435252,16939754402999)⟩,⟨powerIntervalFromScaled (23741976519605591/1000000000000000000:ℚ) (41006125404,41344010791), powerIntervalFromScaled (108440871845309101/1000000000000000000:ℚ) (382148331699,384015371070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15513475954883,15545491758559), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15907192817936,15941896820252)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (84011335404894409/1000000000000000000:ℚ) (262622663600,264053568729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21060317921916,21134089271521), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21637567411455,21716117479958)⟩,⟨powerIntervalFromScaled (470672861298405591/1000000000000000000:ℚ) (3304198885367,3309666125232), powerIntervalFromScaled (586077179541209101/1000000000000000000:ℚ) (4560509956034,4565858835966)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16898083435252,16939754402999), powerIntervalFromScaled (11052039727/8565824000:ℚ) (17208147059132,17252055306686)⟩,⟨powerIntervalFromScaled (2016532791365411/500000000000000000:ℚ) (3030542605,3067420161), powerIntervalFromScaled (91745242737908923/1000000000000000000:ℚ) (298905275008,300475809522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15907192817936,15941896820252), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16306148451973,16343623410581)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (47527998074434589/500000000000000000:ℚ) (314889148579,316519049362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21637567411455,21716117479958), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22223104454892,22306576330439)⟩,⟨powerIntervalFromScaled (238990731601515411/500000000000000000:ℚ) (3379868567946,3385346572347), powerIntervalFromScaled (597197345113208923/1000000000000000000:ℚ) (4688229749376,4693534881893)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (11052039727/8565824000:ℚ) (17208147059132,17252055306686), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17521203264960,17567397188829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9100553912119063/125000000000000000:ℚ) (212794110725,214020738158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16306148451973,16343623410581), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16710350783303,16750680200921)⟩,⟨powerIntervalFromScaled (1108408436730937/125000000000000000:ℚ) (9645191332,9745701055), powerIntervalFromScaled (21623193960829689/200000000000000000:ℚ) (380467011518,382328353385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22223104454892,22306576330439), powerIntervalFromScaled (157715779/107072800:ℚ) (22816942569490,22905480632277)⟩,⟨powerIntervalFromScaled (96715926097550311/200000000000000000:ℚ) (3438198206419,3443682779071), powerIntervalFromScaled (75826596955219063/125000000000000000:ℚ) (4797247152040,4802510829505)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17521203264960,17567397188829), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18156306577336,18207218285290)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1565546811399671/15625000000000000:ℚ) (340219860364,341941375515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16710350783303,16750680200921), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17534526848085,17580818639928)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5665007627977467/31250000000000000:ℚ) (813126683595,816178743364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22816942569490,22905480632277), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24029575355953,24128684041737)⟩,⟨powerIntervalFromScaled (3354522925964227/7812500000000000:ℚ) (2887124364278,2892484121338), powerIntervalFromScaled (337946458979503021/500000000000000000:ℚ) (5623521546387,5628356341178)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18156306577336,18207218285290), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18803419443645,18859246227975)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32117743675550549/200000000000000000:ℚ) (680473616547,683209398680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17534526848085,17580818639928), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18379782866008,18432379824484)⟩,⟨powerIntervalFromScaled (7574293558411079/1000000000000000000:ℚ) (7651174571,7733578767), powerIntervalFromScaled (44553338260570549/200000000000000000:ℚ) (1100719511651,1104351645644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24029575355953,24128684041737), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25275571053729,25385843090119)⟩,⟨powerIntervalFromScaled (85347631896789451/200000000000000000:ℚ) (2861069263110,2866419445340), powerIntervalFromScaled (687772033005088921/1000000000000000000:ℚ) (5769356577769,5774096046399)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18803419443645,18859246227975), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (187519027817862769/500000000000000000:ℚ) (2366522885014,2371620101729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18379782866008,18432379824484), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (208700856699712769/500000000000000000:ℚ) (2769559324789,2774873048788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25275571053729,25385843090119), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (136088552686337231/500000000000000000:ℚ) (1477487105888,1481711151445), powerIntervalFromScaled (825160714335123051/1000000000000000000:ℚ) (7539712060518,7542891529469)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T20Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T20Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T20Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T20Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T20Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T20Pack4Fast.wy smallRowParametersB3T20Pack4Fast.wz smallRowParametersB3T20Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T21Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9192715273129/8000000000000:ℚ),(4776851273129/8000000000000:ℚ),(-42889/125000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4478674100742,4495516583095), powerIntervalFromScaled (28611583/66920500:ℚ) (1622941996759,1636790785679)⟩,⟨powerIntervalFromScaled (81147099837837231/500000000000000000:ℚ) (691119636688,693882138425), powerIntervalFromScaled (483978086047403021/500000000000000000:ℚ) (9532683497513,9533364634814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (273875517/1070728000:ℚ) (540568168098,547988857338)⟩,⟨powerIntervalFromScaled (27028408404787231/500000000000000000:ℚ) (137386666086,138268903505), powerIntervalFromScaled (353973205254453021/500000000000000000:ℚ) (6019744092727,6024307140724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (85843723/377904000:ℚ) (419314517855,425575510339)⟩,⟨powerIntervalFromScaled (20965725892637231/500000000000000000:ℚ) (94589954408,95250432175), powerIntervalFromScaled (353973205254453021/500000000000000000:ℚ) (6019744092727,6024307140724)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1622941996759,1636790785679), powerIntervalFromScaled (44982853/267682000:ℚ) (219996389025,223955263652)⟩,⟨powerIntervalFromScaled (107729764780210311/200000000000000000:ℚ) (4028637256446,4034109100042), powerIntervalFromScaled (1035519009503212221/1000000000000000000:ℚ) (10525464937475,10526270917550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (540568168098,547988857338), powerIntervalFromScaled (85987307/1606092000:ℚ) (19025707148,19590890102)⟩,⟨powerIntervalFromScaled (103710351142670311/200000000000000000:ℚ) (3809708007488,3815200739734), powerIntervalFromScaled (926638816669112221/1000000000000000000:ℚ) (8940782023974,8942276622225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (419314517855,425575510339), powerIntervalFromScaled (3978399/1070728000:ℚ) (63075751,66705579)⟩,⟨powerIntervalFromScaled (103328502888130311/200000000000000000:ℚ) (3789113596917,3794607343975), powerIntervalFromScaled (914397481969212221/1000000000000000000:ℚ) (8767757966750,8769479486186)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB3T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (219996389025,223955263652), powerIntervalFromScaled (12240313/133841000:ℚ) (59837738326,61286262462)⟩,⟨powerIntervalFromScaled (34557269069053313/40000000000000000:ℚ) (8065987713291,8068576307533), powerIntervalFromScaled (1092038316723934721/1000000000000000000:ℚ) (11379050993192,11381249177339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (19025707148,19590890102), powerIntervalFromScaled (477677323/3212184000:ℚ) (169353902566,172612350637)⟩,⟨powerIntervalFromScaled (34111964716353313/40000000000000000:ℚ) (7913715338991,7916480314174), powerIntervalFromScaled (1071601879368934721/1000000000000000000:ℚ) (11067965501446,11069644802335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (63075751,66705579), powerIntervalFromScaled (1507084079/6424368000:ℚ) (449217982981,455778739298)⟩,⟨powerIntervalFromScaled (32979299161709313/40000000000000000:ℚ) (7530607111437,7533796331522), powerIntervalFromScaled (1069636482783634721/1000000000000000000:ℚ) (11038193077341,11039823399388)⟩⟩]) (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (59837738326,61286262462), powerIntervalFromScaled (167385983/1070728000:ℚ) (188471394714,192001687240)⟩,⟨powerIntervalFromScaled (262408078196148941/250000000000000000:ℚ) (10736621804880,10737762844735), powerIntervalFromScaled (43613743913208621/40000000000000000:ℚ) (11353149537666,11355304027825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (169353902566,172612350637), powerIntervalFromScaled (853453743/4282912000:ℚ) (316813288637,321965235811)⟩,⟨powerIntervalFromScaled (259158989481873941/250000000000000000:ℚ) (10542127493503,10542959684513), powerIntervalFromScaled (43175679256248621/40000000000000000:ℚ) (11186223201206,11188098229972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (449217982981,455778739298), powerIntervalFromScaled (7511550001/25697472000:ℚ) (719276389182,728177763830)⟩,⟨powerIntervalFromScaled (249003676281398941/250000000000000000:ℚ) (9941491572165,9941578665995), powerIntervalFromScaled (42056222934588621/40000000000000000:ℚ) (10763246843014,10764430575062)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (188471394714,192001687240), powerIntervalFromScaled (118424731/535364000:ℚ) (396148065514,402169940684)⟩,⟨powerIntervalFromScaled (263895238937763359/250000000000000000:ℚ) (10826021977115,10827306756592), powerIntervalFromScaled (273918280465802397/250000000000000000:ℚ) (11434667356249,11436959659507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (316813288637,321965235811), powerIntervalFromScaled (1605006583/6424368000:ℚ) (514000229308,521178928495)⟩,⟨powerIntervalFromScaled (260920014242488359/250000000000000000:ℚ) (10647403998032,10648402702870), powerIntervalFromScaled (270709733117727397/250000000000000000:ℚ) (11238677250496,11240639696379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (719276389182,728177763830), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1057724642688,1068886591179)⟩,⟨powerIntervalFromScaled (247227322675388359/250000000000000000:ℚ) (9837448985724,9837689684165), powerIntervalFromScaled (260648155604102397/250000000000000000:ℚ) (10631130174797,10632103037393)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (396148065514,402169940684), powerIntervalFromScaled (18788821/53536400:ℚ) (1063740710949,1074937656364)⟩,⟨powerIntervalFromScaled (503374885746718081/500000000000000000:ℚ) (10099194705430,10099343752713), powerIntervalFromScaled (544037596724412769/500000000000000000:ℚ) (11318509520505,11320605713682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (514000229308,521178928495), powerIntervalFromScaled (18788821/53536400:ℚ) (1063740710949,1074937656364)⟩,⟨powerIntervalFromScaled (503374885746718081/500000000000000000:ℚ) (10099194705430,10099343752713), powerIntervalFromScaled (538144988534712769/500000000000000000:ℚ) (11139085249117,11140882034504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1057724642688,1068886591179), powerIntervalFromScaled (747574441/1606092000:ℚ) (1946578021045,1961521059259)⟩,⟨powerIntervalFromScaled (459045715601968081/500000000000000000:ℚ) (8819855905565,8821509629644), powerIntervalFromScaled (510958767865712769/500000000000000000:ℚ) (10323234248142,10323725278144)⟩⟩]))

private theorem firstLRChecked : firstLR.check smallRowParametersB3T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  by decide +kernel

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T21Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1063740710949,1074937656364), powerIntervalFromScaled (257351689/535364000:ℚ) (2085540450319,2100873190806)⟩,⟨powerIntervalFromScaled (4588013404597/5000000000000:ℚ) (8812957113856,8814619841790), powerIntervalFromScaled (517381195887631919/500000000000000000:ℚ) (10514182538758,10514970793547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1063740710949,1074937656364), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1828752886528,1843329181275)⟩,⟨powerIntervalFromScaled (377342832749/400000000000:ℚ) (9178822377753,9179996646239), powerIntervalFromScaled (517381195887631919/500000000000000000:ℚ) (10514182538758,10514970793547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1946578021045,1961521059259), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3127333988188,3144367245219)⟩,⟨powerIntervalFromScaled (8132532754781/10000000000000:ℚ) (7380373134825,7383720865813), powerIntervalFromScaled (473239330382831919/500000000000000000:ℚ) (9223489391400,9224602518840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2085540450319,2100873190806), powerIntervalFromScaled (10212974/16730125:ℚ) (3477743171749,3494950074274)⟩,⟨powerIntervalFromScaled (197841182809497603/250000000000000000:ℚ) (7090326225662,7093966996460), powerIntervalFromScaled (244498368364876059/250000000000000000:ℚ) (9678294809877,9678767297716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1828752886528,1843329181275), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2816880180874,2833606564783)⟩,⟨powerIntervalFromScaled (214374770546772603/250000000000000000:ℚ) (7977888571664,7980579741230), powerIntervalFromScaled (250918057459651059/250000000000000000:ℚ) (10053928451641,10054009301233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3127333988188,3144367245219), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4609255960336,4625968216217)⟩,⟨powerIntervalFromScaled (169565729260922603/250000000000000000:ℚ) (5652521712542,5657337996024), powerIntervalFromScaled (218453529918151059/250000000000000000:ℚ) (8201933965144,8204361464883)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3477743171749,3494950074274), powerIntervalFromScaled (396278647/535364000:ℚ) (5253058360857,5268884891543)⟩,⟨powerIntervalFromScaled (658848720486965279/1000000000000000000:ℚ) (5416373117341,5421333579363), powerIntervalFromScaled (459756380677871451/500000000000000000:ℚ) (8839928014957,8841555496490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2816880180874,2833606564783), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4034556958555,4051706018587)⟩,⟨powerIntervalFromScaled (780566607782565279/1000000000000000000:ℚ) (6948614472828,6952392026009), powerIntervalFromScaled (492799530221621451/500000000000000000:ℚ) (9789097771488,9789409296616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4609255960336,4625968216217), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6400121703881,6413482218913)⟩,⟨powerIntervalFromScaled (544388987749965279/1000000000000000000:ℚ) (4091882007931,4097344466926), powerIntervalFromScaled (403180741248521451/500000000000000000:ℚ) (7288649056040,7292091327972)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5253058360857,5268884891543), powerIntervalFromScaled (232871063/267682000:ℚ) (7422021435438,7432368614630)⟩,⟨powerIntervalFromScaled (522687700985972237/1000000000000000000:ℚ) (3854443304274,3859933260734), powerIntervalFromScaled (34400552437670687/40000000000000000:ℚ) (8012292568550,8014943852729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4034556958555,4051706018587), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5487265030163,5502675462158)⟩,⟨powerIntervalFromScaled (715657016233172237/1000000000000000000:ℚ) (6116335321692,6120826123151), powerIntervalFromScaled (39274558046878687/40000000000000000:ℚ) (9734632000893,9735022883045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6400121703881,6413482218913), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8506660524999,8513092068309)⟩,⟨powerIntervalFromScaled (414615355618072237/1000000000000000000:ℚ) (2742433923377,2747735979316), powerIntervalFromScaled (29812299065574687/40000000000000000:ℚ) (6492307516960,6496495757964)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB3T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7422021435438,7432368614630), powerIntervalFromScaled (107041121/107072800:ℚ) (9993669575524,9993699147629)⟩,⟨powerIntervalFromScaled (384170154301787779/1000000000000000000:ℚ) (2451682853248,2456833820212), powerIntervalFromScaled (199970632899273927/250000000000000000:ℚ) (7202754503655,7206283747455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5487265030163,5502675462158), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7179795347414,7190919696017)⟩,⟨powerIntervalFromScaled (664448099462987779/1000000000000000000:ℚ) (5484151581845,5489072205359), powerIntervalFromScaled (248339543031148927/250000000000000000:ℚ) (9902551780400,9902696554478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8506660524999,8513092068309), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10930253357281,10934818814514)⟩,⟨powerIntervalFromScaled (290058187613287779/1000000000000000000:ℚ) (1622298361286,1626709322837), powerIntervalFromScaled (172854655660248927/250000000000000000:ℚ) (5814362968091,5819071900830)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993669575524,9993699147629), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11425863577811,11433016068845)⟩,⟨powerIntervalFromScaled (24802498008810851/62500000000000000:ℚ) (2571413589672,2576632685957), powerIntervalFromScaled (635991973340794409/1000000000000000000:ℚ) (5142513100059,5147621475070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7179795347414,7190919696017), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8117343922355,8125259613979)⟩,⟨powerIntervalFromScaled (45475975851723351/62500000000000000:ℚ) (6267109353677,6271482846667), powerIntervalFromScaled (917379396151794409/1000000000000000000:ℚ) (8809805986147,8811472824048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10930253357281,10934818814514), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12259462941248,12271193490518)⟩,⟨powerIntervalFromScaled (19563889123354601/62500000000000000:ℚ) (1814495974505,1819125411801), powerIntervalFromScaled (542333595165094409/1000000000000000000:ℚ) (4069199662972,4074665656699)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11425863577811,11433016068845), powerIntervalFromScaled (151167271/133841000:ℚ) (12960152688553,12975939266107)⟩,⟨powerIntervalFromScaled (335866361319991077/1000000000000000000:ℚ) (2012377585527,2017200142869), powerIntervalFromScaled (119228891444069689/200000000000000000:ℚ) (4676088648906,4681398165676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8117343922355,8125259613979), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9116412954309,9120354681705)⟩,⟨powerIntervalFromScaled (721424819760191077/1000000000000000000:ℚ) (6188909352058,6193344371699), powerIntervalFromScaled (185399284553189689/200000000000000000:ℚ) (8945852795063,8947340667218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12259462941248,12271193490518), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13669857019453,13689934227848)⟩,⟨powerIntervalFromScaled (264466865145891077/1000000000000000000:ℚ) (1416393969191,1420532907356), powerIntervalFromScaled (102556904175329689/200000000000000000:ℚ) (3747607608909,3753102892514)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12960152688553,12975939266107), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14597355262653,14623300953706)⟩,⟨powerIntervalFromScaled (137322695422046979/500000000000000000:ℚ) (1497218342161,1501469060289), powerIntervalFromScaled (17384376674071217/31250000000000000:ℚ) (4224116720643,4229554869032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9116412954309,9120354681705), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10176634993497,10177471581335)⟩,⟨powerIntervalFromScaled (359614164040596979/500000000000000000:ℚ) (6161239510888,6165695948670), powerIntervalFromScaled (29396063343583717/31250000000000000:ℚ) (9140485658443,9141712144577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13669857019453,13689934227848), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15161977161674,15191632892782)⟩,⟨powerIntervalFromScaled (108906098468246979/500000000000000000:ℚ) (1064933926331,1068500698047), powerIntervalFromScaled (15166550640008717/31250000000000000:ℚ) (3456497391344,3461983718921)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14597355262653,14623300953706), powerIntervalFromScaled (674132563/535364000:ℚ) (16338221565988,16375921308446)⟩,⟨powerIntervalFromScaled (213220145162211079/1000000000000000000:ℚ) (1032105564498,1035610794682), powerIntervalFromScaled (103296769969210549/200000000000000000:ℚ) (3787403735419,3792897559231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10176634993497,10177471581335), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11294511306412,11300968085920)⟩,⟨powerIntervalFromScaled (720715467414811079/1000000000000000000:ℚ) (6179969105109,6184411065266), powerIntervalFromScaled (191711175352330549/200000000000000000:ℚ) (9396954445969,9397827087202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15161977161674,15191632892782), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16736341925955,16776856485784)⟩,⟨powerIntervalFromScaled (173126627428411079/1000000000000000000:ℚ) (759955601547,762885103528), powerIntervalFromScaled (92004331988790549/200000000000000000:ℚ) (3194907028638,3200354137243)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16338221565988,16375921308446), powerIntervalFromScaled (283545721/214145600:ℚ) (18183467178155,18234583014729)⟩,⟨powerIntervalFromScaled (151628777699576949/1000000000000000000:ℚ) (625420442674,628013982943), powerIntervalFromScaled (931095310543739/1953125000000000:ℚ) (3366777236395,3372253561025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11294511306412,11300968085920), powerIntervalFromScaled (950273073/856582400:ℚ) (12474376818275,12487331802846)⟩,⟨powerIntervalFromScaled (726353898887876949/1000000000000000000:ℚ) (6251146361419,6255532532700), powerIntervalFromScaled (3832389941234353/3906250000000000:ℚ) (9723384887673,9723792100443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16736341925955,16776856485784), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18393448863550,18446149296908)⟩,⟨powerIntervalFromScaled (130472149481676949/1000000000000000000:ℚ) (501496569137,503742259828), powerIntervalFromScaled (13653398843802949/31250000000000000:ℚ) (2961829975154,2967215249191)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18183467178155,18234583014729), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (89905362822964771/1000000000000000000:ℚ) (290138343779,291675776989), powerIntervalFromScaled (218516641092362769/500000000000000000:ℚ) (2963070482722,2968456156524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12474376818275,12487331802846), powerIntervalFromScaled (232871063/200761500:ℚ) (13716608706429,13736974771101)⟩,⟨powerIntervalFromScaled (736211364370164771/1000000000000000000:ℚ) (6376206654608,6380491883403), powerIntervalFromScaled (503971159086362769/500000000000000000:ℚ) (10116752769237,10116928351178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18393448863550,18446149296908), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (89905362822964771/1000000000000000000:ℚ) (290138343779,291675776989), powerIntervalFromScaled (208017556822612769/500000000000000000:ℚ) (2756244715891,2761552762402)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T21Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T21Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4478674100742,4495516583095), powerIntervalFromScaled (829583349/1070728000:ℚ) (5792246752658,5807045730036)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (290352286501912769/500000000000000000:ℚ) (4499208430639,4504576420991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2736523336393,2753144882947)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (165168416934303021/500000000000000000:ℚ) (1963881227690,1968659261330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3052899057456,3069872444449)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (165168416934303021/500000000000000000:ℚ) (1963881227690,1968659261330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5792246752658,5807045730036), powerIntervalFromScaled (461763727/535364000:ℚ) (7287007092331,7297792078451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (292615255669512221/1000000000000000000:ℚ) (1643357908756,1647794400806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2736523336393,2753144882947), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922)⟩,⟨powerIntervalFromScaled (27688106401270311/200000000000000000:ℚ) (547142525372,549521145760), powerIntervalFromScaled (598187597296012221/1000000000000000000:ℚ) (4699657757046,4704958719944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3052899057456,3069872444449), powerIntervalFromScaled (739617643/1070728000:ℚ) (4530666962138,4547459694172)⟩,⟨powerIntervalFromScaled (12380643116270311/200000000000000000:ℚ) (167665000799,168691505233), powerIntervalFromScaled (566550025189712221/1000000000000000000:ℚ) (4338980341942,4344392351065)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7287007092331,7297792078451), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8103200415911,8111168413586)⟩,⟨powerIntervalFromScaled (2357740464557313/40000000000000000:ℚ) (156018434049,156990506872), powerIntervalFromScaled (260754728317927763/1000000000000000000:ℚ) (1387275763729,1391372761800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4344872463583,4361829938932)⟩,⟨powerIntervalFromScaled (17355094363173313/40000000000000000:ℚ) (2931681238136,2937056557086), powerIntervalFromScaled (612969309061327763/1000000000000000000:ℚ) (4871298097420,4876531502351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4530666962138,4547459694172), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5386688153881,5402283105381)⟩,⟨powerIntervalFromScaled (13193281697377313/40000000000000000:ℚ) (1959472847205,1964246745510), powerIntervalFromScaled (536388741337227763/1000000000000000000:ℚ) (4003822317817,4009297440024)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8103200415911,8111168413586), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8528642959749,8534988191682)⟩,⟨powerIntervalFromScaled (67297051150578549/500000000000000000:ℚ) (524950148820,527264883903), powerIntervalFromScaled (223793032164939759/1000000000000000000:ℚ) (1108179734906,1111825273874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4344872463583,4361829938932), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4651524291310,4668190670220)⟩,⟨powerIntervalFromScaled (260636927223678549/500000000000000000:ℚ) (3839132062795,3844623057005), powerIntervalFromScaled (599625827397739759/1000000000000000000:ℚ) (4716271476632,4721566303908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5386688153881,5402283105381), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5844384818343,5859071657351)⟩,⟨powerIntervalFromScaled (201092877867128549/500000000000000000:ℚ) (2622475947882,2627721543391), powerIntervalFromScaled (495444258367939759/1000000000000000000:ℚ) (3562869128606,3568362817183)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8528642959749,8534988191682), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8965701462910,8970276760902)⟩,⟨powerIntervalFromScaled (135990602171810653/1000000000000000000:ℚ) (532973433801,535311424635), powerIntervalFromScaled (216778494383834721/1000000000000000000:ℚ) (1057515423128,1061068421857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4651524291310,4668190670220), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494)⟩,⟨powerIntervalFromScaled (534457731712610653/1000000000000000000:ℚ) (3982659333293,3988137070273), powerIntervalFromScaled (604490361227734721/1000000000000000000:ℚ) (4772602743370,4777876118606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5844384818343,5859071657351), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678)⟩,⟨powerIntervalFromScaled (399460695794210653/1000000000000000000:ℚ) (2596406400799,2601638654701), powerIntervalFromScaled (485204308524434721/1000000000000000000:ℚ) (3455186005917,3460672212550)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8965701462910,8970276760902), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9188598617294,9192232767790)⟩,⟨powerIntervalFromScaled (37402301182398941/250000000000000000:ℚ) (613217866774,615778918364), powerIntervalFromScaled (187500564805070989/1000000000000000000:ℚ) (854455083063,857598790516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5132450144233,5148472082288)⟩,⟨powerIntervalFromScaled (138496318319948941/250000000000000000:ℚ) (4198313340925,4203756724493), powerIntervalFromScaled (587136675616870989/1000000000000000000:ℚ) (4572630075005,4577975030417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6568337094262,6581250857977)⟩,⟨powerIntervalFromScaled (102676848927723941/250000000000000000:ℚ) (2704533675951,2709818756998), powerIntervalFromScaled (451869226681970989/1000000000000000000:ℚ) (3112052596111,3117480732421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9188598617294,9192232767790), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9414413968483,9417068995372)⟩,⟨powerIntervalFromScaled (141695811008231291/1000000000000000000:ℚ) (566152035262,568584304474), powerIntervalFromScaled (7098700397336621/40000000000000000:ℚ) (788120268976,791115359327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5132450144233,5148472082288), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5298369036922,5314118801569)⟩,⟨powerIntervalFromScaled (551990830388531291/1000000000000000000:ℚ) (4176121386491,4181569083237), powerIntervalFromScaled (23323294289580621/40000000000000000:ℚ) (4526306289734,4531665985202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6568337094262,6581250857977), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6819680956762,6831889936202)⟩,⟨powerIntervalFromScaled (400213716925231291/1000000000000000000:ℚ) (2603601927479,2608837902733), powerIntervalFromScaled (17579746489464621/40000000000000000:ℚ) (2987615728657,2993009153320)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9414413968483,9417068995372), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9643152155253,9644789694790)⟩,⟨powerIntervalFromScaled (32829745085113359/250000000000000000:ℚ) (506286971435,508546895491), powerIntervalFromScaled (33003577977263381/200000000000000000:ℚ) (708230629552,711035564113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5298369036922,5314118801569), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5467102886039,5482551001923)⟩,⟨powerIntervalFromScaled (136885712406788359/250000000000000000:ℚ) (4126764763918,4132221421017), powerIntervalFromScaled (115324476608483381/200000000000000000:ℚ) (4452808143803,4458189771216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6819680956762,6831889936202), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7076058783812,7087504396746)⟩,⟨powerIntervalFromScaled (96761877536213359/250000000000000000:ℚ) (2478713775396,2483880872045), powerIntervalFromScaled (84898238211683381/200000000000000000:ℚ) (2838959149959,2844300929251)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9643152155253,9644789694790), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9874817771589,9875399075659)⟩,⟨powerIntervalFromScaled (23704318648224323/200000000000000000:ℚ) (435472382559,437514615410), powerIntervalFromScaled (37551261452327397/250000000000000000:ℚ) (616810039460,619380692440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5467102886039,5482551001923), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5638657470941,5653773993316)⟩,⟨powerIntervalFromScaled (108136820295084323/200000000000000000:ℚ) (4051025787944,4056494477680), powerIntervalFromScaled (141952493182677397/250000000000000000:ℚ) (4353167427506,4358575890735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7076058783812,7087504396746), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7337482744144,7348105406691)⟩,⟨powerIntervalFromScaled (74250192027584323/200000000000000000:ℚ) (2331490166608,2336563951934), powerIntervalFromScaled (101728595738352397/250000000000000000:ℚ) (2667909756026,2673177680254)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9874817771589,9875399075659), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10345300517756,10346949450482)⟩,⟨powerIntervalFromScaled (39774296040818081/500000000000000000:ℚ) (242380412279,243730211610), powerIntervalFromScaled (137220275313883139/1000000000000000000:ℚ) (540070363184,542428773878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5638657470941,5653773993316), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5990251608231,6004613257017)⟩,⟨powerIntervalFromScaled (256891105714068081/500000000000000000:ℚ) (3758327195498,3763822147693), powerIntervalFromScaled (560836305378683139/1000000000000000000:ℚ) (4274829570750,4280256745904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7337482744144,7348105406691), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7875516856890,7884310923756)⟩,⟨powerIntervalFromScaled (162906222377118081/500000000000000000:ℚ) (1924482613778,1929223160636), powerIntervalFromScaled (390953778058383139/1000000000000000000:ℚ) (2515561843158,2520750219145)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10345300517756,10346949450482), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (8306712052939257/200000000000000000:ℚ) (93273928503,93927181731), powerIntervalFromScaled (46579974112312769/500000000000000000:ℚ) (305702720438,307298654247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5990251608231,6004613257017), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (97590054595219257/200000000000000000:ℚ) (3483958825925,3489447515928), powerIntervalFromScaled (264332419588562769/500000000000000000:ℚ) (3919387346049,3924871895772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7875516856890,7884310923756), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (56111757627159257/200000000000000000:ℚ) (1544828088181,1549141574033), powerIntervalFromScaled (170069157155612769/500000000000000000:ℚ) (2050102305179,2054958287078)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11824758765385,11834067371192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29227921421731919/500000000000000000:ℚ) (154125288220,155088392459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7113311299885,7124642354462)⟩,⟨powerIntervalFromScaled (2076128822769/5000000000000:ℚ) (2748369001380,2753673644418), powerIntervalFromScaled (252908417404831919/500000000000000000:ℚ) (3673017422431,3678513737360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9611939284376,9613717167602)⟩,⟨powerIntervalFromScaled (831591416199/5000000000000:ℚ) (716447088125,719272177517), powerIntervalFromScaled (148874371960681919/500000000000000000:ℚ) (1685897356269,1690384193782)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11824758765385,11834067371192), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36904054536777397/250000000000000000:ℚ) (601251503710,603780342544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7113311299885,7124642354462), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7919340865829,7927978287610)⟩,⟨powerIntervalFromScaled (87015477476097603/250000000000000000:ℚ) (2120663476154,2125579206050), powerIntervalFromScaled (118804097125726059/250000000000000000:ℚ) (3351175987974,3356650211494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9611939284376,9613717167602), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371)⟩,⟨powerIntervalFromScaled (13405660582072603/250000000000000000:ℚ) (135768204548,136642466332), powerIntervalFromScaled (56338397513451059/250000000000000000:ℚ) (1119553852294,1123219684567)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13409507440505,13427989960445)⟩,⟨powerIntervalFromScaled (64589076607610653/1000000000000000000:ℚ) (178463050902,179538934651), powerIntervalFromScaled (157061786403234721/1000000000000000000:ℚ) (658625980322,661306143684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7919340865829,7927978287610), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8339675288054,8346753796063)⟩,⟨powerIntervalFromScaled (351061830034965279/1000000000000000000:ℚ) (2147576725715,2152514313872), powerIntervalFromScaled (430427635155089347/1000000000000000000:ℚ) (2897492241242,2902855710480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11525997448938,11533685094213)⟩,⟨powerIntervalFromScaled (32368700219965279/1000000000000000000:ℚ) (64662657873,65151153779), powerIntervalFromScaled (135549477834689347/1000000000000000000:ℚ) (530434850566,532765502922)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13409507440505,13427989960445), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13683926387192,13704090444139)⟩,⟨powerIntervalFromScaled (24319946302942389/250000000000000000:ℚ) (325773567590,327443194764), powerIntervalFromScaled (149142118169939759/1000000000000000000:ℚ) (610406613240,612960128767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8339675288054,8346753796063), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8554189685813,8560434280324)⟩,⟨powerIntervalFromScaled (365223498211560241/1000000000000000000:ℚ) (2276078388814,2281113501881), powerIntervalFromScaled (102425857508332611/250000000000000000:ℚ) (2694824238166,2700104843312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11525997448938,11533685094213), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11862635532578,11872152206721)⟩,⟨powerIntervalFromScaled (34051705571860241/1000000000000000000:ℚ) (69663002483,70181468864), powerIntervalFromScaled (22767803486232611/250000000000000000:ℚ) (295683890206,297242307126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13683926387192,13704090444139), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13961296351372,13983186445084)⟩,⟨powerIntervalFromScaled (50552780094278549/500000000000000000:ℚ) (344773021111,346510697862), powerIntervalFromScaled (311759176773499/2000000000000000:ℚ) (651353974311,654015386040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8554189685813,8560434280324), powerIntervalFromScaled (355453673/377904000:ℚ) (8771608653891,8776982494690)⟩,⟨powerIntervalFromScaled (729481613305301/2000000000000000:ℚ) (2271659346578,2276691289433), powerIntervalFromScaled (205934054974671451/500000000000000000:ℚ) (2715772937893,2721063135065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11862635532578,11872152206721), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12204419416124,12215839213342)⟩,⟨powerIntervalFromScaled (41710269574901/2000000000000000:ℚ) (33893086780,34182082307), powerIntervalFromScaled (40511762636421451/500000000000000000:ℚ) (249012986304,250389629995)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13961296351372,13983186445084), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14241620949568,14265281916912)⟩,⟨powerIntervalFromScaled (51446641410412803/500000000000000000:ℚ) (353768336661,355537678906), powerIntervalFromScaled (160603629242227763/1000000000000000000:ℚ) (680566464702,683302480939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8771608653891,8776982494690), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8991936965585,8996402815031)⟩,⟨powerIntervalFromScaled (366284280945872237/1000000000000000000:ℚ) (2285799491480,2290841533369), powerIntervalFromScaled (208037743463637197/500000000000000000:ℚ) (2756637773737,2761945989226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12204419416124,12215839213342), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12551358028357,12564755868790)⟩,⟨powerIntervalFromScaled (9448975569972237/1000000000000000000:ℚ) (10589150561,10698005640), powerIntervalFromScaled (36397205351987197/500000000000000000:ℚ) (212751073336,213977517301)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14241620949568,14265281916912), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14524903768914,14550380781497)⟩,⟨powerIntervalFromScaled (51309443686590123/500000000000000000:ℚ) (352382852751,354147340334), powerIntervalFromScaled (163286248871635819/1000000000000000000:ℚ) (697336484379,700114475532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8991936965585,8996402815031), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9215179346559,9218699573051)⟩,⟨powerIntervalFromScaled (369881871972964181/1000000000000000000:ℚ) (2318866492129,2323931642067), powerIntervalFromScaled (211174755512559877/500000000000000000:ℚ) (2817936151150,2823269702169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12551358028357,12564755868790), powerIntervalFromScaled (567930197/503872000:ℚ) (12903460195735,12918911817267)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (33203702373959877/500000000000000000:ℚ) (185894487645,187003782165)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14524903768914,14550380781497), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14811148367672,14838486929505)⟩,⟨powerIntervalFromScaled (100259891447403277/1000000000000000000:ℚ) (340543721686,342266389396), powerIntervalFromScaled (163901422573389741/1000000000000000000:ℚ) (701200500479,703988077065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9215179346559,9218699573051), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9441340475868,9443877057234)⟩,⟨powerIntervalFromScaled (375559564653710259/1000000000000000000:ℚ) (2371360191799,2376460582776), powerIntervalFromScaled (430712550788096723/1000000000000000000:ℚ) (2900311082486,2905675551411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12903460195735,12918911817267), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13260734644885,13278316595140)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61884465870496723/1000000000000000000:ℚ) (167590380388,168616540030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14811148367672,14838486929505), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (3831807589589313/40000000000000000:ℚ) (318494039080,320137158634), powerIntervalFromScaled (81212409376712207/500000000000000000:ℚ) (691937166525,694701709919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9441340475868,9443877057234), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755)⟩,⟨powerIntervalFromScaled (191670825981787793/500000000000000000:ℚ) (2443917179496,2449063430477), powerIntervalFromScaled (17647423977626687/40000000000000000:ℚ) (3004532330239,3009930921349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13260734644885,13278316595140), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2369847301558687/40000000000000000:ℚ) (157197119842,158174759136)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (616963241/503872000:ℚ) (15392536995040,15423736485586)⟩,⟨powerIntervalFromScaled (89204886336077249/1000000000000000000:ℚ) (286822594362,288347405466), powerIntervalFromScaled (158833579493912221/1000000000000000000:ℚ) (669572909690,672281074655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902437468503,9902891147374)⟩,⟨powerIntervalFromScaled (393250954327287779/1000000000000000000:ℚ) (2537312212181,2542512769568), powerIntervalFromScaled (453788442542522751/1000000000000000000:ℚ) (3131495233580,3136928114531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13990834810116,14012910260717)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (58511940736622751/1000000000000000000:ℚ) (154342685981,155306821884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15392536995040,15423736485586), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15687688000180,15720887523664)⟩,⟨powerIntervalFromScaled (5029384776403707/62500000000000000:ℚ) (246517859451,247884435944), powerIntervalFromScaled (76553070997898657/500000000000000000:ℚ) (634395417455,637012625235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902437468503,9902891147374), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136736122289,10137382465567)⟩,⟨powerIntervalFromScaled (202622181906951343/500000000000000000:ℚ) (2651835333886,2657095491378), powerIntervalFromScaled (29283737264452543/62500000000000000:ℚ) (3282217592939,3287681223408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13990834810116,14012910260717), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14363677501411,14388117704680)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3731253879371293/62500000000000000:ℚ) (158969956799,159955943573)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15687688000180,15720887523664), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16286920631716,16324260975447)⟩,⟨powerIntervalFromScaled (6671031219276073/250000000000000000:ℚ) (48686055618,49074643503), powerIntervalFromScaled (87771039083557383/500000000000000000:ℚ) (775587215662,778553308967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136736122289,10137382465567), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10613122554990,10616087972662)⟩,⟨powerIntervalFromScaled (197637611055692617/500000000000000000:ℚ) (2556528115446,2561739202993), powerIntervalFromScaled (132102765727998927/250000000000000000:ℚ) (3916622922716,3922107735508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14363677501411,14388117704680), powerIntervalFromScaled (1040238779/856582400:ℚ) (15124989855422,15154399466452)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26429231249948927/250000000000000000:ℚ) (368125931156,369945108785)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16286920631716,16324260975447), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16898083435252,16939754402999)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9614616579651649/62500000000000000:ℚ) (638831323207,641460158367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10613122554990,10616087972662), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11101131345241,11106577026231)⟩,⟨powerIntervalFromScaled (26842742025148351/62500000000000000:ℚ) (2888161287706,2893521418532), powerIntervalFromScaled (574046675394194409/1000000000000000000:ℚ) (4423610500235,4429000339395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15124989855422,15154399466452), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15907192817936,15941896820252)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (122859945350994409/1000000000000000000:ℚ) (459095911080,461212554462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16898083435252,16939754402999), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17521203264960,17567397188829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (123279430952208923/1000000000000000000:ℚ) (461401185505,463524991109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11101131345241,11106577026231), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11600794428113,11608884498515)⟩,⟨powerIntervalFromScaled (472571838079191077/1000000000000000000:ℚ) (3323807289055,3329277564371), powerIntervalFromScaled (125723536095469689/200000000000000000:ℚ) (5055130942464,5060281987019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15907192817936,15941896820252), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16710350783303,16750680200921)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29602306641569689/200000000000000000:ℚ) (603619074613,606154314879)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17521203264960,17567397188829), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18156306577336,18207218285290)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1565546811399671/15625000000000000:ℚ) (340219860364,341941375515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11600794428113,11608884498515), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12112143163525,12123044640865)⟩,⟨powerIntervalFromScaled (262335511064096979/500000000000000000:ℚ) (3875954450873,3881442796066), powerIntervalFromScaled (21632371237946217/31250000000000000:ℚ) (5824464910669,5829166917886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16710350783303,16750680200921), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17534526848085,17580818639928)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5665007627977467/31250000000000000:ℚ) (813126683595,816178743364)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18156306577336,18207218285290), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18803419443645,18859246227975)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32117743675550549/200000000000000000:ℚ) (680473616547,683209398680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12112143163525,12123044640865), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12635208358060,12649091107159)⟩,⟨powerIntervalFromScaled (585903165290911079/1000000000000000000:ℚ) (4558520300595,4563869820190), powerIntervalFromScaled (153001011951770549/200000000000000000:ℚ) (6746004268190,6749969873802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17534526848085,17580818639928), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18379782866008,18432379824484)⟩,⟨powerIntervalFromScaled (7574293558411079/1000000000000000000:ℚ) (7651174571,7733578767), powerIntervalFromScaled (44553338260570549/200000000000000000:ℚ) (1100719511651,1104351645644)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18803419443645,18859246227975), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19462567561782,19523509148480)⟩,⟨powerIntervalFromScaled (22736164324476949/1000000000000000000:ℚ) (38478924678,38799670757), powerIntervalFromScaled (7193781601021699/31250000000000000:ℚ) (1155119863307,1158848044008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12635208358060,12649091107159), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13170020285537,13187056975906)⟩,⟨powerIntervalFromScaled (656381381581876949/1000000000000000000:ℚ) (5386592465285,5391570032389), powerIntervalFromScaled (3308680155434353/3906250000000000:ℚ) (7835063540866,7837917914405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18379782866008,18432379824484), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19246179499427,19305430152909)⟩,⟨powerIntervalFromScaled (44544063881576949/1000000000000000000:ℚ) (103375796223,104083818794), powerIntervalFromScaled (2129411476534331/7812500000000000:ℚ) (1480579714466,1484807966492)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19462567561782,19523509148480), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (89905362822964771/1000000000000000000:ℚ) (290138343779,291675776989), powerIntervalFromScaled (154561621911012769/500000000000000000:ℚ) (1781381162738,1785975222268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13170020285537,13187056975906), powerIntervalFromScaled (232871063/200761500:ℚ) (13716608706429,13736974771101)⟩,⟨powerIntervalFromScaled (736211364370164771/1000000000000000000:ℚ) (6376206654608,6380491883403), powerIntervalFromScaled (469188985723262769/500000000000000000:ℚ) (9107719296375,9108990222920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19246179499427,19305430152909), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (89905362822964771/1000000000000000000:ℚ) (290138343779,291675776989), powerIntervalFromScaled (165381025028762769/500000000000000000:ℚ) (1967597126854,1972378634752)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T21Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T21Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T21Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T21Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T21Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T21Pack4Fast.wy smallRowParametersB3T21Pack4Fast.wz smallRowParametersB3T21Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T22Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(12240313/100380750:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)]⟩,(9538589273129/8000000000000:ℚ),(4588037273129/8000000000000:ℚ),(-173143/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8289309545256,8296580148380), powerIntervalFromScaled (1262888051/1606092000:ℚ) (5978222729848,5992611827485)⟩,⟨powerIntervalFromScaled (298911136492287231/500000000000000000:ℚ) (4695440696226,4700743202593), powerIntervalFromScaled (1109950935665523051/1000000000000000000:ℚ) (11653966706590,11656634058006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (134876767/377904000:ℚ) (1102729795500,1114149712850)⟩,⟨powerIntervalFromScaled (55136489774887231/500000000000000000:ℚ) (391673410956,393572520248), powerIntervalFromScaled (469834817551123051/1000000000000000000:ℚ) (3295557232188,3301023079195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4478674100742,4495516583095), powerIntervalFromScaled (298356143/535364000:ℚ) (2861697043678,2878477218766)⟩,⟨powerIntervalFromScaled (143084852183787231/500000000000000000:ℚ) (1590440365146,1594811926812), powerIntervalFromScaled (729844579137023051/1000000000000000000:ℚ) (6295341595618,6299692517305)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (1262888051/1606092000:ℚ) (5978222729848,5992611827485), powerIntervalFromScaled (527248807/803046000:ℚ) (4064142158668,4081277630229)⟩,⟨powerIntervalFromScaled (137114967951089451/200000000000000000:ℚ) (5742292709703,5747050288663), powerIntervalFromScaled (558832848266903021/500000000000000000:ℚ) (11773011984301,11775885524038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134876767/377904000:ℚ) (1102729795500,1114149712850), powerIntervalFromScaled (273875517/1070728000:ℚ) (540568168098,547988857338)⟩,⟨powerIntervalFromScaled (66643488139689451/200000000000000000:ℚ) (1989098241989,1993899647534), powerIntervalFromScaled (314909742535153021/500000000000000000:ℚ) (5069339147192,5074483406175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298356143/535364000:ℚ) (2861697043678,2878477218766), powerIntervalFromScaled (28611583/66920500:ℚ) (1622941996759,1636790785679)⟩,⟨powerIntervalFromScaled (88290964712909451/200000000000000000:ℚ) (3007226943604,3012626344514), powerIntervalFromScaled (403126117830953021/500000000000000000:ℚ) (7287198023837,7290641777586)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (527248807/803046000:ℚ) (4064142158668,4081277630229), powerIntervalFromScaled (846107177/1606092000:ℚ) (2537123538193,2553436516493)⟩,⟨powerIntervalFromScaled (154072307763570311/200000000000000000:ℚ) (6815528917243,6819431002996), powerIntervalFromScaled (70210386749839149/62500000000000000:ℚ) (11861222548490,11864250034297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (540568168098,547988857338), powerIntervalFromScaled (198720233/1284873600:ℚ) (184194559809,187664870017)⟩,⟨powerIntervalFromScaled (107013728195890311/200000000000000000:ℚ) (3989350744716,3994827673050), powerIntervalFromScaled (48127331919270399/62500000000000000:ℚ) (6811314112516,6815220079275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1622941996759,1636790785679), powerIntervalFromScaled (31885837/107072800:ℚ) (748489886094,757611833909)⟩,⟨powerIntervalFromScaled (118299634721590311/200000000000000000:ℚ) (4622631562648,4627959821961), powerIntervalFromScaled (54932343971401649/62500000000000000:ℚ) (8272421864399,8274764510613)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (846107177/1606092000:ℚ) (2537123538193,2553436516493), powerIntervalFromScaled (31885837/80304600:ℚ) (1385335083056,1398190215785)⟩,⟨powerIntervalFromScaled (212957208291176073/250000000000000000:ℚ) (7900487722698,7903267814702), powerIntervalFromScaled (1127183582584612221/1000000000000000000:ℚ) (11920410799273,11923542132367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198720233/1284873600:ℚ) (184194559809,187664870017), powerIntervalFromScaled (85987307/1606092000:ℚ) (19025707148,19590890102)⟩,⟨powerIntervalFromScaled (178799473893476073/250000000000000000:ℚ) (6110570146515,6115065324322), powerIntervalFromScaled (890606417937012221/1000000000000000000:ℚ) (8434593170298,8436737206132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/107072800:ℚ) (748489886094,757611833909), powerIntervalFromScaled (44982853/267682000:ℚ) (219996389025,223955263652)⟩,⟨powerIntervalFromScaled (183823740940401073/250000000000000000:ℚ) (6364547071432,6368841867049), powerIntervalFromScaled (947601114326212221/1000000000000000000:ℚ) (9239567627482,9240658667714)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB3T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/80304600:ℚ) (1385335083056,1398190215785), powerIntervalFromScaled (429326303/1606092000:ℚ) (594041172349,601930536054)⟩,⟨powerIntervalFromScaled (37178578808297313/40000000000000000:ℚ) (8980874165755,8982315467137), powerIntervalFromScaled (1129274459129527763/1000000000000000000:ℚ) (11952869337251,11956057806701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (19025707148,19590890102), powerIntervalFromScaled (101900903/2141456000:ℚ) (14783708711,15240833135)⟩,⟨powerIntervalFromScaled (34741450786361313/40000000000000000:ℚ) (8129239368715,8131753432145), powerIntervalFromScaled (991414526561227763/1000000000000000000:ℚ) (9874092529155,9874279314670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (219996389025,223955263652), powerIntervalFromScaled (20502227/535364000:ℚ) (9288487679,9596513769)⟩,⟨powerIntervalFromScaled (34839568069617313/40000000000000000:ℚ) (8162999170758,8165473153527), powerIntervalFromScaled (1011850963916227763/1000000000000000000:ℚ) (10174368447910,10174631421776)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (429326303/1606092000:ℚ) (594041172349,601930536054), powerIntervalFromScaled (650262169/3212184000:ℚ) (327684936772,332961176315)⟩,⟨powerIntervalFromScaled (510430707573278549/500000000000000000:ℚ) (10307583885179,10308050787462), powerIntervalFromScaled (1094306127361439759/1000000000000000000:ℚ) (11413740763373,11415997605083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101900903/2141456000:ℚ) (14783708711,15240833135), powerIntervalFromScaled (252211471/2569747200:ℚ) (69600328260,71234854829)⟩,⟨powerIntervalFromScaled (490484717993228549/500000000000000000:ℚ) (9721602500228,9722012299215), powerIntervalFromScaled (1032634702884939759/1000000000000000000:ℚ) (10482475907211,10483214446221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (9288487679,9596513769), powerIntervalFromScaled (1138361/42829120:ℚ) (4251257730,4408308975)⟩,⟨powerIntervalFromScaled (493826045285928549/500000000000000000:ℚ) (9819076600892,9819344253724), powerIntervalFromScaled (1035072725132939759/1000000000000000000:ℚ) (10518809646805,10519605168851)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (650262169/3212184000:ℚ) (327684936772,332961176315), powerIntervalFromScaled (110467933/803046000:ℚ) (143344495992,146216392261)⟩,⟨powerIntervalFromScaled (1047352727861210653/1000000000000000000:ℚ) (10702425309495,10703511661714), powerIntervalFromScaled (1102938907990234721/1000000000000000000:ℚ) (11546100039683,11548582136656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252211471/2569747200:ℚ) (69600328260,71234854829), powerIntervalFromScaled (477677323/3212184000:ℚ) (169353902566,172612350637)⟩,⟨powerIntervalFromScaled (1015757043198310653/1000000000000000000:ℚ) (10232050287932,10232401243488), powerIntervalFromScaled (1062682757532734721/1000000000000000000:ℚ) (10933061240495,10934519573690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1138361/42829120:ℚ) (4251257730,4408308975), powerIntervalFromScaled (12240313/133841000:ℚ) (59837738326,61286262462)⟩,⟨powerIntervalFromScaled (1026889652015810653/1000000000000000000:ℚ) (10397016189795,10397621445008), powerIntervalFromScaled (1069217664585734721/1000000000000000000:ℚ) (11031851993989,11033471899795)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (110467933/803046000:ℚ) (143344495992,146216392261), powerIntervalFromScaled (46696259/642436800:ℚ) (36602149696,37574401882)⟩,⟨powerIntervalFromScaled (268123174119548941/250000000000000000:ℚ) (11081468278156,11083169832118), powerIntervalFromScaled (44437960435556621/40000000000000000:ℚ) (11669346140839,11672040027622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (169353902566,172612350637), powerIntervalFromScaled (853453743/4282912000:ℚ) (316813288637,321965235811)⟩,⟨powerIntervalFromScaled (259158989481873941/250000000000000000:ℚ) (10542127493503,10542959684513), powerIntervalFromScaled (43175679256248621/40000000000000000:ℚ) (11186223201206,11188098229972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (59837738326,61286262462), powerIntervalFromScaled (167385983/1070728000:ℚ) (188471394714,192001687240)⟩,⟨powerIntervalFromScaled (262408078196148941/250000000000000000:ℚ) (10736621804880,10737762844735), powerIntervalFromScaled (43613743913208621/40000000000000000:ℚ) (11353149537666,11355304027825)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (46696259/642436800:ℚ) (36602149696,37574401882), powerIntervalFromScaled (12545429/1606092000:ℚ) (309321643,324700652)⟩,⟨powerIntervalFromScaled (273957220495938359/250000000000000000:ℚ) (11437052579867,11439348928693), powerIntervalFromScaled (279569425380702397/250000000000000000:ℚ) (11782472222146,11785362224737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (316813288637,321965235811), powerIntervalFromScaled (1605006583/6424368000:ℚ) (514000229308,521178928495)⟩,⟨powerIntervalFromScaled (260920014242488359/250000000000000000:ℚ) (10647403998032,10648402702870), powerIntervalFromScaled (270709733117727397/250000000000000000:ℚ) (11238677250496,11240639696379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (188471394714,192001687240), powerIntervalFromScaled (118424731/535364000:ℚ) (396148065514,402169940684)⟩,⟨powerIntervalFromScaled (263895238937763359/250000000000000000:ℚ) (10826021977115,10827306756592), powerIntervalFromScaled (273918280465802397/250000000000000000:ℚ) (11434667356249,11436959659507)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235)⟩ ![
    ⟨⟨powerIntervalFromScaled (12545429/1606092000:ℚ) (309321643,324700652), powerIntervalFromScaled (183299579/3212184000:ℚ) (21807840056,22441353290)⟩,⟨powerIntervalFromScaled (555999700900418081/500000000000000000:ℚ) (11685538686809,11688260544693), powerIntervalFromScaled (1124734522537983139/1000000000000000000:ℚ) (11882427624077,11885492263987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (514000229308,521178928495), powerIntervalFromScaled (3859665103/12848736000:ℚ) (762526471867,771752478805)⟩,⟨powerIntervalFromScaled (518534144624668081/500000000000000000:ℚ) (10548579233895,10549421584374), powerIntervalFromScaled (1073302029541983139/1000000000000000000:ℚ) (11093740485311,11095462285699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (396148065514,402169940684), powerIntervalFromScaled (306312941/1070728000:ℚ) (686879312648,695529531908)⟩,⟨powerIntervalFromScaled (522345291969518081/500000000000000000:ℚ) (10662533977920,10663556742033), powerIntervalFromScaled (1085087245921383139/1000000000000000000:ℚ) (11272933090936,11274952823794)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (183299579/3212184000:ℚ) (21807840056,22441353290), powerIntervalFromScaled (12240313/100380750:ℚ) (110750084583,113105219191)⟩,⟨powerIntervalFromScaled (222661505582899257/200000000000000000:ℚ) (11705714404859,11708471161417), powerIntervalFromScaled (562754607997312769/500000000000000000:ℚ) (11894438392439,11897524101959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (762526471867,771752478805), powerIntervalFromScaled (18788821/53536400:ℚ) (1063740710949,1074937656364)⟩,⟨powerIntervalFromScaled (203424856839439257/200000000000000000:ℚ) (10252265127539,10252647032010), powerIntervalFromScaled (525718676406762769/500000000000000000:ℚ) (10763724194554,10764908692916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (686879312648,695529531908), powerIntervalFromScaled (18788821/53536400:ℚ) (1063740710949,1074937656364)⟩,⟨powerIntervalFromScaled (203424856839439257/200000000000000000:ℚ) (10252265127539,10252647032010), powerIntervalFromScaled (529501034367712769/500000000000000000:ℚ) (10877543560418,10878911680232)⟩⟩]))

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T22Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/100380750:ℚ) (110750084583,113105219191), powerIntervalFromScaled (600080453/3212184000:ℚ) (275940470680,280608815214)⟩,⟨powerIntervalFromScaled (5498145592393/5000000000000:ℚ) (11495296340262,11497691706944), powerIntervalFromScaled (223937388341620743/200000000000000000:ℚ) (11804265144810,11807193115063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1063740710949,1074937656364), powerIntervalFromScaled (5158968977/12848736000:ℚ) (1418807162779,1431813151605)⟩,⟨powerIntervalFromScaled (1969017369679/2000000000000:ℚ) (9773187762540,9773522515488), powerIntervalFromScaled (204877575814300743/200000000000000000:ℚ) (10359871107723,10360418758575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1063740710949,1074937656364), powerIntervalFromScaled (445239899/1070728000:ℚ) (1529247994781,1542725899380)⟩,⟨powerIntervalFromScaled (486708705031/500000000000:ℚ) (9611822314040,9612390459834), powerIntervalFromScaled (204877575814300743/200000000000000000:ℚ) (10359871107723,10360418758575)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (600080453/3212184000:ℚ) (275940470680,280608815214), powerIntervalFromScaled (80847089/321218400:ℚ) (522214470056,529468663790)⟩,⟨powerIntervalFromScaled (1077731081148216861/1000000000000000000:ℚ) (11160976332994,11162809417892), powerIntervalFromScaled (556771207901081919/500000000000000000:ℚ) (11709338342222,11712101372757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5158968977/12848736000:ℚ) (1418807162779,1431813151605), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1828752886528,1843329181275)⟩,⟨powerIntervalFromScaled (946345029399716861/1000000000000000000:ℚ) (9221575826601,9222691579988), powerIntervalFromScaled (499627873296131919/500000000000000000:ℚ) (9989065229437,9989081545464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (445239899/1070728000:ℚ) (1529247994781,1542725899380), powerIntervalFromScaled (257351689/535364000:ℚ) (2085540450319,2100873190806)⟩,⟨powerIntervalFromScaled (920590628446616861/1000000000000000000:ℚ) (8855159434361,8856766956774), powerIntervalFromScaled (494105831696031919/500000000000000000:ℚ) (9827252692651,9827508356544)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/321218400:ℚ) (522214470056,529468663790), powerIntervalFromScaled (1016861327/3212184000:ℚ) (853075003396,862943979972)⟩,⟨powerIntervalFromScaled (263641335167047603/250000000000000000:ℚ) (10810741929125,10812002062407), powerIntervalFromScaled (276840150793736641/250000000000000000:ℚ) (11614082182855,11616680860053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1828752886528,1843329181275), powerIntervalFromScaled (126632801/251936000:ℚ) (2294498639369,2310336528022)⟩,⟨powerIntervalFromScaled (227456521465797603/250000000000000000:ℚ) (8703421575231,8705226178756), powerIntervalFromScaled (244176690381936641/250000000000000000:ℚ) (9659589075089,9660088550634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2085540450319,2100873190806), powerIntervalFromScaled (584166857/1070728000:ℚ) (2734485297975,2751104043393)⟩,⟨powerIntervalFromScaled (216437333581522603/250000000000000000:ℚ) (8090936954889,8093496238906), powerIntervalFromScaled (237757001287161641/250000000000000000:ℚ) (9288710368527,9289733641459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (1016861327/3212184000:ℚ) (853075003396,862943979972), powerIntervalFromScaled (306312941/803046000:ℚ) (1271303764172,1283615887156)⟩,⟨powerIntervalFromScaled (41227641584863379/40000000000000000:ℚ) (10453538277158,10454231567506), powerIntervalFromScaled (275310004537951059/250000000000000000:ℚ) (11520013974039,11522451495884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126632801/251936000:ℚ) (2294498639369,2310336528022), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2816880180874,2833606564783)⟩,⟨powerIntervalFromScaled (35027678874355379/40000000000000000:ℚ) (8227848433132,8230244841555), powerIntervalFromScaled (239274413638626059/250000000000000000:ℚ) (9375955235285,9376857244876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (584166857/1070728000:ℚ) (2734485297975,2751104043393), powerIntervalFromScaled (10212974/16730125:ℚ) (3477743171749,3494950074274)⟩,⟨powerIntervalFromScaled (32382304836391379/40000000000000000:ℚ) (7331141449133,7334540136446), powerIntervalFromScaled (228274747173476059/250000000000000000:ℚ) (8749467990592,8751213201559)⟩⟩]))

private theorem firstRLLChecked : firstRLL.check smallRowParametersB3T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/803046000:ℚ) (1271303764172,1283615887156), powerIntervalFromScaled (1433642201/3212184000:ℚ) (1779222961223,1793634591377)⟩,⟨powerIntervalFromScaled (1006373750503565279/1000000000000000000:ℚ) (10093660500141,10093801193316), powerIntervalFromScaled (1095231345320789347/1000000000000000000:ℚ) (11427903098689,11430183933169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2816880180874,2833606564783), powerIntervalFromScaled (310303069/513949440:ℚ) (3396663636011,3413845677991)⟩,⟨powerIntervalFromScaled (844352641842165279/1000000000000000000:ℚ) (7798804421865,7801699612972), powerIntervalFromScaled (940673703650589347/1000000000000000000:ℚ) (9140481041444,9141707533852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3477743171749,3494950074274), powerIntervalFromScaled (144618763/214145600:ℚ) (4316812068578,4333791238933)⟩,⟨powerIntervalFromScaled (752358085747965279/1000000000000000000:ℚ) (6582759214636,6586869745298), powerIntervalFromScaled (874587404563089347/1000000000000000000:ℚ) (8212602177791,8215016892927)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/3212184000:ℚ) (1779222961223,1793634591377), powerIntervalFromScaled (821016319/1606092000:ℚ) (2378833978224,2394850014400)⟩,⟨powerIntervalFromScaled (981781924803960241/1000000000000000000:ℚ) (9733436973330,9733829591562), powerIntervalFromScaled (544682391204171451/500000000000000000:ℚ) (11338198251885,11340327560520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3396663636011,3413845677991), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4034556958555,4051706018587)⟩,⟨powerIntervalFromScaled (816096324385260241/1000000000000000000:ℚ) (7418318400095,7421626522153), powerIntervalFromScaled (463810357464771451/500000000000000000:ℚ) (8954707313575,8956183430431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/214145600:ℚ) (4316812068578,4333791238933), powerIntervalFromScaled (396278647/535364000:ℚ) (5253058360857,5268884891543)⟩,⟨powerIntervalFromScaled (694378437089660241/1000000000000000000:ℚ) (5850975195549,5855658904094), powerIntervalFromScaled (417802935836421451/500000000000000000:ℚ) (7680375631209,7683402382107)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/1606092000:ℚ) (2378833978224,2394850014400), powerIntervalFromScaled (74016923/128487360:ℚ) (3071900388571,3088889857502)⟩,⟨powerIntervalFromScaled (957035576698772237/1000000000000000000:ℚ) (9375061612770,9375964870579), powerIntervalFromScaled (541829904880609877/500000000000000000:ℚ) (11251180484485,11253163821770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4034556958555,4051706018587), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4731218724105,4747793740863)⟩,⟨powerIntervalFromScaled (791145188362672237/1000000000000000000:ℚ) (7087435909686,7091079512752), powerIntervalFromScaled (459043755864059877/500000000000000000:ℚ) (8819800574651,8821454370976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5253058360857,5268884891543), powerIntervalFromScaled (862020773/1070728000:ℚ) (6287739542718,6301387075990)⟩,⟨powerIntervalFromScaled (635785854849972237/1000000000000000000:ℚ) (5140064192358,5145173793548), powerIntervalFromScaled (398118685748959877/500000000000000000:ℚ) (7154572092084,7158149454936)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/128487360:ℚ) (3071900388571,3088889857502), powerIntervalFromScaled (257351689/401523000:ℚ) (3860001860592,3877210213092)⟩,⟨powerIntervalFromScaled (932226249067910259/1000000000000000000:ℚ) (9020115350516,9021504227838), powerIntervalFromScaled (43125184326814687/40000000000000000:ℚ) (11167032571167,11168875709802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4731218724105,4747793740863), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5487265030163,5502675462158)⟩,⟨powerIntervalFromScaled (769679724161310259/1000000000000000000:ℚ) (6806666630717,6810576872382), powerIntervalFromScaled (36487910984678687/40000000000000000:ℚ) (8736781081253,8738542692459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/1070728000:ℚ) (6287739542718,6301387075990), powerIntervalFromScaled (232871063/267682000:ℚ) (7422021435438,7432368614630)⟩,⟨powerIntervalFromScaled (576710408914110259/1000000000000000000:ℚ) (4453807069344,4459188410746), powerIntervalFromScaled (30261827710226687/40000000000000000:ℚ) (6636670605556,6640733935541)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB3T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB3T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/401523000:ℚ) (3860001860592,3877210213092), powerIntervalFromScaled (2267203949/3212184000:ℚ) (4744571263439,4761130357046)⟩,⟨powerIntervalFromScaled (907427033360087779/1000000000000000000:ℚ) (8669718688780,8671566533552), powerIntervalFromScaled (67048959813896293/62500000000000000:ℚ) (11085875170273,11087583992291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5487265030163,5502675462158), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6303275015461,6316883425844)⟩,⟨powerIntervalFromScaled (751851726480287779/1000000000000000000:ℚ) (6576249855292,6580366040595), powerIntervalFromScaled (56878565004077543/62500000000000000:ℚ) (8706668319743,8708468747364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7422021435438,7432368614630), powerIntervalFromScaled (1000947731/1070728000:ℚ) (8656991533398,8662827576887)⟩,⟨powerIntervalFromScaled (517257311375987779/1000000000000000000:ℚ) (3795741332677,3801234771338), powerIntervalFromScaled (44786337471108793/62500000000000000:ℚ) (6127948064601,6132430026218)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/3212184000:ℚ) (4744571263439,4761130357046), powerIntervalFromScaled (1237797193/1606092000:ℚ) (5726921361508,5741857749452)⟩,⟨powerIntervalFromScaled (441349122216192617/500000000000000000:ℚ) (8324765536782,8327044591645), powerIntervalFromScaled (266906887199248927/250000000000000000:ℚ) (11007787543164,11009367968964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6303275015461,6316883425844), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7179795347414,7190919696017)⟩,⟨powerIntervalFromScaled (368896024887942617/500000000000000000:ℚ) (6396334106277,6400602745460), powerIntervalFromScaled (227939293398698927/250000000000000000:ℚ) (8730580628090,8732350244569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/1070728000:ℚ) (8656991533398,8662827576887), powerIntervalFromScaled (107041121/107072800:ℚ) (9993669575524,9993699147629)⟩,⟨powerIntervalFromScaled (228757052307342617/500000000000000000:ℚ) (3169348338023,3174789940261), powerIntervalFromScaled (169096380450273927/250000000000000000:ℚ) (5629545301134,5634376269180)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/1606092000:ℚ) (5726921361508,5741857749452), powerIntervalFromScaled (2683984823/3212184000:ℚ) (6808264695419,6820506634794)⟩,⟨powerIntervalFromScaled (53630681971629601/62500000000000000:ℚ) (7985981130946,7988662938476), powerIntervalFromScaled (1062666794742394409/1000000000000000000:ℚ) (10932820271422,10934278212140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7179795347414,7190919696017), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8117343922355,8125259613979)⟩,⟨powerIntervalFromScaled (45475975851723351/62500000000000000:ℚ) (6267109353677,6271482846667), powerIntervalFromScaled (917379396151794409/1000000000000000000:ℚ) (8809805986147,8811472824048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993669575524,9993699147629), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11425863577811,11433016068845)⟩,⟨powerIntervalFromScaled (24802498008810851/62500000000000000:ℚ) (2571413589672,2576632685957), powerIntervalFromScaled (635991973340794409/1000000000000000000:ℚ) (5142513100059,5147621475070)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (2683984823/3212184000:ℚ) (6808264695419,6820506634794), powerIntervalFromScaled (144618763/160609200:ℚ) (7989728808177,7998112273762)⟩,⟨powerIntervalFromScaled (833649060554491077/1000000000000000000:ℚ) (7653960320928,7657016045996), powerIntervalFromScaled (211580869091909689/200000000000000000:ℚ) (10861003482260,10862344807244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8117343922355,8125259613979), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9116412954309,9120354681705)⟩,⟨powerIntervalFromScaled (721424819760191077/1000000000000000000:ℚ) (6188909352058,6193344371699), powerIntervalFromScaled (185399284553189689/200000000000000000:ℚ) (8945852795063,8947340667218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11425863577811,11433016068845), powerIntervalFromScaled (151167271/133841000:ℚ) (12960152688553,12975939266107)⟩,⟨powerIntervalFromScaled (335866361319991077/1000000000000000000:ℚ) (2012377585527,2017200142869), powerIntervalFromScaled (119228891444069689/200000000000000000:ℚ) (4676088648906,4681398165676)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/160609200:ℚ) (7989728808177,7998112273762), powerIntervalFromScaled (3100765697/3212184000:ℚ) (9272368178142,9275642087366)⟩,⟨powerIntervalFromScaled (404705638739046979/500000000000000000:ℚ) (7329194102013,7332594794775), powerIntervalFromScaled (32916951300246217/31250000000000000:ℚ) (10792352392572,10793582907051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9116412954309,9120354681705), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10176634993497,10177471581335)⟩,⟨powerIntervalFromScaled (359614164040596979/500000000000000000:ℚ) (6161239510888,6165695948670), powerIntervalFromScaled (29396063343583717/31250000000000000:ℚ) (9140485658443,9141712144577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12960152688553,12975939266107), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14597355262653,14623300953706)⟩,⟨powerIntervalFromScaled (137322695422046979/500000000000000000:ℚ) (1497218342161,1501469060289), powerIntervalFromScaled (17384376674071217/31250000000000000:ℚ) (4224116720643,4229554869032)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (3100765697/3212184000:ℚ) (9272368178142,9275642087366), powerIntervalFromScaled (1654578067/1606092000:ℚ) (10654004554260,10657173753721)⟩,⟨powerIntervalFromScaled (785094900634711079/1000000000000000000:ℚ) (7007931298985,7011652118176), powerIntervalFromScaled (209796511659430549/200000000000000000:ℚ) (10726871172095,10727996601921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10176634993497,10177471581335), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11294511306412,11300968085920)⟩,⟨powerIntervalFromScaled (720715467414811079/1000000000000000000:ℚ) (6179969105109,6184411065266), powerIntervalFromScaled (191711175352330549/200000000000000000:ℚ) (9396954445969,9397827087202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14597355262653,14623300953706), powerIntervalFromScaled (674132563/535364000:ℚ) (16338221565988,16375921308446)⟩,⟨powerIntervalFromScaled (213220145162211079/1000000000000000000:ℚ) (1032105564498,1035610794682), powerIntervalFromScaled (103296769969210549/200000000000000000:ℚ) (3787403735419,3792897559231)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654578067/1606092000:ℚ) (10654004554260,10657173753721), powerIntervalFromScaled (3517546571/3212184000:ℚ) (12134056432660,12145080698257)⟩,⟨powerIntervalFromScaled (760579009346776949/1000000000000000000:ℚ) (6688728284345,6692745416626), powerIntervalFromScaled (127580871602929/122070312500000:ℚ) (10669302447048,10670335984604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11294511306412,11300968085920), powerIntervalFromScaled (950273073/856582400:ℚ) (12474376818275,12487331802846)⟩,⟨powerIntervalFromScaled (726353898887876949/1000000000000000000:ℚ) (6251146361419,6255532532700), powerIntervalFromScaled (3832389941234353/3906250000000000:ℚ) (9723384887673,9723792100443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16338221565988,16375921308446), powerIntervalFromScaled (283545721/214145600:ℚ) (18183467178155,18234583014729)⟩,⟨powerIntervalFromScaled (151628777699576949/1000000000000000000:ℚ) (625420442674,628013982943), powerIntervalFromScaled (931095310543739/1953125000000000:ℚ) (3366777236395,3372253561025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3517546571/3212184000:ℚ) (12134056432660,12145080698257), powerIntervalFromScaled (232871063/200761500:ℚ) (13716608706429,13736974771101)⟩,⟨powerIntervalFromScaled (736211364370164771/1000000000000000000:ℚ) (6376206654608,6380491883403), powerIntervalFromScaled (520987178367112769/500000000000000000:ℚ) (10621881156879,10622839348992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12474376818275,12487331802846), powerIntervalFromScaled (232871063/200761500:ℚ) (13716608706429,13736974771101)⟩,⟨powerIntervalFromScaled (736211364370164771/1000000000000000000:ℚ) (6376206654608,6380491883403), powerIntervalFromScaled (503971159086362769/500000000000000000:ℚ) (10116752769237,10116928351178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18183467178155,18234583014729), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (89905362822964771/1000000000000000000:ℚ) (290138343779,291675776989), powerIntervalFromScaled (218516641092362769/500000000000000000:ℚ) (2963070482722,2968456156524)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T22Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T22Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8289309545256,8296580148380), powerIntervalFromScaled (747879557/803046000:ℚ) (8587272632027,8593386373792)⟩,⟨powerIntervalFromScaled (548638033698076949/1000000000000000000:ℚ) (4138899972543,4144354507864), powerIntervalFromScaled (429669318689712769/500000000000000000:ℚ) (8003050876741,8005712896716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (3224389291/6424368000:ℚ) (2287286191705,2303108178607)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (115155408930462769/500000000000000000:ℚ) (1155929633408,1159659214401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4478674100742,4495516583095), powerIntervalFromScaled (1565222593/2141456000:ℚ) (5112993945808,5129046175924)⟩,⟨powerIntervalFromScaled (167574489246676949/1000000000000000000:ℚ) (724413046475,727257541569), powerIntervalFromScaled (256452308796312769/500000000000000000:ℚ) (3748897458131,3754392704278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (747879557/803046000:ℚ) (8587272632027,8593386373792), powerIntervalFromScaled (25337329/26768200:ℚ) (8890847418612,8895733023331)⟩,⟨powerIntervalFromScaled (170161374708696979/500000000000000000:ℚ) (2051736047554,2056593453396), powerIntervalFromScaled (122082535688890549/200000000000000000:ℚ) (4841470864678,4846716666684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3224389291/6424368000:ℚ) (2287286191705,2303108178607), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2736523336393,2753144882947)⟩,⟨powerIntervalFromScaled (769227118789451/200000000000000000:ℚ) (2826398012,2861089276), powerIntervalFromScaled (144837947307403021/500000000000000000:ℚ) (1619157330003,1623564448790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565222593/2141456000:ℚ) (5112993945808,5129046175924), powerIntervalFromScaled (829583349/1070728000:ℚ) (5792246752658,5807045730036)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (60308789822990549/200000000000000000:ℚ) (1717569378414,1722092655537)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (25337329/26768200:ℚ) (8890847418612,8895733023331), powerIntervalFromScaled (49037531/50190375:ℚ) (9514882992345,9517094254164)⟩,⟨powerIntervalFromScaled (17244810925887779/1000000000000000000:ℚ) (25632947519,25862294485), powerIntervalFromScaled (87012048083569689/200000000000000000:ℚ) (2943433822842,2948813077292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2736523336393,2753144882947), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922)⟩,⟨powerIntervalFromScaled (27688106401270311/200000000000000000:ℚ) (547142525372,549521145760), powerIntervalFromScaled (598187597296012221/1000000000000000000:ℚ) (4699657757046,4704958719944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5792246752658,5807045730036), powerIntervalFromScaled (461763727/535364000:ℚ) (7287007092331,7297792078451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (292615255669512221/1000000000000000000:ℚ) (1643357908756,1647794400806)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/50190375:ℚ) (9514882992345,9517094254164), powerIntervalFromScaled (265613603/267682000:ℚ) (9835368796091,9836131762758)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4542112932130687/40000000000000000:ℚ) (408911093550,410867363694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4344872463583,4361829938932)⟩,⟨powerIntervalFromScaled (17355094363173313/40000000000000000:ℚ) (2931681238136,2937056557086), powerIntervalFromScaled (612969309061327763/1000000000000000000:ℚ) (4871298097420,4876531502351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7287007092331,7297792078451), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8103200415911,8111168413586)⟩,⟨powerIntervalFromScaled (2357740464557313/40000000000000000:ℚ) (156018434049,156990506872), powerIntervalFromScaled (260754728317927763/1000000000000000000:ℚ) (1387275763729,1391372761800)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (265613603/267682000:ℚ) (9835368796091,9836131762758), powerIntervalFromScaled (1605921931/1606092000:ℚ) (9997734091861,9997744679026)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50576194146939759/1000000000000000000:ℚ) (124586262544,125404610436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4344872463583,4361829938932), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4651524291310,4668190670220)⟩,⟨powerIntervalFromScaled (260636927223678549/500000000000000000:ℚ) (3839132062795,3844623057005), powerIntervalFromScaled (599625827397739759/1000000000000000000:ℚ) (4716271476632,4721566303908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8103200415911,8111168413586), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8528642959749,8534988191682)⟩,⟨powerIntervalFromScaled (67297051150578549/500000000000000000:ℚ) (524950148820,527264883903), powerIntervalFromScaled (223793032164939759/1000000000000000000:ℚ) (1108179734906,1111825273874)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605921931/1606092000:ℚ) (9997734091861,9997744679026), powerIntervalFromScaled (42987789/42829120:ℚ) (10079075287216,10079448003554)⟩,⟨powerIntervalFromScaled (25073477906610653/1000000000000000000:ℚ) (44429571743,44790303757), powerIntervalFromScaled (26614560606874833/500000000000000000:ℚ) (134306590000,135173624212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4651524291310,4668190670220), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4809033739527,4825513502044)⟩,⟨powerIntervalFromScaled (550466928057610653/1000000000000000000:ℚ) (4159190432101,4164641301180), powerIntervalFromScaled (293925050634424833/500000000000000000:ℚ) (4580797104890,4586139388754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8528642959749,8534988191682), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8745717820812,8751196681161)⟩,⟨powerIntervalFromScaled (157898610145910653/1000000000000000000:ℚ) (663789066530,666482470422), powerIntervalFromScaled (100069117212474833/500000000000000000:ℚ) (940407339278,943732227054)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (42987789/42829120:ℚ) (10079075287216,10079448003554), powerIntervalFromScaled (404540561/401523000:ℚ) (10160755559457,10161516342908)⟩,⟨powerIntervalFromScaled (8974360637539921/250000000000000000:ℚ) (75281726358,75833227724), powerIntervalFromScaled (61735261637134721/1000000000000000000:ℚ) (166996953324,168020369196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4809033739527,4825513502044), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494)⟩,⟨powerIntervalFromScaled (138372132572889921/250000000000000000:ℚ) (4192782620935,4198227095858), powerIntervalFromScaled (588739416406034721/1000000000000000000:ℚ) (4590984168949,4596323090031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8745717820812,8751196681161), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8965701462910,8970276760902)⟩,⟨powerIntervalFromScaled (38755350187689921/250000000000000000:ℚ) (646091225661,648738991119), powerIntervalFromScaled (195071008277534721/1000000000000000000:ℚ) (905628076990,908881132485)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (15/64:ℚ) (448342748690,454894867936)⟩ ![
    ⟨⟨powerIntervalFromScaled (404540561/401523000:ℚ) (10160755559457,10161516342908), powerIntervalFromScaled (2161629763/2141456000:ℚ) (10201726873458,10202683481758)⟩,⟨powerIntervalFromScaled (12141033333198941/250000000000000000:ℚ) (117371437455,118152916928), powerIntervalFromScaled (6105528062727739/100000000000000000:ℚ) (164301013312,165311924241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494), powerIntervalFromScaled (37350239243/51394944000:ℚ) (5050544480370,5066691599975)⟩,⟨powerIntervalFromScaled (140540830377773941/250000000000000000:ℚ) (4289701409745,4295125196174), powerIntervalFromScaled (58019680109377739/100000000000000000:ℚ) (4493428466995,4498798195174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8965701462910,8970276760902), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9076785557200,9080895004101)⟩,⟨powerIntervalFromScaled (40185745274623941/250000000000000000:ℚ) (681434387542,684172591213), powerIntervalFromScaled (18056069028197739/100000000000000000:ℚ) (808388295612,811429649883)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (448342748690,454894867936), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (2161629763/2141456000:ℚ) (10201726873458,10202683481758), powerIntervalFromScaled (3248564801/3212184000:ℚ) (10242785668037,10243939298005)⟩,⟨powerIntervalFromScaled (203117307957911/3906250000000000:ℚ) (129766874419,130611306725), powerIntervalFromScaled (63898023750270989/1000000000000000000:ℚ) (175664256253,176727437698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37350239243/51394944000:ℚ) (5050544480370,5066691599975), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5132450144233,5148472082288)⟩,⟨powerIntervalFromScaled (17548273512778913/31250000000000000:ℚ) (4282767067033,4288192443127), powerIntervalFromScaled (579016263059070989/1000000000000000000:ℚ) (4479999591039,4485373313932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9076785557200,9080895004101), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9188598617294,9192232767790)⟩,⟨powerIntervalFromScaled (4911521370585163/31250000000000000:ℚ) (659284804910,661966661164), powerIntervalFromScaled (176392155376070989/1000000000000000000:ℚ) (781112638245,784091552486)⟩⟩])

private theorem secondLRRLLLChecked : secondLRRLLL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) false)=true :=
  by decide +kernel

private def secondLRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (13/64:ℚ) (330075758244,335379100679)⟩ ![
    ⟨⟨powerIntervalFromScaled (3248564801/3212184000:ℚ) (10242785668037,10243939298005), powerIntervalFromScaled (1301873983/1284873600:ℚ) (10283931964641,10285283815063)⟩,⟨powerIntervalFromScaled (54874329039131291/1000000000000000000:ℚ) (140450661138,141347919589), powerIntervalFromScaled (16547280003720591/250000000000000000:ℚ) (184997259951,186102544661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5132450144233,5148472082288), powerIntervalFromScaled (37913903873/51394944000:ℚ) (5215058085093,5230947591326)⟩,⟨powerIntervalFromScaled (560307951412831291/1000000000000000000:ℚ) (4268912914721,4274341416597), powerIntervalFromScaled (144305668098820591/250000000000000000:ℚ) (4459621701850,4465001371780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9188598617294,9192232767790), powerIntervalFromScaled (16561377259/17131648000:ℚ) (9301141227304,9304290587314)⟩,⟨powerIntervalFromScaled (152973651814031291/1000000000000000000:ℚ) (633588874296,636203962989), powerIntervalFromScaled (42901956272295591/250000000000000000:ℚ) (750178870538,753085242660)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (330075758244,335379100679), powerIntervalFromScaled (25/128:ℚ) (303502507498,308499868411)⟩ ![
    ⟨⟨powerIntervalFromScaled (1301873983/1284873600:ℚ) (10283931964641,10285283815063), powerIntervalFromScaled (13030980143/12848736000:ℚ) (10304537932895,10305989343703)⟩,⟨powerIntervalFromScaled (59270699825229849/1000000000000000000:ℚ) (157292721083,158270811281), powerIntervalFromScaled (32535564633929019/500000000000000000:ℚ) (180423735148,181508478173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37913903873/51394944000:ℚ) (5215058085093,5230947591326), powerIntervalFromScaled (76109640061/102789888000:ℚ) (5256625638947,5272446191812)⟩,⟨powerIntervalFromScaled (562625015014329849/1000000000000000000:ℚ) (4294879465965,4300302054437), powerIntervalFromScaled (285979258611329019/500000000000000000:ℚ) (4399984698279,4405380971674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16561377259/17131648000:ℚ) (9301141227304,9304290587314), powerIntervalFromScaled (33216698623/34263296000:ℚ) (9357686295280,9360589684586)⟩,⟨powerIntervalFromScaled (153810665736929849/1000000000000000000:ℚ) (638689755911,641318220710), powerIntervalFromScaled (81675101500779019/500000000000000000:ℚ) (697737873900,700516862264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/128:ℚ) (303502507498,308499868411), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (13030980143/12848736000:ℚ) (10304537932895,10305989343703), powerIntervalFromScaled (543467519/535364000:ℚ) (10325165784682,10326717056309)⟩,⟨powerIntervalFromScaled (60229072708259941/1000000000000000000:ℚ) (161044251388,162039967443), powerIntervalFromScaled (2634943134932621/40000000000000000:ℚ) (183702726102,184802213887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76109640061/102789888000:ℚ) (5256625638947,5272446191812), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5298369036922,5314118801569)⟩,⟨powerIntervalFromScaled (561488898182259941/1000000000000000000:ℚ) (4282141101072,4287566619841), powerIntervalFromScaled (22826592310724621/40000000000000000:ℚ) (4385367727672,4390767887097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33216698623/34263296000:ℚ) (9357686295280,9360589684586), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9414413968483,9417068995372)⟩,⟨powerIntervalFromScaled (151193878801959941/1000000000000000000:ℚ) (622786230032,625372787261), powerIntervalFromScaled (6422349685392621/40000000000000000:ℚ) (680286970342,683022281815)⟩⟩]))

private theorem secondLRRLLRChecked : secondLRRLLR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) true)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split secondLRRLLL secondLRRLLR

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRRLLLChecked secondLRRLLRChecked

private def secondLRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (23/128:ℚ) (253903234849,258299196601)⟩ ![
    ⟨⟨powerIntervalFromScaled (543467519/535364000:ℚ) (10325165784682,10326717056309), powerIntervalFromScaled (13055460769/12848736000:ℚ) (10345815522675,10347466955797)⟩,⟨powerIntervalFromScaled (15262813559938359/250000000000000000:ℚ) (164285091570,165295928451), powerIntervalFromScaled (66541007641113119/1000000000000000000:ℚ) (186444326699,187556075299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5298369036922,5314118801569), powerIntervalFromScaled (76673304691/102789888000:ℚ) (5340288370034,5355965504228)⟩,⟨powerIntervalFromScaled (140050349849163359/250000000000000000:ℚ) (4267720032605,4273148800485), powerIntervalFromScaled (569220682417113119/1000000000000000000:ℚ) (4369069650434,4374474057070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9414413968483,9417068995372), powerIntervalFromScaled (33404586833/34263296000:ℚ) (9471324319129,9473728585851)⟩,⟨powerIntervalFromScaled (37106272808588359/250000000000000000:ℚ) (606099083298,608641014099), powerIntervalFromScaled (157616189261013119/1000000000000000000:ℚ) (662045129135,664734067515)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/128:ℚ) (253903234849,258299196601), powerIntervalFromScaled (11/64:ℚ) (230863460890,234964945630)⟩ ![
    ⟨⟨powerIntervalFromScaled (13055460769/12848736000:ℚ) (10345815522675,10347466955797), powerIntervalFromScaled (6533850541/6424368000:ℚ) (10366487149540,10368239045081)⟩,⟨powerIntervalFromScaled (61737953390401831/1000000000000000000:ℚ) (167007653223,168031118595), powerIntervalFromScaled (6707420611139559/100000000000000000:ℚ) (188643849251,189765390669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76673304691/102789888000:ℚ) (5340288370034,5355965504228), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5382383729011,5397986383153)⟩,⟨powerIntervalFromScaled (558763219583201831/1000000000000000000:ℚ) (4251629599548,4257061906789), powerIntervalFromScaled (56762692137549559/100000000000000000:ℚ) (4351105339632,4356514322546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33404586833/34263296000:ℚ) (9471324319129,9473728585851), powerIntervalFromScaled (16749265469/17131648000:ℚ) (9528417419258,9530568522038)⟩,⟨powerIntervalFromScaled (145505005694701831/1000000000000000000:ℚ) (588657768735,591152320756), powerIntervalFromScaled (15452332646599559/100000000000000000:ℚ) (643043097799,645682930172)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (230863460890,234964945630), powerIntervalFromScaled (21/128:ℚ) (208987329120,212799137038)⟩ ![
    ⟨⟨powerIntervalFromScaled (6533850541/6424368000:ℚ) (10366487149540,10368239045081), powerIntervalFromScaled (871996093/856582400:ℚ) (10387180667946,10389033327072)⟩,⟨powerIntervalFromScaled (6228990533905053/100000000000000000:ℚ) (169206318880,170239934033), powerIntervalFromScaled (421712455802917/6250000000000000:ℚ) (190298425900,191427308531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5382383729011,5397986383153), powerIntervalFromScaled (77236969321/102789888000:ℚ) (5424655204293,5440181521441)⟩,⟨powerIntervalFromScaled (55717508590215053/100000000000000000:ℚ) (4233884052107,4239320157366), powerIntervalFromScaled (1768388546816771/3125000000000000:ℚ) (4331490606211,4336904459396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16749265469/17131648000:ℚ) (9528417419258,9530568522038), powerIntervalFromScaled (33592475043/34263296000:ℚ) (9585693340735,9587588869786)⟩,⟨powerIntervalFromScaled (14243435106765053/100000000000000000:ℚ) (570493591223,572937977993), powerIntervalFromScaled (945506037229167/6250000000000000:ℚ) (623313438454,625901394594)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/128:ℚ) (208987329120,212799137038), powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665)⟩ ![
    ⟨⟨powerIntervalFromScaled (871996093/856582400:ℚ) (10387180667946,10389033327072), powerIntervalFromScaled (3273045427/3212184000:ℚ) (10407896080557,10409849804680)⟩,⟨powerIntervalFromScaled (31353936823680889/500000000000000000:ℚ) (170877369928,171918670528), powerIntervalFromScaled (13548243988003381/200000000000000000:ℚ) (191406955157,192540744157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77236969321/102789888000:ℚ) (5424655204293,5440181521441), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5467102886039,5482551001923)⟩,⟨powerIntervalFromScaled (277718876961530889/500000000000000000:ℚ) (4214498568237,4219938695609), powerIntervalFromScaled (112798753261063381/200000000000000000:ℚ) (4310242219294,4315661198762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33592475043/34263296000:ℚ) (9585693340735,9587588869786), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9643152155253,9644789694790)⟩,⟨powerIntervalFromScaled (69606942318180889/500000000000000000:ℚ) (551639786159,554031186797), powerIntervalFromScaled (29577990532223381/200000000000000000:ℚ) (602890603287,605423875397)⟩⟩]))

private theorem secondLRRLRLChecked : secondLRRLRL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true) false)=true :=
  by decide +kernel

private def secondLRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665), powerIntervalFromScaled (19/128:ℚ) (168695450736,171944359889)⟩ ![
    ⟨⟨powerIntervalFromScaled (3273045427/3212184000:ℚ) (10407896080557,10409849804680), powerIntervalFromScaled (13104422021/12848736000:ℚ) (10428633390036,10430688480810)⟩,⟨powerIntervalFromScaled (12598530545204323/200000000000000000:ℚ) (172018927061,173065463769), powerIntervalFromScaled (4242298416265751/62500000000000000:ℚ) (191970058315,193106335928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5467102886039,5482551001923), powerIntervalFromScaled (77800633951/102789888000:ℚ) (5509726864122,5525094907172)⟩,⟨powerIntervalFromScaled (110710402017964323/200000000000000000:ℚ) (4193489273085,4198933609174), powerIntervalFromScaled (35122255882003251/62500000000000000:ℚ) (4287377930042,4292802250983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9643152155253,9644789694790), powerIntervalFromScaled (33780363253/34263296000:ℚ) (9700793934334,9702171062583)⟩,⟨powerIntervalFromScaled (27168878909744323/200000000000000000:ℚ) (532131608887,534467168203), powerIntervalFromScaled (9021947949415751/62500000000000000:ℚ) (581811020071,584286762910)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/128:ℚ) (168695450736,171944359889), powerIntervalFromScaled (9/64:ℚ) (150263612615,153240373036)⟩ ![
    ⟨⟨powerIntervalFromScaled (13104422021/12848736000:ℚ) (10428633390036,10430688480810), powerIntervalFromScaled (2186110389/2141456000:ℚ) (10449392599042,10451549358369)⟩,⟨powerIntervalFromScaled (63145070642777359/1000000000000000000:ℚ) (172630901933,173680240971), powerIntervalFromScaled (13576316733083813/200000000000000000:ℚ) (191990044942,193126410839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77800633951/102789888000:ℚ) (5509726864122,5525094907172), powerIntervalFromScaled (39041233133/51394944000:ℚ) (5552527228136,5567813319496)⟩,⟨powerIntervalFromScaled (551518674530077359/1000000000000000000:ℚ) (4170873261825,4176321952882), powerIntervalFromScaled (111954447251363813/200000000000000000:ℚ) (4262916499786,4268346333780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33780363253/34263296000:ℚ) (9700793934334,9702171062583), powerIntervalFromScaled (16937153679/17131648000:ℚ) (9758618749325,9759733038540)⟩,⟨powerIntervalFromScaled (132326702625677359/1000000000000000000:ℚ) (512006436516,514283265555), powerIntervalFromScaled (28133105847123813/200000000000000000:ℚ) (560113189240,562528520684)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/64:ℚ) (150263612615,153240373036), powerIntervalFromScaled (17/128:ℚ) (132963168787,135674730377)⟩ ![
    ⟨⟨powerIntervalFromScaled (2186110389/2141456000:ℚ) (10449392599042,10451549358369), powerIntervalFromScaled (772288391/755808000:ℚ) (10470173710234,10472432440257)⟩,⟨powerIntervalFromScaled (15791498086850829/250000000000000000:ℚ) (172714959083,173764682778), powerIntervalFromScaled (67756616514858797/1000000000000000000:ℚ) (191470886926,192604958595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39041233133/51394944000:ℚ) (5552527228136,5567813319496), powerIntervalFromScaled (78364298581/102789888000:ℚ) (5595504067396,5610706320946)⟩,⟨powerIntervalFromScaled (137334651069625829/250000000000000000:ℚ) (4146668626542,4152121775663), powerIntervalFromScaled (557443153605458797/1000000000000000000:ℚ) (4236877733245,4242313205549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16937153679/17131648000:ℚ) (9758618749325,9759733038540), powerIntervalFromScaled (1998132439/2015488000:ℚ) (9816626671408,9817475687879)⟩,⟨powerIntervalFromScaled (32165416896300829/250000000000000000:ℚ) (491303884145,493519061244), powerIntervalFromScaled (136834001486558797/1000000000000000000:ℚ) (537837794348,540189796456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/128:ℚ) (132963168787,135674730377), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (772288391/755808000:ℚ) (10470173710234,10472432440257), powerIntervalFromScaled (164264287/160609200:ℚ) (10490976726268,10493337729374)⟩,⟨powerIntervalFromScaled (63056323392716087/1000000000000000000:ℚ) (172274487416,173322194772), powerIntervalFromScaled (16875722577802397/250000000000000000:ℚ) (190418200763,191547613986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78364298581/102789888000:ℚ) (5595504067396,5610706320946), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5638657470941,5653773993316)⟩,⟨powerIntervalFromScaled (547012696998516087/1000000000000000000:ℚ) (4120894487959,4126352152339), powerIntervalFromScaled (138742463648752397/250000000000000000:ℚ) (4209282517959,4214723704861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1998132439/2015488000:ℚ) (9816626671408,9817475687879), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9874817771589,9875399075659)⟩,⟨powerIntervalFromScaled (124850188764216087/1000000000000000000:ℚ) (470065937913,472216510353), powerIntervalFromScaled (33214398548452397/250000000000000000:ℚ) (515027828126,517313548786)⟩⟩]))

private theorem secondLRRLRRChecked : secondLRRLRR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true) true)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split secondLRRLRL secondLRRLRR

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRRLRLChecked secondLRRLRRChecked

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (7/64:ℚ) (87757584578,89721284106)⟩ ![
    ⟨⟨powerIntervalFromScaled (164264287/160609200:ℚ) (10490976726268,10493337729374), powerIntervalFromScaled (6582811793/6424368000:ℚ) (10532648483474,10535214940885)⟩,⟨powerIntervalFromScaled (30361021520668081/500000000000000000:ℚ) (162984945084,163989727482), powerIntervalFromScaled (34347996158961759/500000000000000000:ℚ) (195384364070,196535678299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5638657470941,5653773993316), powerIntervalFromScaled (39604897763/51394944000:ℚ) (5725494325664,5740433676709)⟩,⟨powerIntervalFromScaled (270100084729468081/500000000000000000:ℚ) (4045698830497,4051168287421), powerIntervalFromScaled (276963958925311759/500000000000000000:ℚ) (4197674628534,4203118138692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9874817771589,9875399075659), powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991749789447,9991788326002)⟩,⟨powerIntervalFromScaled (57532352264818081/500000000000000000:ℚ) (416936470423,418918978836), powerIntervalFromScaled (65155943892911759/500000000000000000:ℚ) (500591630048,502834624286)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/64:ℚ) (87757584578,89721284106), powerIntervalFromScaled (3/32:ℚ) (63098426821,64609862790)⟩ ![
    ⟨⟨powerIntervalFromScaled (6582811793/6424368000:ℚ) (10532648483474,10535214940885), powerIntervalFromScaled (1099175351/1070728000:ℚ) (10574407891865,10577181016052)⟩,⟨powerIntervalFromScaled (29927059453725243/500000000000000000:ℚ) (159573139478,160561959586), powerIntervalFromScaled (67309605158422651/1000000000000000000:ℚ) (189617524119,190743388272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39604897763/51394944000:ℚ) (5725494325664,5740433676709), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5813038499144,5827793018943)⟩,⟨powerIntervalFromScaled (267396459309175243/500000000000000000:ℚ) (3986330258182,3991807553613), powerIntervalFromScaled (548025020939422651/1000000000000000000:ℚ) (4132106069877,4137561799630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991749789447,9991788326002), powerIntervalFromScaled (8609492997/8565824000:ℚ) (10108901306934,10109415367617)⟩,⟨powerIntervalFromScaled (53315341875475243/500000000000000000:ℚ) (372811120140,374646376951), powerIntervalFromScaled (121399474561122651/1000000000000000000:ℚ) (451098773223,453190435478)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (63098426821,64609862790), powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235)⟩ ![
    ⟨⟨powerIntervalFromScaled (1099175351/1070728000:ℚ) (10574407891865,10577181016052), powerIntervalFromScaled (1654883183/1606092000:ℚ) (10658189746851,10661379849778)⟩,⟨powerIntervalFromScaled (5426602540523449/100000000000000000:ℚ) (138168712408,139054793411), powerIntervalFromScaled (67261263286283139/1000000000000000000:ℚ) (189417438261,190542414724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5813038499144,5827793018943), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5990251608231,6004613257017)⟩,⟨powerIntervalFromScaled (51994268468133449/100000000000000000:ℚ) (3824733977173,3830225864080), powerIntervalFromScaled (543398202558383139/1000000000000000000:ℚ) (4080943140248,4086407327411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8609492997/8565824000:ℚ) (10108901306934,10109415367617), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10345300517756,10346949450482)⟩,⟨powerIntervalFromScaled (8570906533483449/100000000000000000:ℚ) (270458325555,271919988072), powerIntervalFromScaled (113811921779383139/1000000000000000000:ℚ) (410282900535,412243672273)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654883183/1606092000:ℚ) (10658189746851,10661379849778), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (8306712052939257/200000000000000000:ℚ) (93273928503,93927181731), powerIntervalFromScaled (30935512657562769/500000000000000000:ℚ) (167536895974,168562808455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5990251608231,6004613257017), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (97590054595219257/200000000000000000:ℚ) (3483958825925,3489447515928), powerIntervalFromScaled (264332419588562769/500000000000000000:ℚ) (3919387346049,3924871895772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10345300517756,10346949450482), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (8306712052939257/200000000000000000:ℚ) (93273928503,93927181731), powerIntervalFromScaled (46579974112312769/500000000000000000:ℚ) (305702720438,307298654247)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (1679363809/1606092000:ℚ) (10996827431663,11001734335905)⟩,⟨powerIntervalFromScaled (55033132819/2000000000000:ℚ) (50934186820,51337258242), powerIntervalFromScaled (9616266027940743/200000000000000000:ℚ) (115660771712,116433413398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (10676263307/12848736000:ℚ) (6727535257685,6740007717116)⟩,⟨powerIntervalFromScaled (1134223070721/2500000000000:ℚ) (3130489194528,3135921834404), powerIntervalFromScaled (99088464421180743/200000000000000000:ℚ) (3562848667291,3568342354913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (4539606761/4282912000:ℚ) (11319948389887,11326539337402)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9616266027940743/200000000000000000:ℚ) (115660771712,116433413398)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (1679363809/1606092000:ℚ) (10996827431663,11001734335905), powerIntervalFromScaled (845802061/803046000:ℚ) (11168254777624,11174049629976)⟩,⟨powerIntervalFromScaled (13272984529616861/1000000000000000000:ℚ) (17447499058,17613720725), powerIntervalFromScaled (20726859851931919/500000000000000000:ℚ) (93010566367,93662370490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/12848736000:ℚ) (6727535257685,6740007717116), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7113311299885,7124642354462)⟩,⟨powerIntervalFromScaled (418213712081016861/1000000000000000000:ℚ) (2777480228135,2782797284303), powerIntervalFromScaled (234191468550831919/500000000000000000:ℚ) (3280603006554,3286066363254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4539606761/4282912000:ℚ) (11319948389887,11326539337402), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11824758765385,11834067371192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (52728789591983139/1000000000000000000:ℚ) (132455575625,133313422429)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/803046000:ℚ) (11168254777624,11174049629976), powerIntervalFromScaled (113589629/107072800:ℚ) (11341089566285,11347792228332)⟩,⟨powerIntervalFromScaled (1520128958047603/250000000000000000:ℚ) (5540345730,5602715443), powerIntervalFromScaled (10689143104536641/250000000000000000:ℚ) (97337733918,98013207907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7113311299885,7124642354462), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7510566207435,7520620040900)⟩,⟨powerIntervalFromScaled (97199433643847603/250000000000000000:ℚ) (2495202268595,2500378987595), powerIntervalFromScaled (112062730048011641/250000000000000000:ℚ) (3075502713632,3080921438654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11824758765385,11834067371192), powerIntervalFromScaled (4727494971/4282912000:ℚ) (12341268440151,12353462982232)⟩,⟨powerIntervalFromScaled (5723456589488359/250000000000000000:ℚ) (38871662828,39195088404), powerIntervalFromScaled (23621639889452397/250000000000000000:ℚ) (312121082297,313740790924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (113589629/107072800:ℚ) (11341089566285,11347792228332), powerIntervalFromScaled (429021187/401523000:ℚ) (11515333117445,11522963572406)⟩,⟨powerIntervalFromScaled (270250843863379/40000000000000000:ℚ) (6468300644,6539604613), powerIntervalFromScaled (13109640465726059/250000000000000000:ℚ) (131385624262,132238142756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7510566207435,7520620040900), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7919340865829,7927978287610)⟩,⟨powerIntervalFromScaled (14650191983047379/40000000000000000:ℚ) (2285529142936,2290570992967), powerIntervalFromScaled (108872724436976059/250000000000000000:ℚ) (2947716371875,2953097042955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4727494971/4282912000:ℚ) (12341268440151,12353462982232), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125)⟩,⟨powerIntervalFromScaled (11894831380923941/250000000000000000:ℚ) (113890604185,114654060700), powerIntervalFromScaled (5176933139012621/40000000000000000:ℚ) (495583747240,497811775051)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11515333117445,11522963572406), powerIntervalFromScaled (1148136603/1070728000:ℚ) (11602983589149,11611085472105)⟩,⟨powerIntervalFromScaled (24628662430765279/1000000000000000000:ℚ) (43276160796,43629241307), powerIntervalFromScaled (12949402853635079/250000000000000000:ℚ) (129032549780,129873303925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7919340865829,7927978287610), powerIntervalFromScaled (23325352819/25697472000:ℚ) (8128060638640,8135936620886)⟩,⟨powerIntervalFromScaled (372143547552665279/1000000000000000000:ℚ) (2339732049337,2344811417497), powerIntervalFromScaled (102849209144035079/250000000000000000:ℚ) (2711207775446,2716495902946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12869507983456,12884759568125), powerIntervalFromScaled (9736822257/8565824000:ℚ) (13138035864884,13154881008055)⟩,⟨powerIntervalFromScaled (20904968796639921/250000000000000000:ℚ) (260826396169,262250201397), powerIntervalFromScaled (129750891164234721/1000000000000000000:ℚ) (497428004417,499661552700)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1148136603/1070728000:ℚ) (11602983589149,11611085472105), powerIntervalFromScaled (1728325061/1606092000:ℚ) (11690986742682,11699565094753)⟩,⟨powerIntervalFromScaled (16210480062425167/500000000000000000:ℚ) (64816128815,65305552994), powerIntervalFromScaled (62063362823089347/1000000000000000000:ℚ) (168302789683,169332239060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23325352819/25697472000:ℚ) (8128060638640,8135936620886), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8339675288054,8346753796063)⟩,⟨powerIntervalFromScaled (183851044996925167/500000000000000000:ℚ) (2298813062752,2303864283566), powerIntervalFromScaled (409555657873989347/1000000000000000000:ℚ) (2693396063173,2698676005549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9736822257/8565824000:ℚ) (13138035864884,13154881008055), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13409507440505,13427989960445)⟩,⟨powerIntervalFromScaled (91441864750410653/1000000000000000000:ℚ) (297453961009,299019042719), powerIntervalFromScaled (70210763222174833/500000000000000000:ℚ) (558686035656,561097350015)⟩⟩])

private theorem secondRLRLLChecked : secondRLRLL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) false)=true :=
  by decide +kernel

private def secondRLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171)⟩ ![
    ⟨⟨powerIntervalFromScaled (1728325061/1606092000:ℚ) (11690986742682,11699565094753), powerIntervalFromScaled (2308513519/2141456000:ℚ) (11735120625992,11743939107737)⟩,⟨powerIntervalFromScaled (46873015470260241/1000000000000000000:ℚ) (111414837630,112165378308), powerIntervalFromScaled (63631028090232499/1000000000000000000:ℚ) (174586703839,175644977050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8339675288054,8346753796063), powerIntervalFromScaled (47496202583/51394944000:ℚ) (8446569715864,8453235847175)⟩,⟨powerIntervalFromScaled (375943341526460241/1000000000000000000:ℚ) (2374921965953,2380024684759), powerIntervalFromScaled (398762173553032499/1000000000000000000:ℚ) (2589737331550,2594966109776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13409507440505,13427989960445), powerIntervalFromScaled (19755476829/17131648000:ℚ) (13546348263857,13565666010993)⟩,⟨powerIntervalFromScaled (108221041692067501/1000000000000000000:ℚ) (381010483898,382873668649), powerIntervalFromScaled (135299674855339759/1000000000000000000:ℚ) (528999002228,531325495818)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (2308513519/2141456000:ℚ) (11735120625992,11743939107737), powerIntervalFromScaled (693778087/642436800:ℚ) (11779342740725,11788402618053)⟩,⟨powerIntervalFromScaled (1054508344043561/20000000000000000:ℚ) (132443127085,133300911971), powerIntervalFromScaled (17539724059882611/250000000000000000:ℚ) (201529004320,202707155204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47496202583/51394944000:ℚ) (8446569715864,8453235847175), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8554189685813,8560434280324)⟩,⟨powerIntervalFromScaled (7510445019501561/20000000000000000:ℚ) (2371013980394,2376114144677), powerIntervalFromScaled (99753496813082611/250000000000000000:ℚ) (2592140865254,2597370899067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19755476829/17131648000:ℚ) (13546348263857,13565666010993), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13683926387192,13704090444139)⟩,⟨powerIntervalFromScaled (27740966886742389/250000000000000000:ℚ) (395284722138,397195899147), powerIntervalFromScaled (2776867308128439/20000000000000000:ℚ) (549483646091,551868926319)⟩⟩])

private theorem secondRLRLRLChecked : secondRLRLRL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518)⟩ ![
    ⟨⟨powerIntervalFromScaled (693778087/642436800:ℚ) (11779342740725,11788402618053), powerIntervalFromScaled (6950021183/6424368000:ℚ) (11823653107139,11832955647831)⟩,⟨powerIntervalFromScaled (118286982677101/2000000000000000:ℚ) (156796893765,157772644440), powerIntervalFromScaled (38627347825564671/500000000000000000:ℚ) (232179511663,233487490635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8554189685813,8560434280324), powerIntervalFromScaled (48059867213/51394944000:ℚ) (8662535799103,8668349646706)⟩,⟨powerIntervalFromScaled (751208182902101/2000000000000000:ℚ) (2371773350570,2376874011981), powerIntervalFromScaled (199885000571164671/500000000000000000:ℚ) (2599361211756,2604594997415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13683926387192,13704090444139), powerIntervalFromScaled (19943365039/17131648000:ℚ) (13822242265368,13843263757102)⟩,⟨powerIntervalFromScaled (56601834497785329/500000000000000000:ℚ) (407064805995,409015006649), powerIntervalFromScaled (283774639177099/2000000000000000:ℚ) (567276813135,569712226442)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1119109093675,1130620735518), powerIntervalFromScaled (47/128:ℚ) (1171817773688,1183617021409)⟩ ![
    ⟨⟨powerIntervalFromScaled (6950021183/6424368000:ℚ) (11823653107139,11832955647831), powerIntervalFromScaled (13912282679/12848736000:ℚ) (11845841391047,11855265739424)⟩,⟨powerIntervalFromScaled (2734569577689443/40000000000000000:ℚ) (193999379925,195144605553), powerIntervalFromScaled (78799997173371521/1000000000000000000:ℚ) (239036040256,240372201017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48059867213/51394944000:ℚ) (8662535799103,8668349646706), powerIntervalFromScaled (96401566741/102789888000:ℚ) (8716981346543,8722576351333)⟩,⟨powerIntervalFromScaled (15265327130053443/40000000000000000:ℚ) (2427928280631,2433064705573), powerIntervalFromScaled (394911727976971521/1000000000000000000:ℚ) (2553074139192,2558283349940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/17131648000:ℚ) (13822242265368,13843263757102), powerIntervalFromScaled (39980674183/34263296000:ℚ) (13891677004153,13913131398344)⟩,⟨powerIntervalFromScaled (121058918649528479/1000000000000000000:ℚ) (449240447779,451326274809), powerIntervalFromScaled (5496893057990557/40000000000000000:ℚ) (541239346028,543601106771)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/128:ℚ) (1171817773688,1183617021409), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (13912282679/12848736000:ℚ) (11845841391047,11855265739424), powerIntervalFromScaled (290094229/267682000:ℚ) (11868051745458,11877598219166)⟩,⟨powerIntervalFromScaled (9009362075552759/125000000000000000:ℚ) (209668118514,210881385741), powerIntervalFromScaled (41351469712971451/500000000000000000:ℚ) (256634368469,258041531995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96401566741/102789888000:ℚ) (8716981346543,8722576351333), powerIntervalFromScaled (355453673/377904000:ℚ) (8771608653891,8776982494690)⟩,⟨powerIntervalFromScaled (47767058631502759/125000000000000000:ℚ) (2432634886693,2437774220388), powerIntervalFromScaled (197794471938171451/500000000000000000:ℚ) (2559510346306,2564723048711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39980674183/34263296000:ℚ) (13891677004153,13913131398344), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13961296351372,13983186445084)⟩,⟨powerIntervalFromScaled (60940310942328549/500000000000000000:ℚ) (453728443078,455828343033), powerIntervalFromScaled (17310490748422241/125000000000000000:ℚ) (547394561845,549773899926)⟩⟩]))

private theorem secondRLRLRRChecked : secondRLRLRR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRLRLR : SmallRowFastTree := .split secondRLRLRL secondRLRLRR

private theorem secondRLRLRChecked : secondRLRLR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLRLChecked secondRLRLRRChecked

private def secondRLRL : SmallRowFastTree := .split secondRLRLL secondRLRLR

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRLRLLChecked secondRLRLRChecked

private def secondRLRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (49/128:ℚ) (1281121371849,1293482076325)⟩ ![
    ⟨⟨powerIntervalFromScaled (290094229/267682000:ℚ) (11868051745458,11877598219166), powerIntervalFromScaled (2787352661/2569747200:ℚ) (11890284172895,11899953089812)⟩,⟨powerIntervalFromScaled (75929253467772237/1000000000000000000:ℚ) (226349538562,227633316654), powerIntervalFromScaled (3469980228771757/40000000000000000:ℚ) (275296579851,276777063456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8771608653891,8776982494690), powerIntervalFromScaled (96965231371/102789888000:ℚ) (8826417795449,8831568144885)⟩,⟨powerIntervalFromScaled (382767747960472237/1000000000000000000:ℚ) (2438542509926,2443685475370), powerIntervalFromScaled (15855752595039757/40000000000000000:ℚ) (2567166507294,2572383331703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13961296351372,13983186445084), powerIntervalFromScaled (40168562393/34263296000:ℚ) (14031100363362,14053428958909)⟩,⟨powerIntervalFromScaled (4902998194884243/40000000000000000:ℚ) (457531857774,459643631958), powerIntervalFromScaled (139418333441927763/1000000000000000000:ℚ) (552830677110,555225452794)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/128:ℚ) (1281121371849,1293482076325), powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364)⟩ ![
    ⟨⟨powerIntervalFromScaled (2787352661/2569747200:ℚ) (11890284172895,11899953089812), powerIntervalFromScaled (6974501809/6424368000:ℚ) (11912538675879,11922330354118)⟩,⟨powerIntervalFromScaled (79927740570239881/1000000000000000000:ℚ) (244079924574,245436628061), powerIntervalFromScaled (22735021812741729/250000000000000000:ℚ) (295058493577,296614551921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96965231371/102789888000:ℚ) (8826417795449,8831568144885), powerIntervalFromScaled (48623531843/51394944000:ℚ) (8881408845328,8886333369858)⟩,⟨powerIntervalFromScaled (383527438996239881/1000000000000000000:ℚ) (2445657903861,2450805215161), powerIntervalFromScaled (99331681248891729/250000000000000000:ℚ) (2576049748867,2581271313193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40168562393/34263296000:ℚ) (14031100363362,14053428958909), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14101089096339,14123859001283)⟩,⟨powerIntervalFromScaled (30785382948933271/250000000000000000:ℚ) (460642956569,462764408351), powerIntervalFromScaled (140225124146260119/1000000000000000000:ℚ) (557538139035,559946218388)⟩⟩])

private theorem secondRLRRLLLChecked : secondRLRRLLL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRLRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1337723862777,1350357851364), powerIntervalFromScaled (51/128:ℚ) (1395631752919,1408533692026)⟩ ![
    ⟨⟨powerIntervalFromScaled (6974501809/6424368000:ℚ) (11912538675879,11922330354118), powerIntervalFromScaled (273749881/251936000:ℚ) (11934815256929,11944730014835)⟩,⟨powerIntervalFromScaled (84070780797999513/1000000000000000000:ℚ) (262895781002,264327764035), powerIntervalFromScaled (47637534164089997/500000000000000000:ℚ) (315956149844,317589969625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48623531843/51394944000:ℚ) (8881408845328,8886333369858), powerIntervalFromScaled (97528896001/102789888000:ℚ) (8936581877458,8941278237374)⟩,⟨powerIntervalFromScaled (384415958544099513/1000000000000000000:ℚ) (2453988325994,2459140685959), powerIntervalFromScaled (199194025691639997/500000000000000000:ℚ) (2586167692802,2591394600126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14101089096339,14123859001283), powerIntervalFromScaled (2373908859/2015488000:ℚ) (14171262606411,14194476633544)⟩,⟨powerIntervalFromScaled (61789986858910003/500000000000000000:ℚ) (463055078684,465184012113), powerIntervalFromScaled (140903881072900487/1000000000000000000:ℚ) (561508413477,563927666869)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (51/128:ℚ) (1395631752919,1408533692026), powerIntervalFromScaled (103/256:ℚ) (1425076357675,1438110186490)⟩ ![
    ⟨⟨powerIntervalFromScaled (273749881/251936000:ℚ) (11934815256929,11944730014835), powerIntervalFromScaled (1117389127/1027898880:ℚ) (11945961827516,11955938244708)⟩,⟨powerIntervalFromScaled (89480172674122711/1000000000000000000:ℚ) (288124227006,289653999864), powerIntervalFromScaled (9638272192739081/100000000000000000:ℚ) (321368643855,323022260445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528896001/102789888000:ℚ) (8936581877458,8941278237374), powerIntervalFromScaled (195339624317/205579776000:ℚ) (8964236659920,8968818058217)⟩,⟨powerIntervalFromScaled (388192191323222711/1000000000000000000:ℚ) (2489493623012,2494667029037), powerIntervalFromScaled (39620605987449081/100000000000000000:ℚ) (2565379875234,2570595740792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2373908859/2015488000:ℚ) (14171262606411,14194476633544), powerIntervalFromScaled (80806845311/68526592000:ℚ) (14206418670359,14229855815019)⟩,⟨powerIntervalFromScaled (12726201302080919/100000000000000000:ℚ) (483470056430,485661566718), powerIntervalFromScaled (137911584356977289/1000000000000000000:ℚ) (544073328951,546443195595)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/256:ℚ) (1425076357675,1438110186490), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (1117389127/1027898880:ℚ) (11945961827516,11955938244708), powerIntervalFromScaled (3493371061/3212184000:ℚ) (11957113918564,11967152074715)⟩,⟨powerIntervalFromScaled (3667169132286083/40000000000000000:ℚ) (298589279964,300158628138), powerIntervalFromScaled (49320084782387197/500000000000000000:ℚ) (332490012014,334183880079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (195339624317/205579776000:ℚ) (8964236659920,8968818058217), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8991936965585,8996402815031)⟩,⟨powerIntervalFromScaled (15550166171022083/40000000000000000:ℚ) (2494791283992,2499967765133), powerIntervalFromScaled (198406343162187197/500000000000000000:ℚ) (2571153820543,2576372778171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80806845311/68526592000:ℚ) (14206418670359,14229855815019), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14241620949568,14265281916912)⟩,⟨powerIntervalFromScaled (63702757359762803/500000000000000000:ℚ) (484271379207,486465319050), powerIntervalFromScaled (5525350236501917/40000000000000000:ℚ) (545361798132,547735342804)⟩⟩]))

private theorem secondRLRRLLRChecked : secondRLRRLLR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRLRRLL : SmallRowFastTree := .split secondRLRRLLL secondRLRRLLR

private theorem secondRLRRLLChecked : secondRLRRLL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRLRRLLLChecked secondRLRRLLRChecked

private def secondRLRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (105/256:ℚ) (1484949123122,1498242391506)⟩ ![
    ⟨⟨powerIntervalFromScaled (3493371061/3212184000:ℚ) (11957113918564,11967152074715), powerIntervalFromScaled (9319736267/8565824000:ℚ) (11968271530386,11978371505199)⟩,⟨powerIntervalFromScaled (93914678758164181/1000000000000000000:ℚ) (309349005989,310958470829), powerIntervalFromScaled (50466952195670057/500000000000000000:ℚ) (343913199666,345647831387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8991936965585,8996402815031), powerIntervalFromScaled (195903288947/205579776000:ℚ) (9019682803642,9024032516239)⟩,⟨powerIntervalFromScaled (389348577654164181/1000000000000000000:ℚ) (2500398865603,2505578583449), powerIntervalFromScaled (198725799844620057/500000000000000000:ℚ) (2577239559035,2582461754741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14241620949568,14265281916912), powerIntervalFromScaled (80994733521/68526592000:ℚ) (14276869451019,14300754946857)⟩,⟨powerIntervalFromScaled (63758399354529943/500000000000000000:ℚ) (484893088016,487088911469), powerIntervalFromScaled (138323665407635819/1000000000000000000:ℚ) (546463937227,548840624419)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/256:ℚ) (1484949123122,1498242391506), powerIntervalFromScaled (53/128:ℚ) (1515378167322,1528798918785)⟩ ![
    ⟨⟨powerIntervalFromScaled (9319736267/8565824000:ℚ) (11968271530386,11978371505199), powerIntervalFromScaled (13985724557/12848736000:ℚ) (11979434663298,11989596536505)⟩,⟨powerIntervalFromScaled (48093287007422409/500000000000000000:ℚ) (320408038194,322058151296), powerIntervalFromScaled (20652794446773133/200000000000000000:ℚ) (355642786161,357418683445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (195903288947/205579776000:ℚ) (9019682803642,9024032516239), powerIntervalFromScaled (98092560631/102789888000:ℚ) (9047474183269,9051707170253)⟩,⟨powerIntervalFromScaled (194987755320022409/500000000000000000:ℚ) (2506317488010,2511500601719), powerIntervalFromScaled (79624568981653133/200000000000000000:ℚ) (2583638212187,2588863789316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80994733521/68526592000:ℚ) (14276869451019,14300754946857), powerIntervalFromScaled (40544338813/34263296000:ℚ) (14312164181687,14336274912479)⟩,⟨powerIntervalFromScaled (25519163965886867/200000000000000000:ℚ) (485334708971,487531869692), powerIntervalFromScaled (69240631791277591/500000000000000000:ℚ) (547379097270,549758391319)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/128:ℚ) (1515378167322,1528798918785), powerIntervalFromScaled (107/256:ℚ) (1546136235487,1559682934763)⟩ ![
    ⟨⟨powerIntervalFromScaled (13985724557/12848736000:ℚ) (11979434663298,11989596536505), powerIntervalFromScaled (27983689427/25697472000:ℚ) (11990603317614,12000827168975)⟩,⟨powerIntervalFromScaled (49247481826617309/500000000000000000:ℚ) (331771020630,333462303511), powerIntervalFromScaled (105630418540488747/1000000000000000000:ℚ) (367683361415,369501015581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98092560631/102789888000:ℚ) (9047474183269,9051707170253), powerIntervalFromScaled (196466953577/205579776000:ℚ) (9075311113633,9079426785476)⟩,⟨powerIntervalFromScaled (195317501001567309/500000000000000000:ℚ) (2512548303822,2517734969959), powerIntervalFromScaled (398826466543388747/1000000000000000000:ℚ) (2590350933257,2595580032340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40544338813/34263296000:ℚ) (14312164181687,14336274912479), powerIntervalFromScaled (81182621731/68526592000:ℚ) (14347505148539,14371841821396)⟩,⟨powerIntervalFromScaled (127642533298411253/1000000000000000000:ℚ) (485595834347,487793785495), powerIntervalFromScaled (69303250794432691/500000000000000000:ℚ) (548106693171,550488058162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/256:ℚ) (1546136235487,1559682934763), powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445)⟩ ![
    ⟨⟨powerIntervalFromScaled (27983689427/25697472000:ℚ) (11990603317614,12000827168975), powerIntervalFromScaled (466598829/428291200:ℚ) (12001777493647,12012063402952)⟩,⟨powerIntervalFromScaled (100839896844433503/1000000000000000000:ℚ) (343442607982,345175571755), powerIntervalFromScaled (21606657677594641/200000000000000000:ℚ) (380039525595,381899417064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (196466953577/205579776000:ℚ) (9075311113633,9079426785476), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9103193603890,9107191370299)⟩,⟨powerIntervalFromScaled (391327100109733503/1000000000000000000:ℚ) (2519092498171,2524282870554), powerIntervalFromScaled (79912501757214641/200000000000000000:ℚ) (2597378907344,2602611665942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81182621731/68526592000:ℚ) (14347505148539,14371841821396), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14382892358535,14407455681218)⟩,⟨powerIntervalFromScaled (25531378940905359/200000000000000000:ℚ) (485676122729,487874316868), powerIntervalFromScaled (138699330982166497/1000000000000000000:ℚ) (548646203811,551029103466)⟩⟩]))

private theorem secondRLRRLRLChecked : secondRLRRLRL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1577223760431,1590894839445), powerIntervalFromScaled (109/256:ℚ) (1608641171501,1622435029595)⟩ ![
    ⟨⟨powerIntervalFromScaled (466598829/428291200:ℚ) (12001777493647,12012063402952), powerIntervalFromScaled (28008170053/25697472000:ℚ) (12012957191711,12023305238780)⟩,⟨powerIntervalFromScaled (103221422362043439/1000000000000000000:ℚ) (355427465277,357202610327), powerIntervalFromScaled (22094525297539711/200000000000000000:ℚ) (392715888824,394618486806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9103193603890,9107191370299), powerIntervalFromScaled (197030618207/205579776000:ℚ) (9131121663184,9135000933103)⟩,⟨powerIntervalFromScaled (392051852929743439/1000000000000000000:ℚ) (2525951288787,2531145518331), powerIntervalFromScaled (80066203092679711/200000000000000000:ℚ) (2604723351425,2609959903976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14382892358535,14407455681218), powerIntervalFromScaled (81370509941/68526592000:ℚ) (14418325818627,14443116499548)⟩,⟨powerIntervalFromScaled (25527772000220289/200000000000000000:ℚ) (485575299219,487773188214), powerIntervalFromScaled (138759703714756561/1000000000000000000:ℚ) (548997172157,551381069733)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/256:ℚ) (1608641171501,1622435029595), powerIntervalFromScaled (55/128:ℚ) (1640388894639,1654303898793)⟩ ![
    ⟨⟨powerIntervalFromScaled (28008170053/25697472000:ℚ) (12012957191711,12023305238780), powerIntervalFromScaled (14010205183/12848736000:ℚ) (12024142412120,12034552676800)⟩,⟨powerIntervalFromScaled (105639588588996269/1000000000000000000:ℚ) (367730267609,369548083279), powerIntervalFromScaled (112948477191887817/1000000000000000000:ℚ) (405717070894,407662833084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197030618207/205579776000:ℚ) (9131121663184,9135000933103), powerIntervalFromScaled (98656225261/102789888000:ℚ) (9159095300647,9162855482258)⟩,⟨powerIntervalFromScaled (392809308043196269/1000000000000000000:ℚ) (2533125926054,2538324160610), powerIntervalFromScaled (401132030044587817/1000000000000000000:ℚ) (2612385514399,2617625992060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81370509941/68526592000:ℚ) (14418325818627,14443116499548), powerIntervalFromScaled (40732227023/34263296000:ℚ) (14453805535763,14478824283980)⟩,⟨powerIntervalFromScaled (127588385499712183/1000000000000000000:ℚ) (485293155672,487490190591), powerIntervalFromScaled (138787572129003731/1000000000000000000:ℚ) (549159205431,551543563609)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/128:ℚ) (1640388894639,1654303898793), powerIntervalFromScaled (111/256:ℚ) (1672467352441,1686501837492)⟩ ![
    ⟨⟨powerIntervalFromScaled (14010205183/12848736000:ℚ) (12024142412120,12034552676800), powerIntervalFromScaled (9344216893/8565824000:ℚ) (12035333155189,12045805717357)⟩,⟨powerIntervalFromScaled (108094443523845391/1000000000000000000:ℚ) (380355699878,382216664150), powerIntervalFromScaled (28865221125033837/250000000000000000:ℚ) (419047701004,421037073277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98656225261/102789888000:ℚ) (9159095300647,9162855482258), powerIntervalFromScaled (197594282837/205579776000:ℚ) (9187114525402,9190755026124)⟩,⟨powerIntervalFromScaled (393599512647145391/1000000000000000000:ℚ) (2540617693061,2545820077260), powerIntervalFromScaled (100491398911858837/250000000000000000:ℚ) (2620366677109,2625611207602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40732227023/34263296000:ℚ) (14453805535763,14478824283980), powerIntervalFromScaled (81558398151/68526592000:ℚ) (14489331516881,14514579042104)⟩,⟨powerIntervalFromScaled (31876356966041163/250000000000000000:ℚ) (484829550977,487025181985), powerIntervalFromScaled (138782888950854609/1000000000000000000:ℚ) (549131975305,551516256082)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/256:ℚ) (1672467352441,1686501837492), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (9344216893/8565824000:ℚ) (12035333155189,12045805717357), powerIntervalFromScaled (1752805687/1606092000:ℚ) (12046529421230,12057064360791)⟩,⟨powerIntervalFromScaled (110586034788319129/1000000000000000000:ℚ) (393308456551,395213035734), powerIntervalFromScaled (59004946032359877/500000000000000000:ℚ) (432712417505,434745833616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197594282837/205579776000:ℚ) (9187114525402,9190755026124), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9215179346559,9218699573051)⟩,⟨powerIntervalFromScaled (394422513562319129/1000000000000000000:ℚ) (2548427905640,2553634580736), powerIntervalFromScaled (201415877521709877/500000000000000000:ℚ) (2628668152351,2633916859807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81558398151/68526592000:ℚ) (14489331516881,14514579042104), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14524903768914,14550380781497)⟩,⟨powerIntervalFromScaled (63694972052240123/500000000000000000:ℚ) (484184411380,486378087638), powerIntervalFromScaled (138745607282280871/1000000000000000000:ℚ) (548915218123,551298882706)⟩⟩]))

private theorem secondRLRRLRRChecked : secondRLRRLRR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRLRRLR : SmallRowFastTree := .split secondRLRRLRL secondRLRRLRR

private theorem secondRLRRLRChecked : secondRLRRLR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRRLRLChecked secondRLRRLRRChecked

private def secondRLRRL : SmallRowFastTree := .split secondRLRRLL secondRLRRLR

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRLRRLLChecked secondRLRRLRChecked

private def secondRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (57/128:ℚ) (1770691310738,1785073929273)⟩ ![
    ⟨⟨powerIntervalFromScaled (1752805687/1606092000:ℚ) (12046529421230,12057064360791), powerIntervalFromScaled (4678228603/4282912000:ℚ) (12068938523483,12079598457666)⟩,⟨powerIntervalFromScaled (111987424610510259/1000000000000000000:ℚ) (400654336292,402583365404), powerIntervalFromScaled (124338059807186937/1000000000000000000:ℚ) (467235230654,469377085099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9215179346559,9218699573051), powerIntervalFromScaled (99219889891/102789888000:ℚ) (9271445814464,9274723709437)⟩,⟨powerIntervalFromScaled (392474899433410259/1000000000000000000:ℚ) (2529957596255,2535154065939), powerIntervalFromScaled (407473067274286937/1000000000000000000:ℚ) (2673294179714,2678564673167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14524903768914,14550380781497), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14596187113416,14622125234377)⟩,⟨powerIntervalFromScaled (123499374961213063/1000000000000000000:ℚ) (462611356515,464738915072), powerIntervalFromScaled (142265253060589741/1000000000000000000:ℚ) (569498602455,571940216531)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1770691310738,1785073929273), powerIntervalFromScaled (29/64:ℚ) (1837835224880,1852441026827)⟩ ![
    ⟨⟨powerIntervalFromScaled (4678228603/4282912000:ℚ) (12068938523483,12079598457666), powerIntervalFromScaled (7023463061/6424368000:ℚ) (12091369721386,12102154970161)⟩,⟨powerIntervalFromScaled (58576795702256761/500000000000000000:ℚ) (428106346506,430124989667), powerIntervalFromScaled (129694069805953963/1000000000000000000:ℚ) (497107929548,499340520476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99219889891/102789888000:ℚ) (9271445814464,9274723709437), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9327894777025,9330927958005)⟩,⟨powerIntervalFromScaled (197138146310056761/500000000000000000:ℚ) (2547039721208,2552245636257), powerIntervalFromScaled (409443340707853963/1000000000000000000:ℚ) (2692310712195,2697590150138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14596187113416,14622125234377), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14667655624590,14694057703111)⟩,⟨powerIntervalFromScaled (123030789187346037/1000000000000000000:ℚ) (460034334551,462153895594), powerIntervalFromScaled (71018340945243239/500000000000000000:ℚ) (568154550254,570592414783)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1837835224880,1852441026827), powerIntervalFromScaled (59/128:ℚ) (1906311948012,1921133519094)⟩ ![
    ⟨⟨powerIntervalFromScaled (7023463061/6424368000:ℚ) (12091369721386,12102154970161), powerIntervalFromScaled (2811833287/2569747200:ℚ) (12113823017442,12124733901013)⟩,⟨powerIntervalFromScaled (1530843129664909/12500000000000000:ℚ) (456942306565,459052243285), powerIntervalFromScaled (67598666838055643/500000000000000000:ℚ) (528411112163,530735901316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9327894777025,9330927958005), powerIntervalFromScaled (99783554521/102789888000:ℚ) (9384526306723,9387312385183)⟩,⟨powerIntervalFromScaled (4952620024452409/12500000000000000:ℚ) (2565413577165,2570629460828), powerIntervalFromScaled (205772414056105643/500000000000000000:ℚ) (2712641085460,2717929864003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14667655624590,14694057703111), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14739309357642,14766178248070)⟩,⟨powerIntervalFromScaled (61215628322144357/500000000000000000:ℚ) (456743875974,458853193987), powerIntervalFromScaled (1770962304156341/12500000000000000:ℚ) (566041499988,568473460040)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1906311948012,1921133519094), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (2811833287/2569747200:ℚ) (12113823017442,12124733901013), powerIntervalFromScaled (1172617229/1070728000:ℚ) (12136298414155,12147335252957)⟩,⟨powerIntervalFromScaled (31982341692416307/250000000000000000:ℚ) (487200198836,489403001791), powerIntervalFromScaled (140848183699796723/1000000000000000000:ℚ) (561182282196,563600619305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99783554521/102789888000:ℚ) (9384526306723,9387312385183), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9441340475868,9443877057234)⟩,⟨powerIntervalFromScaled (99568796585491307/250000000000000000:ℚ) (2585091114377,2590317456005), powerIntervalFromScaled (413777854771696723/1000000000000000000:ℚ) (2734297477713,2739595955792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14739309357642,14766178248070), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14811148367672,14838486929505)⟩,⟨powerIntervalFromScaled (121700450320203277/1000000000000000000:ℚ) (452743158790,454839974927), powerIntervalFromScaled (35296450221283693/250000000000000000:ℚ) (563160099521,565583989063)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (61/128:ℚ) (2047276549664,2062506439771)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172617229/1070728000:ℚ) (12136298414155,12147335252957), powerIntervalFromScaled (14083647061/12848736000:ℚ) (12158795914025,12169959028723)⟩,⟨powerIntervalFromScaled (66769850233387793/500000000000000000:ℚ) (518918133638,521215263971), powerIntervalFromScaled (146646947291035899/1000000000000000000:ℚ) (595459067062,597972185368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9441340475868,9443877057234), powerIntervalFromScaled (100347219151/102789888000:ℚ) (9498337356590,9500622040258)⟩,⟨powerIntervalFromScaled (200236699656637793/500000000000000000:ℚ) (2606084808918,2611322061361), powerIntervalFromScaled (416142741119735899/1000000000000000000:ℚ) (2757292572947,2762601069753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14811148367672,14838486929505), powerIntervalFromScaled (41295891653/34263296000:ℚ) (14883172709669,14910983807551)⟩,⟨powerIntervalFromScaled (120838048060664101/1000000000000000000:ℚ) (448036525134,450118565651), powerIntervalFromScaled (70281388708012207/500000000000000000:ℚ) (559512059956,561925700034)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (2047276549664,2062506439771), powerIntervalFromScaled (31/64:ℚ) (2119770678262,2135192637595)⟩ ![
    ⟨⟨powerIntervalFromScaled (14083647061/12848736000:ℚ) (12158795914025,12169959028723), powerIntervalFromScaled (7047943687/6424368000:ℚ) (12181315519550,12192605231041)⟩,⟨powerIntervalFromScaled (1088271922851247/7812500000000000:ℚ) (552134344509,554527147218), powerIntervalFromScaled (30518789429290111/200000000000000000:ℚ) (631279212746,633888224597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100347219151/102789888000:ℚ) (9498337356590,9500622040258), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9555517020848,9557547400194)⟩,⟨powerIntervalFromScaled (12587643412801863/31250000000000000:ℚ) (2628407661208,2633656238190), powerIntervalFromScaled (83727960577990111/200000000000000000:ℚ) (2781639558767,2786958351169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (14883172709669,14910983807551), powerIntervalFromScaled (20694917879/17131648000:ℚ) (14955382438513,14983668942224)⟩,⟨powerIntervalFromScaled (23968746483589889/200000000000000000:ℚ) (442629507131,444694481853), powerIntervalFromScaled (4368986406041887/31250000000000000:ℚ) (555100173016,557501369940)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2119770678262,2135192637595), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (7047943687/6424368000:ℚ) (12181315519550,12192605231041), powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245)⟩,⟨powerIntervalFromScaled (71468963496213739/500000000000000000:ℚ) (573459964368,575912602007), powerIntervalFromScaled (6687523802898687/40000000000000000:ℚ) (721959815537,724798348404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9555517020848,9557547400194), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755)⟩,⟨powerIntervalFromScaled (199770234120713739/500000000000000000:ℚ) (2597168368608,2602401017990), powerIntervalFromScaled (17190717797706687/40000000000000000:ℚ) (2890968892588,2896330032642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (14955382438513,14983668942224), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (4408743872953313/40000000000000000:ℚ) (391389599185,393287757971), powerIntervalFromScaled (73113001237786261/500000000000000000:ℚ) (592949054460,595455334507)⟩⟩])

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (33/64:ℚ) (2423230279069,2439334439408)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245), powerIntervalFromScaled (2357474771/2141456000:ℚ) (12271615048108,12283414360366)⟩,⟨powerIntervalFromScaled (155198633028087779/1000000000000000000:ℚ) (647176966698,649827552711), powerIntervalFromScaled (11258074977656297/62500000000000000:ℚ) (805551101000,808586025286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755), powerIntervalFromScaled (50878190363/51394944000:ℚ) (9786064946329,9787053922224)⟩,⟨powerIntervalFromScaled (404834676842287779/1000000000000000000:ℚ) (2647896720418,2653154952710), powerIntervalFromScaled (27233050419012547/62500000000000000:ℚ) (2950083042509,2955464492475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15246076316174,15276293243400)⟩,⟨powerIntervalFromScaled (6704032635899953/62500000000000000:ℚ) (376072150945,377918547215), powerIntervalFromScaled (144089255275312221/1000000000000000000:ℚ) (580260431561,582731897969)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2423230279069,2439334439408), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (2357474771/2141456000:ℚ) (12271615048108,12283414360366), powerIntervalFromScaled (208372489/188952000:ℚ) (12316897511143,12328953555169)⟩,⟨powerIntervalFromScaled (168059899823432061/1000000000000000000:ℚ) (727498701605,730350678292), powerIntervalFromScaled (193669436425122751/1000000000000000000:ℚ) (896082477359,899315471298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50878190363/51394944000:ℚ) (9786064946329,9787053922224), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902437468503,9902891147374)⟩,⟨powerIntervalFromScaled (410666140602932061/1000000000000000000:ℚ) (2704134474518,2709419372567), powerIntervalFromScaled (442224446603022751/1000000000000000000:ℚ) (3014934210037,3020335907281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15246076316174,15276293243400), powerIntervalFromScaled (616963241/503872000:ℚ) (15392536995040,15423736485586)⟩,⟨powerIntervalFromScaled (103776690381477249/1000000000000000000:ℚ) (358240635988,360025593622), powerIntervalFromScaled (141418393218267939/1000000000000000000:ℚ) (564523956571,566951668882)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (208372489/188952000:ℚ) (12316897511143,12328953555169), powerIntervalFromScaled (592428771/535364000:ℚ) (12407727934177,12420301313719)⟩,⟨powerIntervalFromScaled (88476239499351343/500000000000000000:ℚ) (784761535247,787748884129), powerIntervalFromScaled (14193361997952543/62500000000000000:ℚ) (1132280978358,1135969313120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902437468503,9902891147374), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136736122289,10137382465567)⟩,⟨powerIntervalFromScaled (202622181906951343/500000000000000000:ℚ) (2651835333886,2657095491378), powerIntervalFromScaled (29283737264452543/62500000000000000:ℚ) (3282217592939,3287681223408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15392536995040,15423736485586), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15687688000180,15720887523664)⟩,⟨powerIntervalFromScaled (5029384776403707/62500000000000000:ℚ) (246517859451,247884435944), powerIntervalFromScaled (76553070997898657/500000000000000000:ℚ) (634395417455,637012625235)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (592428771/535364000:ℚ) (12407727934177,12420301313719), powerIntervalFromScaled (3566812939/3212184000:ℚ) (12498912485420,12512008375373)⟩,⟨powerIntervalFromScaled (102841590920142617/500000000000000000:ℚ) (978941851351,982344082773), powerIntervalFromScaled (25842287575119319/100000000000000000:ℚ) (1369083684503,1373154017215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136736122289,10137382465567), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10373478562978,10375264480244)⟩,⟨powerIntervalFromScaled (209678785676592617/500000000000000000:ℚ) (2788650626233,2793972324255), powerIntervalFromScaled (48552205693999319/100000000000000000:ℚ) (3458511541973,3463998053860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15687688000180,15720887523664), powerIntervalFromScaled (10676263307/8565824000:ℚ) (15985814738721,16021061106174)⟩,⟨powerIntervalFromScaled (6957313084910681/100000000000000000:ℚ) (199061317814,200228725346), powerIntervalFromScaled (72611045619907383/500000000000000000:ℚ) (586976618671,589466563383)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (3566812939/3212184000:ℚ) (12498912485420,12512008375373), powerIntervalFromScaled (894763313/803046000:ℚ) (12590451323164,12604074913092)⟩,⟨powerIntervalFromScaled (236856569317090717/1000000000000000000:ℚ) (1204527236213,1208339322185), powerIntervalFromScaled (73048356649723927/250000000000000000:ℚ) (1639877827315,1644310128423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10373478562978,10375264480244), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10613122554990,10616087972662)⟩,⟨powerIntervalFromScaled (435655263360090717/1000000000000000000:ℚ) (2949351383257,2954732592732), powerIntervalFromScaled (126184204710773927/250000000000000000:ℚ) (3661498633896,3666994907655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (15985814738721,16021061106174), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16286920631716,16324260975447)⟩,⟨powerIntervalFromScaled (14124199682801073/250000000000000000:ℚ) (146595128921,147522210169), powerIntervalFromScaled (135162036918409283/1000000000000000000:ℚ) (528208401430,530532602647)⟩⟩])

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (894763313/803046000:ℚ) (12590451323164,12604074913092), powerIntervalFromScaled (239419571/214145600:ℚ) (12682344605231,12696501099329)⟩,⟨powerIntervalFromScaled (16905716568285851/62500000000000000:ℚ) (1464060408102,1468266078606), powerIntervalFromScaled (82105501593931881/250000000000000000:ℚ) (1947175682650,1951937967009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10613122554990,10616087972662), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10855672145735,10859857361786)⟩,⟨powerIntervalFromScaled (28384739927929601/62500000000000000:ℚ) (3135221555409,3140655325084), powerIntervalFromScaled (131538720798281881/250000000000000000:ℚ) (3892073434132,3897560455089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16286920631716,16324260975447), powerIntervalFromScaled (10864151517/8565824000:ℚ) (16591009074128,16630490845602)⟩,⟨powerIntervalFromScaled (10306231119868119/250000000000000000:ℚ) (92257181521,92904834083), powerIntervalFromScaled (7681719345920399/62500000000000000:ℚ) (459357113594,461474569371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (239419571/214145600:ℚ) (12682344605231,12696501099329), powerIntervalFromScaled (1801766939/1606092000:ℚ) (12774592488971,12789287106032)⟩,⟨powerIntervalFromScaled (306605857851390899/1000000000000000000:ℚ) (1760104303542,1764675147807), powerIntervalFromScaled (367124470370094409/1000000000000000000:ℚ) (2293508446035,2298555938641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10855672145735,10859857361786), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11101131345241,11106577026231)⟩,⟨powerIntervalFromScaled (474876865831490899/1000000000000000000:ℚ) (3347658225699,3353131960497), powerIntervalFromScaled (549791716319694409/1000000000000000000:ℚ) (4151695681319,4157147921857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10864151517/8565824000:ℚ) (16591009074128,16630490845602), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16898083435252,16939754402999)⟩,⟨powerIntervalFromScaled (23741976519605591/1000000000000000000:ℚ) (41006125404,41344010791), powerIntervalFromScaled (108440871845309101/1000000000000000000:ℚ) (382148331699,384015371070)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (1801766939/1606092000:ℚ) (12774592488971,12789287106032), powerIntervalFromScaled (151167271/133841000:ℚ) (12960152688553,12975939266107)⟩,⟨powerIntervalFromScaled (335866361319991077/1000000000000000000:ℚ) (2012377585527,2017200142869), powerIntervalFromScaled (92254313220869689/200000000000000000:ℚ) (3207671383272,3213121127361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11101131345241,11106577026231), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11600794428113,11608884498515)⟩,⟨powerIntervalFromScaled (472571838079191077/1000000000000000000:ℚ) (3323807289055,3329277564371), powerIntervalFromScaled (125723536095469689/200000000000000000:ℚ) (5055130942464,5060281987019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16898083435252,16939754402999), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17521203264960,17567397188829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (123279430952208923/1000000000000000000:ℚ) (461401185505,463524991109)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12960152688553,12975939266107), powerIntervalFromScaled (365249513/321218400:ℚ) (13147133171458,13164032758880)⟩,⟨powerIntervalFromScaled (210286105163346979/500000000000000000:ℚ) (2800527895328,2805854455644), powerIntervalFromScaled (17384376674071217/31250000000000000:ℚ) (4224116720643,4229554869032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11600794428113,11608884498515), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12112143163525,12123044640865)⟩,⟨powerIntervalFromScaled (262335511064096979/500000000000000000:ℚ) (3875954450873,3881442796066), powerIntervalFromScaled (21632371237946217/31250000000000000:ℚ) (5824464910669,5829166917886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17521203264960,17567397188829), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18156306577336,18207218285290)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1565546811399671/15625000000000000:ℚ) (340219860364,341941375515)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (365249513/321218400:ℚ) (13147133171458,13164032758880), powerIntervalFromScaled (919243939/803046000:ℚ) (13335535179921,13353568942015)⟩,⟨powerIntervalFromScaled (515455381805311079/1000000000000000000:ℚ) (3776326349986,3781820643117), powerIntervalFromScaled (132301211793110549/200000000000000000:ℚ) (5448505666010,5453447398112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12112143163525,12123044640865), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12635208358060,12649091107159)⟩,⟨powerIntervalFromScaled (585903165290911079/1000000000000000000:ℚ) (4558520300595,4563869820190), powerIntervalFromScaled (153001011951770549/200000000000000000:ℚ) (6746004268190,6749969873802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18156306577336,18207218285290), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18803419443645,18859246227975)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32117743675550549/200000000000000000:ℚ) (680473616547,683209398680)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (919243939/803046000:ℚ) (13335535179921,13353568942015), powerIntervalFromScaled (616909397/535364000:ℚ) (13525359948951,13544549165371)⟩,⟨powerIntervalFromScaled (620632162635376949/1000000000000000000:ℚ) (4961047390466,4966241855780), powerIntervalFromScaled (24280919925159199/31250000000000000:ℚ) (6901870593643,6905692323563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12635208358060,12649091107159), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13170020285537,13187056975906)⟩,⟨powerIntervalFromScaled (656381381581876949/1000000000000000000:ℚ) (5386592465285,5391570032389), powerIntervalFromScaled (3308680155434353/3906250000000000:ℚ) (7835063540866,7837917914405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18803419443645,18859246227975), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19462567561782,19523509148480)⟩,⟨powerIntervalFromScaled (22736164324476949/1000000000000000000:ℚ) (38478924678,38799670757), powerIntervalFromScaled (7193781601021699/31250000000000000:ℚ) (1155119863307,1158848044008)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (616909397/535364000:ℚ) (13525359948951,13544549165371), powerIntervalFromScaled (232871063/200761500:ℚ) (13716608706429,13736974771101)⟩,⟨powerIntervalFromScaled (736211364370164771/1000000000000000000:ℚ) (6376206654608,6380491883403), powerIntervalFromScaled (451422002552562769/500000000000000000:ℚ) (8605450671258,8607380430672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13170020285537,13187056975906), powerIntervalFromScaled (232871063/200761500:ℚ) (13716608706429,13736974771101)⟩,⟨powerIntervalFromScaled (736211364370164771/1000000000000000000:ℚ) (6376206654608,6380491883403), powerIntervalFromScaled (469188985723262769/500000000000000000:ℚ) (9107719296375,9108990222920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19462567561782,19523509148480), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (89905362822964771/1000000000000000000:ℚ) (290138343779,291675776989), powerIntervalFromScaled (154561621911012769/500000000000000000:ℚ) (1781381162738,1785975222268)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T22Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T22Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T22Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T22Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T22Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T22Pack4Fast.wy smallRowParametersB3T22Pack4Fast.wz smallRowParametersB3T22Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9013527273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7470335273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-81597/125000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9080729273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2624617273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-51183/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9192715273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4776851273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-42889/125000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(12240313/100380750:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9538589273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4588037273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-173143/500000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB3T19Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB3T20Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB3T21Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB3T22Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
