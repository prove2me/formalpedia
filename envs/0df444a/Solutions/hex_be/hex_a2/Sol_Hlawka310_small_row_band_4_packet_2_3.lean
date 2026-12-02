-- Prove2me | solution 1 for Hlawka310.small_row_band_4_packet_2_3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:39:33.928194+00:00
-- url     : https://prove2.me/submissions/3c01ce37-dfaf-4450-8d66-a5c282e8f0fd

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

def smallRowParametersB4T2Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(5058991273129/8000000000000:ℚ),(4485871273129/8000000000000:ℚ),(201851/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (232871063/1606092000:ℚ) (157359142220,160427393869)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10596709566018657/20000000000000000:ℚ) (3937630657056,3943070487342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (486875320581,493767833773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (157359142220,160427393869), powerIntervalFromScaled (882523/3212184:ℚ) (621856357871,629942373932)⟩,⟨powerIntervalFromScaled (91082055278353547/200000000000000000:ℚ) (3153392125421,3158787566780), powerIntervalFromScaled (701436499654756177/1000000000000000000:ℚ) (5943199451282,5947781974586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377), powerIntervalFromScaled (296642737/856582400:ℚ) (1022936867857,1033842033751)⟩,⟨powerIntervalFromScaled (83004062081973547/200000000000000000:ℚ) (2751674663079,2756939199923), powerIntervalFromScaled (674391247155456177/1000000000000000000:ℚ) (5610017634230,5614823076454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (486875320581,493767833773), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1164163471082,1175866693242)⟩,⟨powerIntervalFromScaled (80163568892153547/200000000000000000:ℚ) (2614618234084,2619818813436), powerIntervalFromScaled (668484881818656177/1000000000000000000:ℚ) (5538073151321,5542922941237)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (621856357871,629942373932), powerIntervalFromScaled (1090913437/3212184000:ℚ) (980907905246,991558486289)⟩,⟨powerIntervalFromScaled (616082576345288077/1000000000000000000:ℚ) (4912916234857,4918091073555), powerIntervalFromScaled (738198970741696429/1000000000000000000:ℚ) (6405783211122,6410010694356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1022936867857,1033842033751), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1424900139818,1437872293937)⟩,⟨powerIntervalFromScaled (571451195580488077/1000000000000000000:ℚ) (4399648681357,4405002813926), powerIntervalFromScaled (698090919743096429/1000000000000000000:ℚ) (5901652939158,5906264801157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1164163471082,1175866693242), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1621621768497,1635400848852)⟩,⟨powerIntervalFromScaled (551698340088988077/1000000000000000000:ℚ) (4178318352638,4183722999176), powerIntervalFromScaled (683968259420596429/1000000000000000000:ℚ) (5727300134185,5732030361327)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (980907905246,991558486289), powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537)⟩,⟨powerIntervalFromScaled (654354797568376459/1000000000000000000:ℚ) (5367162385738,5372111946431), powerIntervalFromScaled (387758212965059753/500000000000000000:ℚ) (6886491418568,6890297568820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1424900139818,1437872293937), powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765)⟩,⟨powerIntervalFromScaled (607148353045576459/1000000000000000000:ℚ) (4808733610054,4813951548889), powerIntervalFromScaled (365558601236459753/500000000000000000:ℚ) (6315816843141,6320117365510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1621621768497,1635400848852), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353)⟩,⟨powerIntervalFromScaled (580861859786776459/1000000000000000000:ℚ) (4506366755977,4511690587498), powerIntervalFromScaled (355722519802509753/500000000000000000:ℚ) (6068041345477,6072533134999)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537), powerIntervalFromScaled (561399637/1284873600:ℚ) (1686107272124,1700125902941)⟩,⟨powerIntervalFromScaled (350913670320436957/500000000000000000:ℚ) (5948059095216,5952638158668), powerIntervalFromScaled (381842034984338939/500000000000000000:ℚ) (6732874541119,6736820905560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765), powerIntervalFromScaled (296642737/604646400:ℚ) (2163088723802,2178547386316)⟩,⟨powerIntervalFromScaled (326992596151686957/500000000000000000:ℚ) (5362714760930,5367666811498), powerIntervalFromScaled (358325889560088939/500000000000000000:ℚ) (6133313796911,6137756628581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2461724624544,2477826619143)⟩,⟨powerIntervalFromScaled (312028634510336957/500000000000000000:ℚ) (5006508237883,5011641566329), powerIntervalFromScaled (345218844222888939/500000000000000000:ℚ) (5806962451885,5811639558276)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1686107272124,1700125902941), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1966766015695,1981698435755)⟩,⟨powerIntervalFromScaled (706674553085086107/1000000000000000000:ℚ) (6008433423753,6012969014811), powerIntervalFromScaled (768404800728836511/1000000000000000000:ℚ) (6794030390430,6797921549636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2163088723802,2178547386316), powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773)⟩,⟨powerIntervalFromScaled (658643585183286107/1000000000000000000:ℚ) (5418857040706,5423777262536), powerIntervalFromScaled (720706655561036511/1000000000000000000:ℚ) (6184300118043,6188703991412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2461724624544,2477826619143), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2783621453196,2800227932451)⟩,⟨powerIntervalFromScaled (624821603415486107/1000000000000000000:ℚ) (5015508061572,5020637261081), powerIntervalFromScaled (690843065486836511/1000000000000000000:ℚ) (5811965781529,5816639497355)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1966766015695,1981698435755), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2270648700575,2286359927383)⟩,⟨powerIntervalFromScaled (353398368442125717/500000000000000000:ℚ) (6009957788314,6014492270096), powerIntervalFromScaled (768422779854614249/1000000000000000000:ℚ) (6794263641818,6798154588903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097)⟩,⟨powerIntervalFromScaled (329516050906425717/500000000000000000:ℚ) (5423547793642,5428465317040), powerIntervalFromScaled (720505810043014249/1000000000000000000:ℚ) (6181771508551,6186177328718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2783621453196,2800227932451), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3126759881295,3143713271681)⟩,⟨powerIntervalFromScaled (310530701227225717/500000000000000000:ℚ) (4971282425545,4976431684117), powerIntervalFromScaled (686737236104514249/1000000000000000000:ℚ) (5761353455247,5766061174208)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2270648700575,2286359927383), powerIntervalFromScaled (429021187/803046000:ℚ) (2597989439559,2614327541996)⟩,⟨powerIntervalFromScaled (87774427065249689/125000000000000000:ℚ) (5952636838515,5957212637440), powerIntervalFromScaled (190934946235886227/250000000000000000:ℚ) (6733595286731,6737541005329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097), powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500)⟩,⟨powerIntervalFromScaled (81894986521449689/125000000000000000:ℚ) (5376854511375,5381798627316), powerIntervalFromScaled (179014977510836227/250000000000000000:ℚ) (6125882840678,6130331298036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3126759881295,3143713271681), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3491312952493,3508442903530)⟩,⟨powerIntervalFromScaled (76597985046074689/125000000000000000:ℚ) (4874367117840,4879558289225), powerIntervalFromScaled (169532166717886227/250000000000000000:ℚ) (5655695044709,5660471620696)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2597989439559,2614327541996), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2949009801107,2965806674338)⟩,⟨powerIntervalFromScaled (43304673132305591/62500000000000000:ℚ) (5837062575697,5841719188295), powerIntervalFromScaled (9429510223349617/12500000000000000:ℚ) (6612612980098,6616665499404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097)⟩,⟨powerIntervalFromScaled (40439887965061841/62500000000000000:ℚ) (5279337476308,5284335187508), powerIntervalFromScaled (8842277044625867/12500000000000000:ℚ) (6017263277490,6021792435147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3491312952493,3508442903530), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3877446128389,3894569991676)⟩,⟨powerIntervalFromScaled (37499902398943091/62500000000000000:ℚ) (4725871969872,4731121805630), powerIntervalFromScaled (8312855832182117/12500000000000000:ℚ) (5496108518453,5500983538275)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2949009801107,2965806674338), powerIntervalFromScaled (384895037/642436800:ℚ) (3323920186794,3340992248690)⟩,⟨powerIntervalFromScaled (678841719009011193/1000000000000000000:ℚ) (5664423104335,5669194102270), powerIntervalFromScaled (740294228788600251/1000000000000000000:ℚ) (6432478828019,6436684277454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551)⟩,⟨powerIntervalFromScaled (634680562522911193/1000000000000000000:ℚ) (5132054642757,5137128228652), powerIntervalFromScaled (694488538712000251/1000000000000000000:ℚ) (5857021305946,5861664202803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3877446128389,3894569991676), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4285317976579,4302241244676)⟩,⟨powerIntervalFromScaled (582716819410411193/1000000000000000000:ℚ) (4527498130503,4532815515342), powerIntervalFromScaled (647450596060400251/1000000000000000000:ℚ) (5284275312798,5289270373854)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3323920186794,3340992248690), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860)⟩,⟨powerIntervalFromScaled (154447857267425363/250000000000000000:ℚ) (4932924165189,4938090350056), powerIntervalFromScaled (738049924767850551/1000000000000000000:ℚ) (6403885568455,6408114611688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551), powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990)⟩,⟨powerIntervalFromScaled (144608685839175363/250000000000000000:ℚ) (4478765067932,4484097098963), powerIntervalFromScaled (693896049539350551/1000000000000000000:ℚ) (5849691011422,5854338957410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4285317976579,4302241244676), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5166880992040,5182774099483)⟩,⟨powerIntervalFromScaled (128958915951850363/250000000000000000:ℚ) (3785915194641,3791366085358), powerIntervalFromScaled (641910145789350551/1000000000000000000:ℚ) (5218058355117,5223088383922)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (113127535704648207/500000000000000000:ℚ) (1129818686932,1133473825611), powerIntervalFromScaled (356534821438262769/500000000000000000:ℚ) (6088383733265,6092860375853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (113127535704648207/500000000000000000:ℚ) (1129818686932,1133473825611), powerIntervalFromScaled (336841095914462769/500000000000000000:ℚ) (5601365134775,5606175983135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5166880992040,5182774099483), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505)⟩,⟨powerIntervalFromScaled (55197092903948207/500000000000000000:ℚ) (394207424258,396100051434), powerIntervalFromScaled (305500950398112769/500000000000000000:ℚ) (4853582876885,4858782667171)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15463884736634,15495417078093)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4218517078093/10000000000000:ℚ) (2818388415604,2823680391512)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747), powerIntervalFromScaled (527096249/401523000:ℚ) (17902106067084,17950887324117)⟩,⟨powerIntervalFromScaled (10428843740424341/62500000000000000:ℚ) (722721813575,725539941608), powerIntervalFromScaled (610150675858950551/1000000000000000000:ℚ) (4843664544047,4848868400897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16672281973936,16712153148517)⟩,⟨powerIntervalFromScaled (5855408401830591/62500000000000000:ℚ) (309850705441,311449392281), powerIntervalFromScaled (486277258298950551/1000000000000000000:ℚ) (3471906753314,3477351493225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15463884736634,15495417078093), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18962646548966,19019432019668)⟩,⟨powerIntervalFromScaled (17528994450880591/62500000000000000:ℚ) (1548372958112,1552657210278), powerIntervalFromScaled (717005145414050551/1000000000000000000:ℚ) (6137751702140,6142191167689)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17902106067084,17950887324117), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506)⟩,⟨powerIntervalFromScaled (203335268821686957/500000000000000000:ℚ) (2670827537462,2676055603964), powerIntervalFromScaled (233440159887911227/250000000000000000:ℚ) (9043300204520,9044647368362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16672281973936,16712153148517), powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102)⟩,⟨powerIntervalFromScaled (141844064164286957/500000000000000000:ℚ) (1574560897396,1578878384813), powerIntervalFromScaled (187609367777811227/250000000000000000:ℚ) (6562212113504,6566308162446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18962646548966,19019432019668), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22843701178604,22932053658310)⟩,⟨powerIntervalFromScaled (256362292915786957/500000000000000000:ℚ) (3752459256381,3757911386613), powerIntervalFromScaled (257157505208011227/250000000000000000:ℚ) (10422241839850,10422881279975)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24065167368412,24164125214929)⟩,⟨powerIntervalFromScaled (733412604413676459/1000000000000000000:ℚ) (6344933092167,6349210182829), powerIntervalFromScaled (517319868973809753/500000000000000000:ℚ) (10511575914167,10512353934072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102), powerIntervalFromScaled (296642737/205579776:ℚ) (21918060854138,21998580684659)⟩,⟨powerIntervalFromScaled (551573114464376459/1000000000000000000:ℚ) (4176926844031,4182331754167), powerIntervalFromScaled (409042642460309753/500000000000000000:ℚ) (7448181554689,7451432667425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22843701178604,22932053658310), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24929067398542,25035703427490)⟩,⟨powerIntervalFromScaled (827486098482476459/1000000000000000000:ℚ) (7574101662425,7577219570673), powerIntervalFromScaled (560898779601859753/500000000000000000:ℚ) (11833971879410,11836928358948)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24065167368412,24164125214929), powerIntervalFromScaled (252516587/160609200:ℚ) (26336115168935,26455556876100)⟩,⟨powerIntervalFromScaled (866375161815388077/1000000000000000000:ℚ) (8102082178879,8104608415726), powerIntervalFromScaled (1190560294138796429/1000000000000000000:ℚ) (12911734916896,12916630686957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21918060854138,21998580684659), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539)⟩,⟨powerIntervalFromScaled (651664510387988077/1000000000000000000:ℚ) (5334815812922,5339783357169), powerIntervalFromScaled (938410417882696429/1000000000000000000:ℚ) (9109452368511,9110711026586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24929067398542,25035703427490), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27111739180454,27238392755253)⟩,⟨powerIntervalFromScaled (952765164828388077/1000000000000000000:ℚ) (9314642327540,9315621961633), powerIntervalFromScaled (1268843882054096429/1000000000000000000:ℚ) (14174411038469,14181748330340)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26336115168935,26455556876100), powerIntervalFromScaled (10309053917/6424368000:ℚ) (27512571091162,27642992872204)⟩,⟨powerIntervalFromScaled (524038474219285397/500000000000000000:ℚ) (10712192393492,10713285717045), powerIntervalFromScaled (1226091701097156177/1000000000000000000:ℚ) (13480202596457,13486175864046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24828854304392,24934592326354)⟩,⟨powerIntervalFromScaled (399087869675085397/500000000000000000:ℚ) (7183732787822,7187253327668), powerIntervalFromScaled (955251646512156177/1000000000000000000:ℚ) (9350332287638,9351262702539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27111739180454,27238392755253), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28239732816779,28377060662068)⟩,⟨powerIntervalFromScaled (562819674795235397/500000000000000000:ℚ) (11893396626323,11896456349511), powerIntervalFromScaled (1299498480083556177/1000000000000000000:ℚ) (14678941557965,14687302046413)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (27512571091162,27642992872204), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28716453234344,28858356713285)⟩,⟨powerIntervalFromScaled (139724602648146327/125000000000000000:ℚ) (11772189067239,11775038676475), powerIntervalFromScaled (325556387496213739/250000000000000000:ℚ) (14724095861703,14732549193945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24828854304392,24934592326354), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869)⟩,⟨powerIntervalFromScaled (106178142813521327/125000000000000000:ℚ) (7870566723513,7873358874323), powerIntervalFromScaled (253024320810813739/250000000000000000:ℚ) (10177736826666,10178002824908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28239732816779,28377060662068), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29392252407568,29540706147055)⟩,⟨powerIntervalFromScaled (148814124218358827/125000000000000000:ℚ) (12910983352795,12915877722579), powerIntervalFromScaled (342615123340463739/250000000000000000:ℚ) (15868116024521,15878988659140)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28716453234344,28858356713285), powerIntervalFromScaled (10725834791/6424368000:ℚ) (29947838552898,30101732366879)⟩,⟨powerIntervalFromScaled (1187710035848114197/1000000000000000000:ℚ) (12866471477447,12871283030989), powerIntervalFromScaled (275720898187992027/200000000000000000:ℚ) (16006462377854,16017636071494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26877104174939,27001564898346)⟩,⟨powerIntervalFromScaled (900281629196314197/1000000000000000000:ℚ) (8571560167644,8573517405188), powerIntervalFromScaled (213717548817332027/200000000000000000:ℚ) (11020727818994,11022316918699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29392252407568,29540706147055), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30569362222031,30729399344592)⟩,⟨powerIntervalFromScaled (1255289953170514197/1000000000000000000:ℚ) (13953126108216,13960022997199), powerIntervalFromScaled (288274237742252027/200000000000000000:ℚ) (17085396550705,17098977980259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (29947838552898,30101732366879), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31206802700776,31373202397908)⟩,⟨powerIntervalFromScaled (251561673814953547/200000000000000000:ℚ) (13994158754074,14001136915023), powerIntervalFromScaled (1455218876168243001/1000000000000000000:ℚ) (17326423810661,17340557190675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26877104174939,27001564898346), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420)⟩,⟨powerIntervalFromScaled (190146986255773547/200000000000000000:ℚ) (9285533425147,9286553052911), powerIntervalFromScaled (1124711191119443001/1000000000000000000:ℚ) (11879031231647,11882065956095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30569362222031,30729399344592), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31771125513752,31943209293534)⟩,⟨powerIntervalFromScaled (263992147197613547/200000000000000000:ℚ) (15018823113807,15027887476362), powerIntervalFromScaled (1512219565730843001/1000000000000000000:ℚ) (18329754356524,18346238164738)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31206802700776,31373202397908), powerIntervalFromScaled (22076840893/12848736000:ℚ) (31846650133502,32019498235335)⟩,⟨powerIntervalFromScaled (271243584295922991/200000000000000000:ℚ) (15627088578406,15637440999882), powerIntervalFromScaled (29334492471912657/20000000000000000:ℚ) (17527501664286,17542099328362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28470165873054,28609700747791)⟩,⟨powerIntervalFromScaled (205781829067542991/200000000000000000:ℚ) (10426385645864,10427031488996), powerIntervalFromScaled (22514897496824657/20000000000000000:ℚ) (11895030222057,11898092789670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31771125513752,31943209293534), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32381271711043,32559554333904)⟩,⟨powerIntervalFromScaled (282530040555442991/200000000000000000:ℚ) (16588922867874,16601383389656), powerIntervalFromScaled (30414604669050657/20000000000000000:ℚ) (18481091312616,18497936847579)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (22076840893/12848736000:ℚ) (31846650133502,32019498235335), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32493420078090,32672848018694)⟩,⟨powerIntervalFromScaled (1392068795568216793/1000000000000000000:ℚ) (16236021884181,16247699042962), powerIntervalFromScaled (752260383225485851/500000000000000000:ℚ) (18193194856004,18209353852953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28470165873054,28609700747791), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237)⟩,⟨powerIntervalFromScaled (1054420369523416793/1000000000000000000:ℚ) (10807316596642,10808561381888), powerIntervalFromScaled (576458768602635851/500000000000000000:ℚ) (12318040149144,12321850354424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32381271711043,32559554333904), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32997604554774,33182203973782)⟩,⟨powerIntervalFromScaled (1445530953322316793/1000000000000000000:ℚ) (17157687064038,17171433510730), powerIntervalFromScaled (777728180979885851/500000000000000000:ℚ) (19102668197096,19121018596949)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32493420078090,32672848018694), powerIntervalFromScaled (22493621767/12848736000:ℚ) (33147121645875,33333261695944)⟩,⟨powerIntervalFromScaled (713981540681800657/500000000000000000:ℚ) (16853044403353,16866098533649), powerIntervalFromScaled (1542369315520358931/1000000000000000000:ℚ) (18867651857571,18885429682690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29559392669020,29709477809018)⟩,⟨powerIntervalFromScaled (539913347363450657/500000000000000000:ℚ) (11190965984590,11192834152807), powerIntervalFromScaled (1179990926827758931/1000000000000000000:ℚ) (12744142136018,12748727271754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32997604554774,33182203973782), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33620131680894,33811166550889)⟩,⟨powerIntervalFromScaled (739190764516000657/500000000000000000:ℚ) (17731970735124,17747044030577), powerIntervalFromScaled (1590159801014858931/1000000000000000000:ℚ) (19730321041851,19750221538232)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (33147121645875,33333261695944), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33807763875209,34000749136284)⟩,⟨powerIntervalFromScaled (731949944290175307/500000000000000000:ℚ) (17478067565682,17492550768092), powerIntervalFromScaled (1580269272768041759/1000000000000000000:ℚ) (19550783359820,19570237382989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29559392669020,29709477809018), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971)⟩,⟨powerIntervalFromScaled (552563495447425307/500000000000000000:ℚ) (11577209714698,11579725225513), powerIntervalFromScaled (1206963785936741759/1000000000000000000:ℚ) (13173208337519,13178595191861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33620131680894,33811166550889), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34248860667960,34446450341013)⟩,⟨powerIntervalFromScaled (755600446041125307/500000000000000000:ℚ) (18311666758047,18328107457147), powerIntervalFromScaled (1624839393240941759/1000000000000000000:ℚ) (20363939919202,20385435366601)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33807763875209,34000749136284), powerIntervalFromScaled (22910402641/12848736000:ℚ) (34475355732718,34675320131497)⟩,⟨powerIntervalFromScaled (1499878349763466057/1000000000000000000:ℚ) (18111005596588,18126969837682), powerIntervalFromScaled (1618219665883236307/1000000000000000000:ℚ) (20242502761903,20263690226901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30670430542644,30831472321379)⟩,⟨powerIntervalFromScaled (1130320153056866057/1000000000000000000:ℚ) (11965926782194,11969113115868), powerIntervalFromScaled (1233834884871436307/1000000000000000000:ℚ) (13605113912729,13611328770799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34248860667960,34446450341013), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34883799038066,35088063558991)⟩,⟨powerIntervalFromScaled (1543988029038566057/1000000000000000000:ℚ) (18896670529339,18914518818714), powerIntervalFromScaled (1659494008632636307/1000000000000000000:ℚ) (21003417374441,21026552250561)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (34475355732718,34675320131497), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35149906114514,35356984397261)⟩,⟨powerIntervalFromScaled (383974404836057193/250000000000000000:ℚ) (18751775354104,18769272466103), powerIntervalFromScaled (103513721700407273/62500000000000000:ℚ) (20942726018138,20965704042059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30670430542644,30831472321379), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824)⟩,⟨powerIntervalFromScaled (288851275084207193/250000000000000000:ℚ) (12356999109075,12360879268481), powerIntervalFromScaled (78787688810176023/62500000000000000:ℚ) (14039736871711,14046805517311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34883799038066,35088063558991), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35524954257742,35736014359687)⟩,⟨powerIntervalFromScaled (394185487469757193/250000000000000000:ℚ) (19486879838463,19506175537252), powerIntervalFromScaled (105882658965569773/62500000000000000:ℚ) (21648648304864,21673466711056)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35149906114514,35356984397261), powerIntervalFromScaled (4665436703/2569747200:ℚ) (35831423847393,36045751574421)⟩,⟨powerIntervalFromScaled (1571956872750312799/1000000000000000000:ℚ) (19400296179061,19419377859590), powerIntervalFromScaled (847133996359192407/500000000000000000:ℚ) (21651371496924,21676197069664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31803332208502,31975741822016)⟩,⟨powerIntervalFromScaled (1180380775021212799/1000000000000000000:ℚ) (12750311393884,12754907906573), powerIntervalFromScaled (643633508738942407/500000000000000000:ℚ) (14476957934253,14484905651679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35524954257742,35736014359687), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36172333738834,36390310838929)⟩,⟨powerIntervalFromScaled (1609461687073112799/1000000000000000000:ℚ) (20082194750427,20102977311097), powerIntervalFromScaled (864361959584592407/500000000000000000:ℚ) (22299529847433,22326075509187)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (35831423847393,36045751574421), powerIntervalFromScaled (367743343/200761500:ℚ) (36519917689982,36741631230236)⟩,⟨powerIntervalFromScaled (201006913195810593/125000000000000000:ℚ) (20056489757136,20077207569050), powerIntervalFromScaled (433091025271475489/250000000000000000:ℚ) (22368359850523,22395089834350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31803332208502,31975741822016), powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607)⟩,⟨powerIntervalFromScaled (150655767709673093/125000000000000000:ℚ) (13145750973332,13151085893689), powerIntervalFromScaled (328456430655750489/250000000000000000:ℚ) (14916660399443,14925511975379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36172333738834,36390310838929), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36825944839364,37050961034436)⟩,⟨powerIntervalFromScaled (205268286838823093/125000000000000000:ℚ) (20682517496790,20704826006009), powerIntervalFromScaled (440824270376475489/250000000000000000:ℚ) (22955961274308,22984277541808)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36519917689982,36741631230236), powerIntervalFromScaled (23743964389/12848736000:ℚ) (37215396333878,37444632859590)⟩,⟨powerIntervalFromScaled (164419213274027287/100000000000000000:ℚ) (20720279991564,20742685362834), powerIntervalFromScaled (885253496381161971/500000000000000000:ℚ) (23093613894649,23122305023833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32958149611767,33142343017977)⟩,⟨powerIntervalFromScaled (123000018631997287/100000000000000000:ℚ) (13543207694590,13549302606054), powerIntervalFromScaled (670139004300511971/500000000000000000:ℚ) (15358730024981,15368509750469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36825944839364,37050961034436), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37485794864368,37717972926719)⟩,⟨powerIntervalFromScaled (167479484767847287/100000000000000000:ℚ) (21287752374330,21311625553880), powerIntervalFromScaled (898920499737611971/500000000000000000:ℚ) (23617843895535,23647973744262)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (37215396333878,37444632859590), powerIntervalFromScaled (9539263843/5139494400:ℚ) (37565757654381,37798807361996)⟩,⟨powerIntervalFromScaled (424284000066601047/250000000000000000:ℚ) (21705090330206,21730057377353), powerIntervalFromScaled (886549978359126601/500000000000000000:ℚ) (23143182954262,23172009371360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32958149611767,33142343017977), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33250284312564,33437489212768)⟩,⟨powerIntervalFromScaled (317852832013826047/250000000000000000:ℚ) (14216452178967,14223873724355), powerIntervalFromScaled (668484070897726601/500000000000000000:ℚ) (15303191617279,15312853686513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37485794864368,37717972926719), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37818061742085,38053866987634)⟩,⟨powerIntervalFromScaled (431043963328851047/250000000000000000:ℚ) (22213627905412,22239943971010), powerIntervalFromScaled (899302959641026601/500000000000000000:ℚ) (23632567696370,23662738205453)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (9539263843/5139494400:ℚ) (37565757654381,37798807361996), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37917868404740,38154765886171)⟩,⟨powerIntervalFromScaled (107212669992668429/62500000000000000:ℚ) (22048222355125,22074097723034), powerIntervalFromScaled (1792032804996182663/1000000000000000000:ℚ) (23506138124994,23535959939202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33250284312564,33437489212768), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009)⟩,⟨powerIntervalFromScaled (80240961606312179/62500000000000000:ℚ) (14420778801553,14428612454175), powerIntervalFromScaled (1349959766579982663/1000000000000000000:ℚ) (15521552655533,15531679032009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37818061742085,38053866987634), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38151891066716,38391354439956)⟩,⟨powerIntervalFromScaled (108789570540818429/62500000000000000:ℚ) (22524963874031,22552114405076), powerIntervalFromScaled (1815691660374682663/1000000000000000000:ℚ) (23962205919318,23993290294227)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37917868404740,38154765886171), powerIntervalFromScaled (48113100089/25697472000:ℚ) (38271729653037,38512509599142)⟩,⟨powerIntervalFromScaled (1733678766285476539/1000000000000000000:ℚ) (22393234608013,22420031282301), powerIntervalFromScaled (1810976705276607253/1000000000000000000:ℚ) (23871094695601,23901925801606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33838675694063,34031982748450)⟩,⟨powerIntervalFromScaled (1296271200142576539/1000000000000000000:ℚ) (14625561789470,14633812787746), powerIntervalFromScaled (1362924020207407253/1000000000000000000:ℚ) (15740430172030,15751026537129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38151891066716,38391354439956), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38487283736847,38730436265546)⟩,⟨powerIntervalFromScaled (1757081032483076539/1000000000000000000:ℚ) (22837493534109,22865488167815), powerIntervalFromScaled (1832769371917007253/1000000000000000000:ℚ) (24293134136204,24325142738726)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (38271729653037,38512509599142), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38627342463364,38872039663626)⟩,⟨powerIntervalFromScaled (875982023568082757/500000000000000000:ℚ) (22740118296128,22767849245362), powerIntervalFromScaled (1829931556196642337/1000000000000000000:ℚ) (24238043782809,24269898059363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33838675694063,34031982748450), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842)⟩,⟨powerIntervalFromScaled (654329325619382757/500000000000000000:ℚ) (14830788172787,14839461696559), powerIntervalFromScaled (1375860771018242337/1000000000000000000:ℚ) (15959810791887,15970882766396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38487283736847,38730436265546), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38824240647906,39071113442852)⟩,⟨powerIntervalFromScaled (886759727758582757/500000000000000000:ℚ) (23151205580854,23180053908814), powerIntervalFromScaled (1849838934119242337/1000000000000000000:ℚ) (24625340762498,24658283908204)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38627342463364,38872039663626), powerIntervalFromScaled (48529880963/25697472000:ℚ) (38984707895859,39233357238070)⟩,⟨powerIntervalFromScaled (1770258471155619567/1000000000000000000:ℚ) (23088864739877,23117542915584), powerIntervalFromScaled (1848897257555656797/1000000000000000000:ℚ) (24606976615235,24639867925136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34432568301919,34632083548957)⟩,⟨powerIntervalFromScaled (1321017620028619567/1000000000000000000:ℚ) (15036445112852,15045546283534), powerIntervalFromScaled (1388769888644356797/1000000000000000000:ℚ) (16179681270506,16191234414759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38824240647906,39071113442852), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39162762692183,39413386946931)⟩,⟨powerIntervalFromScaled (1789948289609819567/1000000000000000000:ℚ) (23466088818150,23495800386407), powerIntervalFromScaled (1866900228441756797/1000000000000000000:ℚ) (24958814321697,24992702279980)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (38984707895859,39233357238070), powerIntervalFromScaled (243691357/128487360:ℚ) (39343827006731,39596463476680)⟩,⟨powerIntervalFromScaled (894280974052648461/500000000000000000:ℚ) (23439465370049,23469103706713), powerIntervalFromScaled (1867873710292800007/1000000000000000000:ℚ) (24977884530639,25011826720724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34432568301919,34632083548957), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612)⟩,⟨powerIntervalFromScaled (666673994355648461/500000000000000000:ℚ) (15242519899491,15252053780226), powerIntervalFromScaled (1401651243986000007/1000000000000000000:ℚ) (16400028490834,16412068304845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39162762692183,39413386946931), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39502850758852,39757257749479)⟩,⟨powerIntervalFromScaled (903183713868848461/500000000000000000:ℚ) (23782132156260,23812716465368), powerIntervalFromScaled (1883953137572700007/1000000000000000000:ℚ) (25293543443062,25328386437190)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39343827006731,39596463476680), powerIntervalFromScaled (48946661837/25697472000:ℚ) (39704700848301,39961359529459)⟩,⟨powerIntervalFromScaled (903437194383206533/500000000000000000:ℚ) (23791911725077,23822523140152), powerIntervalFromScaled (23585760205829137/12500000000000000:ℚ) (25350758973304,25385765874440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35031968401350,35237798456689)⟩,⟨powerIntervalFromScaled (672824820312556533/500000000000000000:ℚ) (15448999948285,15458971544096), powerIntervalFromScaled (17681308864866637/12500000000000000:ℚ) (16620839460706,16633371384314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39502850758852,39757257749479), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39844505733999,40102726818852)⟩,⟨powerIntervalFromScaled (911388381989256533/500000000000000000:ℚ) (24099324609568,24130791114662), powerIntervalFromScaled (23762469317570387/12500000000000000:ℚ) (25629516859414,25665325066578)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (39704700848301,39961359529459), powerIntervalFromScaled (24577526137/12848736000:ℚ) (40067330469023,40328046542236)⟩,⟨powerIntervalFromScaled (1825195704923291253/1000000000000000000:ℚ) (24146195448484,24177792842400), powerIntervalFromScaled (1905858479232724009/1000000000000000000:ℚ) (25725591491488,25761676918562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35031968401350,35237798456689), powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163)⟩,⟨powerIntervalFromScaled (1357922460228191253/1000000000000000000:ℚ) (15655872797955,15666287055906), powerIntervalFromScaled (1427330157625424009/1000000000000000000:ℚ) (16842101310305,16855130723310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39844505733999,40102726818852), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40187728500640,40449795120093)⟩,⟨powerIntervalFromScaled (1839176193493091253/1000000000000000000:ℚ) (24417655294447,24450013405306), powerIntervalFromScaled (1918033337018424009/1000000000000000000:ℚ) (25966723405024,26003506956384)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (40067330469023,40328046542236), powerIntervalFromScaled (49363442711/25697472000:ℚ) (40431716913523,40696525656702)⟩,⟨powerIntervalFromScaled (1843525809343472549/1000000000000000000:ℚ) (24502308286337,24534904542505), powerIntervalFromScaled (962433301413575611/500000000000000000:ℚ) (26102373734976,26139551486893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35636882214095,35849134267114)⟩,⟨powerIntervalFromScaled (1370166333079172549/1000000000000000000:ℚ) (15863126107832,15873987917178), powerIntervalFromScaled (720063731934175611/500000000000000000:ℚ) (17063801289669,17077333511978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40187728500640,40449795120093), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40532519938749,40798463614956)⟩,⟨powerIntervalFromScaled (1855565612505172549/1000000000000000000:ℚ) (24737113427144,24770372508261), powerIntervalFromScaled (967530199326275611/500000000000000000:ℚ) (26305152013547,26342920994288)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (40431716913523,40696525656702), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40797861222622,41066798010442)⟩,⟨powerIntervalFromScaled (58183269242527073/31250000000000000:ℚ) (24860242084833,24893850069658), powerIntervalFromScaled (77755403701751611/40000000000000000:ℚ) (26481097452708,26519381312378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35636882214095,35849134267114), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758)⟩,⟨powerIntervalFromScaled (43199410806814573/31250000000000000:ℚ) (16070747655402,16082061847752), powerIntervalFromScaled (58115860147015611/40000000000000000:ℚ) (17285926766319,17299967058086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40532519938749,40798463614956), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40878880925276,41148733261933)⟩,⟨powerIntervalFromScaled (58498278696358323/31250000000000000:ℚ) (25057688321759,25091857692409), powerIntervalFromScaled (78083144707715611/40000000000000000:ℚ) (26644791716040,26683556165419)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40797861222622,41066798010442), powerIntervalFromScaled (9956044717/5139494400:ℚ) (41165764433371,41438864736964)⟩,⟨powerIntervalFromScaled (188021203885797743/100000000000000000:ℚ) (25219988787951,25254621350838), powerIntervalFromScaled (196291385471639619/100000000000000000:ℚ) (26861754490474,26901158224811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36247315919062,36466097729460)⟩,⟨powerIntervalFromScaled (139456678614827743/100000000000000000:ℚ) (16278725333948,16290496683424), powerIntervalFromScaled (146563715396599619/100000000000000000:ℚ) (17508465222929,17523018784699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40878880925276,41148733261933), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41226812334173,41500605016273)⟩,⟨powerIntervalFromScaled (188831400912337743/100000000000000000:ℚ) (25379369388273,25414458322582), powerIntervalFromScaled (196908788264729619/100000000000000000:ℚ) (26985631639008,27025401550407)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (41165764433371,41438864736964), powerIntervalFromScaled (24994307011/12848736000:ℚ) (41535427579078,41812726965734)⟩,⟨powerIntervalFromScaled (1898567994249333199/1000000000000000000:ℚ) (25581540435184,25617210408554), powerIntervalFromScaled (990976398350243997/500000000000000000:ℚ) (27244336788711,27284874148628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36247315919062,36466097729460), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763)⟩,⟨powerIntervalFromScaled (1406723142818433199/1000000000000000000:ℚ) (16487047150260,16499280373651), powerIntervalFromScaled (739174646401693997/500000000000000000:ℚ) (17731404255104,17746476227962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41226812334173,41500605016273), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41576315036412,41854079830009)⟩,⟨powerIntervalFromScaled (1904672784329533199/1000000000000000000:ℚ) (25702146130649,25738163857660), powerIntervalFromScaled (993044041563993997/500000000000000000:ℚ) (27327661002545,27368446323524)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (41535427579078,41812726965734), powerIntervalFromScaled (50197004459/25697472000:ℚ) (41906851689338,42188385822207)⟩,⟨powerIntervalFromScaled (383386479692957459/200000000000000000:ℚ) (25944889159350,25981609358643), powerIntervalFromScaled (2001001826854797071/1000000000000000000:ℚ) (27628836380348,27670521100754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763), powerIntervalFromScaled (296642737/161239040:ℚ) (36863275652960,37088695547399)⟩,⟨powerIntervalFromScaled (283770021121017459/200000000000000000:ℚ) (16695701222417,16708400979345), powerIntervalFromScaled (1491032799373997071/1000000000000000000:ℚ) (17954731569198,17970327034912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41576315036412,41854079830009), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41927389900013,42209158651980)⟩,⟨powerIntervalFromScaled (384204228839637459/200000000000000000:ℚ) (26026008144967,26062963848713), powerIntervalFromScaled (2003079109832097071/1000000000000000000:ℚ) (27670869118503,27712679750852)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (41906851689338,42188385822207), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42280037790059,42565842427857)⟩,⟨powerIntervalFromScaled (967652584466787231/500000000000000000:ℚ) (26310027184465,26347810408159), powerIntervalFromScaled (1010030427261984371/500000000000000000:ℚ) (28015245388735,28058091188532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36863275652960,37088695547399), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (715473782647887231/500000000000000000:ℚ) (16904675777655,16917846670733), powerIntervalFromScaled (751843776985034371/500000000000000000:ℚ) (18178434980231,18194558961401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41927389900013,42209158651980), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42280037790059,42565842427857)⟩,⟨powerIntervalFromScaled (968679495000537231/500000000000000000:ℚ) (26350945117647,26388847937220), powerIntervalFromScaled (1010030427261984371/500000000000000000:ℚ) (28015245388735,28058091188532)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T2Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T2Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (739617643/2141456000:ℚ) (1017046781537,1027916763627)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10213633125044657/20000000000000000:ℚ) (3730541488003,3735994190977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (486875320581,493767833773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1017046781537,1027916763627), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1890544135915,1905248082234)⟩,⟨powerIntervalFromScaled (65575941112313547/200000000000000000:ℚ) (1947210567998,1951935593928), powerIntervalFromScaled (615467735723056177/1000000000000000000:ℚ) (4905723773036,4910901693165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377), powerIntervalFromScaled (296642737/856582400:ℚ) (1022936867857,1033842033751)⟩,⟨powerIntervalFromScaled (83004062081973547/200000000000000000:ℚ) (2751674663079,2756939199923), powerIntervalFromScaled (674391247155456177/1000000000000000000:ℚ) (5610017634230,5614823076454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (486875320581,493767833773), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1164163471082,1175866693242)⟩,⟨powerIntervalFromScaled (80163568892153547/200000000000000000:ℚ) (2614618234084,2619818813436), powerIntervalFromScaled (668484881818656177/1000000000000000000:ℚ) (5538073151321,5542922941237)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1890544135915,1905248082234), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2436541723295,2452596291658)⟩,⟨powerIntervalFromScaled (469978795808388077/1000000000000000000:ℚ) (3302507466536,3307931643825), powerIntervalFromScaled (611330192937296429/1000000000000000000:ℚ) (4857409809024,4862608022223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1022936867857,1033842033751), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1424900139818,1437872293937)⟩,⟨powerIntervalFromScaled (571451195580488077/1000000000000000000:ℚ) (4399648681357,4405002813926), powerIntervalFromScaled (698090919743096429/1000000000000000000:ℚ) (5901652939158,5906264801157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1164163471082,1175866693242), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1621621768497,1635400848852)⟩,⟨powerIntervalFromScaled (551698340088988077/1000000000000000000:ℚ) (4178318352638,4183722999176), powerIntervalFromScaled (683968259420596429/1000000000000000000:ℚ) (5727300134185,5732030361327)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2436541723295,2452596291658), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046)⟩,⟨powerIntervalFromScaled (491089108217476459/1000000000000000000:ℚ) (3522432554571,3527881029119), powerIntervalFromScaled (314976522062609753/500000000000000000:ℚ) (5076062421961,5081163220813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1424900139818,1437872293937), powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765)⟩,⟨powerIntervalFromScaled (607148353045576459/1000000000000000000:ℚ) (4808733610054,4813951548889), powerIntervalFromScaled (365558601236459753/500000000000000000:ℚ) (6315816843141,6320117365510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1621621768497,1635400848852), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353)⟩,⟨powerIntervalFromScaled (580861859786776459/1000000000000000000:ℚ) (4506366755977,4511690587498), powerIntervalFromScaled (355722519802509753/500000000000000000:ℚ) (6068041345477,6072533134999)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3395849029080,3412950659749)⟩,⟨powerIntervalFromScaled (265272432480036957/500000000000000000:ℚ) (3945368655482,3950807686709), powerIntervalFromScaled (300404699989188939/500000000000000000:ℚ) (4735247268028,4740493602076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765), powerIntervalFromScaled (296642737/604646400:ℚ) (2163088723802,2178547386316)⟩,⟨powerIntervalFromScaled (326992596151686957/500000000000000000:ℚ) (5362714760930,5367666811498), powerIntervalFromScaled (358325889560088939/500000000000000000:ℚ) (6133313796911,6137756628581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2461724624544,2477826619143)⟩,⟨powerIntervalFromScaled (312028634510336957/500000000000000000:ℚ) (5006508237883,5011641566329), powerIntervalFromScaled (345218844222888939/500000000000000000:ℚ) (5806962451885,5811639558276)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3395849029080,3412950659749), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3753624325767,3770770523679)⟩,⟨powerIntervalFromScaled (527767344292686107/1000000000000000000:ℚ) (3915099060762,3920541089329), powerIntervalFromScaled (597430625033236511/1000000000000000000:ℚ) (4696225270690,4701485998111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2163088723802,2178547386316), powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773)⟩,⟨powerIntervalFromScaled (658643585183286107/1000000000000000000:ℚ) (5418857040706,5423777262536), powerIntervalFromScaled (720706655561036511/1000000000000000000:ℚ) (6184300118043,6188703991412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2461724624544,2477826619143), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2783621453196,2800227932451)⟩,⟨powerIntervalFromScaled (624821603415486107/1000000000000000000:ℚ) (5015508061572,5020637261081), powerIntervalFromScaled (690843065486836511/1000000000000000000:ℚ) (5811965781529,5816639497355)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3753624325767,3770770523679), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4130630712860,4147652282267)⟩,⟨powerIntervalFromScaled (260333750697925717/500000000000000000:ℚ) (3838062945920,3843511032769), powerIntervalFromScaled (589736948847414249/1000000000000000000:ℚ) (4607754562654,4613046138215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097)⟩,⟨powerIntervalFromScaled (329516050906425717/500000000000000000:ℚ) (5423547793642,5428465317040), powerIntervalFromScaled (720505810043014249/1000000000000000000:ℚ) (6181771508551,6186177328718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2783621453196,2800227932451), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3126759881295,3143713271681)⟩,⟨powerIntervalFromScaled (310530701227225717/500000000000000000:ℚ) (4971282425545,4976431684117), powerIntervalFromScaled (686737236104514249/1000000000000000000:ℚ) (5761353455247,5766061174208)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4130630712860,4147652282267), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4526997068516,4543715137333)⟩,⟨powerIntervalFromScaled (63657082123537189/125000000000000000:ℚ) (3715277474012,3720730463249), powerIntervalFromScaled (144435395928761227/250000000000000000:ℚ) (4470892228105,4476226551781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097), powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500)⟩,⟨powerIntervalFromScaled (81894986521449689/125000000000000000:ℚ) (5376854511375,5381798627316), powerIntervalFromScaled (179014977510836227/250000000000000000:ℚ) (6125882840678,6130331298036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3126759881295,3143713271681), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3491312952493,3508442903530)⟩,⟨powerIntervalFromScaled (76597985046074689/125000000000000000:ℚ) (4874367117840,4879558289225), powerIntervalFromScaled (169532166717886227/250000000000000000:ℚ) (5655695044709,5660471620696)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4526997068516,4543715137333), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4942847583738,4959073905390)⟩,⟨powerIntervalFromScaled (30846752938230591/62500000000000000:ℚ) (3548341712933,3553791685166), powerIntervalFromScaled (7018250687153367/12500000000000000:ℚ) (4287243455104,4292625356106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097)⟩,⟨powerIntervalFromScaled (40439887965061841/62500000000000000:ℚ) (5279337476308,5284335187508), powerIntervalFromScaled (8842277044625867/12500000000000000:ℚ) (6017263277490,6021792435147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3491312952493,3508442903530), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3877446128389,3894569991676)⟩,⟨powerIntervalFromScaled (37499902398943091/62500000000000000:ℚ) (4725871969872,4731121805630), powerIntervalFromScaled (8312855832182117/12500000000000000:ℚ) (5496108518453,5500983538275)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4942847583738,4959073905390), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5378302118325,5393839352400)⟩,⟨powerIntervalFromScaled (473557008638011193/1000000000000000000:ℚ) (3339466313582,3344896052739), powerIntervalFromScaled (540910450525500251/1000000000000000000:ℚ) (4058986456310,4064411189653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551)⟩,⟨powerIntervalFromScaled (634680562522911193/1000000000000000000:ℚ) (5132054642757,5137128228652), powerIntervalFromScaled (694488538712000251/1000000000000000000:ℚ) (5857021305946,5861664202803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3877446128389,3894569991676), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4285317976579,4302241244676)⟩,⟨powerIntervalFromScaled (582716819410411193/1000000000000000000:ℚ) (4527498130503,4532815515342), powerIntervalFromScaled (647450596060400251/1000000000000000000:ℚ) (5284275312798,5289270373854)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5378302118325,5393839352400), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144)⟩,⟨powerIntervalFromScaled (100477897335325363/250000000000000000:ℚ) (2625093614771,2630299451365), powerIntervalFromScaled (532611731614750551/1000000000000000000:ℚ) (3967941623126,3973378195102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551), powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990)⟩,⟨powerIntervalFromScaled (144608685839175363/250000000000000000:ℚ) (4478765067932,4484097098963), powerIntervalFromScaled (693896049539350551/1000000000000000000:ℚ) (5849691011422,5854338957410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4285317976579,4302241244676), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5166880992040,5182774099483)⟩,⟨powerIntervalFromScaled (128958915951850363/250000000000000000:ℚ) (3785915194641,3791366085358), powerIntervalFromScaled (641910145789350551/1000000000000000000:ℚ) (5218058355117,5223088383922)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (248420855489962769/500000000000000000:ℚ) (3583140731400,3588592274585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (113127535704648207/500000000000000000:ℚ) (1129818686932,1133473825611), powerIntervalFromScaled (336841095914462769/500000000000000000:ℚ) (5601365134775,5606175983135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5166880992040,5182774099483), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505)⟩,⟨powerIntervalFromScaled (55197092903948207/500000000000000000:ℚ) (394207424258,396100051434), powerIntervalFromScaled (305500950398112769/500000000000000000:ℚ) (4853582876885,4858782667171)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16646192766721,16685879442261)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5408979442261/10000000000000:ℚ) (4058848756107,4064273509656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15463884736634,15495417078093)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4218517078093/10000000000000:ℚ) (2818388415604,2823680391512)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16646192766721,16685879442261), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20055760563649,20121088374988)⟩,⟨powerIntervalFromScaled (24918419638924341/62500000000000000:ℚ) (2594322002106,2599512218234), powerIntervalFromScaled (827170780946050551/1000000000000000000:ℚ) (7569867224674,7572989662941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16672281973936,16712153148517)⟩,⟨powerIntervalFromScaled (5855408401830591/62500000000000000:ℚ) (309850705441,311449392281), powerIntervalFromScaled (486277258298950551/1000000000000000000:ℚ) (3471906753314,3477351493225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15463884736634,15495417078093), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18962646548966,19019432019668)⟩,⟨powerIntervalFromScaled (17528994450880591/62500000000000000:ℚ) (1548372958112,1552657210278), powerIntervalFromScaled (717005145414050551/1000000000000000000:ℚ) (6137751702140,6142191167689)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20055760563649,20121088374988), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21887877161223,21968144641194)⟩,⟨powerIntervalFromScaled (342814392993725717/500000000000000000:ℚ) (5747713840872,5752430611061), powerIntervalFromScaled (233059779780111227/250000000000000000:ℚ) (9021686976926,9023062902471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16672281973936,16712153148517), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18336146868670,18388169166343)⟩,⟨powerIntervalFromScaled (173640463508075717/500000000000000000:ℚ) (2118584807807,2123460351257), powerIntervalFromScaled (143560392908836227/250000000000000000:ℚ) (4431206881871,4436552448991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18962646548966,19019432019668), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20855085865515,20926838709377)⟩,⟨powerIntervalFromScaled (288158692259575717/500000000000000000:ℚ) (4454730162473,4460069128326), powerIntervalFromScaled (207027131484686227/250000000000000000:ℚ) (7582462530072,7585571483544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21887877161223,21968144641194), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23805538752676,23902217405201)⟩,⟨powerIntervalFromScaled (402623823528636957/500000000000000000:ℚ) (7277316616383,7280743430717), powerIntervalFromScaled (1071857268461336511/1000000000000000000:ℚ) (11070166344051,11071836087534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18336146868670,18388169166343), powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102)⟩,⟨powerIntervalFromScaled (225037308900986957/500000000000000000:ℚ) (3099330874311,3104713342428), powerIntervalFromScaled (696648344051436511/1000000000000000000:ℚ) (5883767222394,5888391581531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20855085865515,20926838709377), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22843701178604,22932053658310)⟩,⟨powerIntervalFromScaled (350984258743236957/500000000000000000:ℚ) (5949814772746,5954392584788), powerIntervalFromScaled (974840893772236511/1000000000000000000:ℚ) (9633022823923,9633556329513)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23805538752676,23902217405201), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25809216751735,25923820541017)⟩,⟨powerIntervalFromScaled (923669855889676459/1000000000000000000:ℚ) (8900268571798,8901804645217), powerIntervalFromScaled (605304635278209753/500000000000000000:ℚ) (13231543373216,13237040846947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102), powerIntervalFromScaled (296642737/205579776:ℚ) (21918060854138,21998580684659)⟩,⟨powerIntervalFromScaled (551573114464376459/1000000000000000000:ℚ) (4176926844031,4182331754167), powerIntervalFromScaled (409042642460309753/500000000000000000:ℚ) (7448181554689,7451432667425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22843701178604,22932053658310), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24929067398542,25035703427490)⟩,⟨powerIntervalFromScaled (827486098482476459/1000000000000000000:ℚ) (7574101662425,7577219570673), powerIntervalFromScaled (560898779601859753/500000000000000000:ℚ) (11833971879410,11836928358948)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25809216751735,25923820541017), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26843454991771,26967602026839)⟩,⟨powerIntervalFromScaled (16932150227294859/15625000000000000:ℚ) (11249182554492,11251147042065), powerIntervalFromScaled (1241764809212696429/1000000000000000000:ℚ) (13733416133518,13739880914907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21918060854138,21998580684659), powerIntervalFromScaled (296642737/201548800:ℚ) (22866858057654,22955408784652)⟩,⟨powerIntervalFromScaled (21704438274599093/31250000000000000:ℚ) (5857683181195,5862325621481), powerIntervalFromScaled (840545484993996429/1000000000000000000:ℚ) (7750138312085,7753064818973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24929067398542,25035703427490), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26008206177807,26124631158142)⟩,⟨powerIntervalFromScaled (31113833725861593/31250000000000000:ℚ) (9936130620235,9936224925202), powerIntervalFromScaled (1157467722342996429/1000000000000000000:ℚ) (12389332457584,12393270812906)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26843454991771,26967602026839), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27899367212652,28033451371315)⟩,⟨powerIntervalFromScaled (1144203924151288077/1000000000000000000:ℚ) (12181880415619,12185447576663), powerIntervalFromScaled (261600528366352601/200000000000000000:ℚ) (14819897132216,14828548126636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22866858057654,22955408784652), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539)⟩,⟨powerIntervalFromScaled (746544230739588077/1000000000000000000:ℚ) (6512319573508,6516458148799), powerIntervalFromScaled (179612663210832601/200000000000000000:ℚ) (8540588113543,8542584084222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26008206177807,26124631158142), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27111739180454,27238392755253)⟩,⟨powerIntervalFromScaled (1060679042754888077/1000000000000000000:ℚ) (10901431176132,10902827039851), powerIntervalFromScaled (245699356045112601/200000000000000000:ℚ) (13518961629401,13525009677334)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27899367212652,28033451371315), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28977008192348,29121428337056)⟩,⟨powerIntervalFromScaled (602201076405135397/500000000000000000:ℚ) (13132266073564,13137575519227), powerIntervalFromScaled (1373935247582356177/1000000000000000000:ℚ) (15927096859892,15938097625829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24828854304392,24934592326354)⟩,⟨powerIntervalFromScaled (399087869675085397/500000000000000000:ℚ) (7183732787822,7187253327668), powerIntervalFromScaled (955251646512156177/1000000000000000000:ℚ) (9350332287638,9351262702539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27111739180454,27238392755253), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28239732816779,28377060662068)⟩,⟨powerIntervalFromScaled (562819674795235397/500000000000000000:ℚ) (11893396626323,11896456349511), powerIntervalFromScaled (1299498480083556177/1000000000000000000:ℚ) (14678941557965,14687302046413)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28977008192348,29121428337056), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29523993855679,29673733106566)⟩,⟨powerIntervalFromScaled (5033285281088601/3906250000000000:ℚ) (14497625135934,14505614897170), powerIntervalFromScaled (345940797328238739/250000000000000000:ℚ) (16094292890394,16105658637777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24828854304392,24934592326354), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25332812728520,25443085873183)⟩,⟨powerIntervalFromScaled (6825825337211577/7812500000000000:ℚ) (8202867072281,8205274474951), powerIntervalFromScaled (240174616493663739/250000000000000000:ℚ) (9428665460804,9429487142820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28239732816779,28377060662068), powerIntervalFromScaled (337086078367/205579776000:ℚ) (28812922826824,28955756797773)⟩,⟨powerIntervalFromScaled (37962296700055683/31250000000000000:ℚ) (13298600082934,13304225186912), powerIntervalFromScaled (327991389608413739/250000000000000000:ℚ) (14885727960966,14894515314994)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29523993855679,29673733106566), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30076431873397,30231591785746)⟩,⟨powerIntervalFromScaled (164867387204608827/125000000000000000:ℚ) (15001795022077,15010823846236), powerIntervalFromScaled (1415890391793496409/1000000000000000000:ℚ) (16644700168816,16657285531659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25332812728520,25443085873183), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869)⟩,⟨powerIntervalFromScaled (112477623115121327/125000000000000000:ℚ) (8565125722305,8567091020304), powerIntervalFromScaled (988438617805796409/1000000000000000000:ℚ) (9830820211102,9831068681968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (28812922826824,28955756797773), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29392252407568,29540706147055)⟩,⟨powerIntervalFromScaled (155978999343921327/125000000000000000:ℚ) (13831837947791,13838495656095), powerIntervalFromScaled (1346801827924396409/1000000000000000000:ℚ) (15468384243082,15478397142981)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30076431873397,30231591785746), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30634328862227,30795011596302)⟩,⟨powerIntervalFromScaled (1349265068795588487/1000000000000000000:ℚ) (15509851456610,15519952836117), powerIntervalFromScaled (289586482776452027/200000000000000000:ℚ) (17199464964063,17213306983536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26356930657001,26476564516833)⟩,⟨powerIntervalFromScaled (925838798238488487/1000000000000000000:ℚ) (8930950901427,8932446735667), powerIntervalFromScaled (203217541187072027/200000000000000000:ℚ) (10236582928865,10236938015416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29392252407568,29540706147055), powerIntervalFromScaled (343386752729/205579776000:ℚ) (29977729560096,30131917441588)⟩,⟨powerIntervalFromScaled (1280847122212688487/1000000000000000000:ℚ) (14371299477721,14379032938075), powerIntervalFromScaled (276324599682172027/200000000000000000:ℚ) (16057836098082,16069122040843)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30634328862227,30795011596302), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31197691389990,31363999707182)⟩,⟨powerIntervalFromScaled (1379497598636414197/1000000000000000000:ℚ) (16021657248703,16032864116914), powerIntervalFromScaled (1479887757036036551/1000000000000000000:ℚ) (17758445746779,17773580885031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26356930657001,26476564516833), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26877104174939,27001564898346)⟩,⟨powerIntervalFromScaled (951757778113814197/1000000000000000000:ℚ) (9300195080949,9301194581432), powerIntervalFromScaled (1043644276152436551/1000000000000000000:ℚ) (10645879920804,10646868399966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (29977729560096,30131917441588), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30569362222031,30729399344592)⟩,⟨powerIntervalFromScaled (1313837668423314197/1000000000000000000:ℚ) (14916859110533,14925711099341), powerIntervalFromScaled (1416427720777036551/1000000000000000000:ℚ) (16653955607910,16666561713235)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31197691389990,31363999707182), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31766525976380,31938563235413)⟩,⟨powerIntervalFromScaled (704817686750372017/500000000000000000:ℚ) (16537078368407,16549423101560), powerIntervalFromScaled (1511754959918743001/1000000000000000000:ℚ) (18321504099259,18337968240912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26877104174939,27001564898346), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27402696645684,27532082743543)⟩,⟨powerIntervalFromScaled (488788325997822017/500000000000000000:ℚ) (9672715188050,9673191973082), powerIntervalFromScaled (1071106910731743001/1000000000000000000:ℚ) (11058813963921,11060465160410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30569362222031,30729399344592), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31167158268614,31333160451990)⟩,⟨powerIntervalFromScaled (673401228352422017/500000000000000000:ℚ) (15468394823733,15478407746188), powerIntervalFromScaled (1451214681576443001/1000000000000000000:ℚ) (17256618293698,17270591303721)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31766525976380,31938563235413), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32340839093718,32518709246908)⟩,⟨powerIntervalFromScaled (287935422284593547/200000000000000000:ℚ) (17055983789764,17069498209031), powerIntervalFromScaled (1543532596755066521/1000000000000000000:ℚ) (18888504565089,18906333018851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27402696645684,27532082743543), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420)⟩,⟨powerIntervalFromScaled (200658835670673547/200000000000000000:ℚ) (10048300495747,10048372320596), powerIntervalFromScaled (1098474226806266521/1000000000000000000:ℚ) (11475243370802,11477586099662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31167158268614,31333160451990), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31771125513752,31943209293534)⟩,⟨powerIntervalFromScaled (275948068129273547/200000000000000000:ℚ) (16025787926275,16037003816593), powerIntervalFromScaled (1485982601417666521/1000000000000000000:ℚ) (17865702919584,17881089198727)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32340839093718,32518709246908), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32630052111324,32810877878197)⟩,⟨powerIntervalFromScaled (5933783008078921/4000000000000000:ℚ) (17821034493236,17836316065325), powerIntervalFromScaled (30917251757636657/20000000000000000:ℚ) (18930293424984,18948223441636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420), powerIntervalFromScaled (889928211/548212736:ℚ) (28201260902181,28338221135387)⟩,⟨powerIntervalFromScaled (4170933346334521/4000000000000000:ℚ) (10632268528548,10633235562991), powerIntervalFromScaled (21971938272016657/20000000000000000:ℚ) (11477121187632,11479467086320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31771125513752,31943209293534), powerIntervalFromScaled (9451011543/5482127360:ℚ) (32075425761107,32250594262336)⟩,⟨powerIntervalFromScaled (5705897576092521/4000000000000000:ℚ) (16827308960332,16840304978490), powerIntervalFromScaled (29796684525914657/20000000000000000:ℚ) (17933589517788,17949135247432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32630052111324,32810877878197), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32920637167696,33104444757260)⟩,⟨powerIntervalFromScaled (299708572506882991/200000000000000000:ℚ) (18087384045643,18103292415551), powerIntervalFromScaled (312306296108672889/200000000000000000:ℚ) (19212078210195,19230696637744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (28201260902181,28338221135387), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28470165873054,28609700747791)⟩,⟨powerIntervalFromScaled (211132748324022991/200000000000000000:ℚ) (10825993133707,10827267803154), powerIntervalFromScaled (222411415919292889/200000000000000000:ℚ) (11683730603867,11686428039405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/5482127360:ℚ) (32075425761107,32250594262336), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32381271711043,32559554333904)⟩,⟨powerIntervalFromScaled (288616045502542991/200000000000000000:ℚ) (17115085372022,17128734517153), powerIntervalFromScaled (301408487641552889/200000000000000000:ℚ) (18237887971451,18254153105210)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32920637167696,33104444757260), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33212595058879,33399410753312)⟩,⟨powerIntervalFromScaled (60544616988739411/40000000000000000:ℚ) (18354548472881,18371091417321), powerIntervalFromScaled (788588519956385851/500000000000000000:ℚ) (19494758651260,19514073853405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28470165873054,28609700747791), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28740430695971,28882565305577)⟩,⟨powerIntervalFromScaled (42742731810171411/40000000000000000:ℚ) (11020433943159,11022022564479), powerIntervalFromScaled (562746247569635851/500000000000000000:ℚ) (11891123347706,11894179113203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32381271711043,32559554333904), powerIntervalFromScaled (715126540087/411159552000:ℚ) (32688664323501,32870090556333)⟩,⟨powerIntervalFromScaled (58387155162127411/40000000000000000:ℚ) (17404280711513,17418593451843), powerIntervalFromScaled (762122510107435851/500000000000000000:ℚ) (18543706514191,18560702252309)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33212595058879,33399410753312), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33505926578090,33695776732516)⟩,⟨powerIntervalFromScaled (1528663288105916793/1000000000000000000:ℚ) (18622512355583,18639697582155), powerIntervalFromScaled (1592799101260943433/1000000000000000000:ℚ) (19778318896527,19798339166188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28740430695971,28882565305577), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237)⟩,⟨powerIntervalFromScaled (1081446851815116793/1000000000000000000:ℚ) (11215574998134,11217483827210), powerIntervalFromScaled (1138903000633043433/1000000000000000000:ℚ) (12099283091176,12102703917064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (32688664323501,32870090556333), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32997604554774,33182203973782)⟩,⟨powerIntervalFromScaled (1476270214568116793/1000000000000000000:ℚ) (17694881216627,17709867973796), powerIntervalFromScaled (1541441825387543433/1000000000000000000:ℚ) (18851031126445,18868768622351)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33505926578090,33695776732516), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33800632515742,33993543558011)⟩,⟨powerIntervalFromScaled (308737260787583927/200000000000000000:ℚ) (18891260431008,18909095578345), powerIntervalFromScaled (1608397501727058931/1000000000000000000:ℚ) (20062743250055,20083476809494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29285043257920,29432452923831)⟩,⟨powerIntervalFromScaled (218859853460243927/200000000000000000:ℚ) (11411400545307,11413635777146), powerIntervalFromScaled (1152288438309058931/1000000000000000000:ℚ) (12308193708498,12311986262622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32997604554774,33182203973782), powerIntervalFromScaled (721427214449/411159552000:ℚ) (33308093357541,33495895626505)⟩,⟨powerIntervalFromScaled (298570820321263927/200000000000000000:ℚ) (17986873292590,18002544441691), powerIntervalFromScaled (1558632708576458931/1000000000000000000:ℚ) (19159847954080,19178338314403)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33800632515742,33993543558011), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34096713659468,34292712089931)⟩,⟨powerIntervalFromScaled (779342162564400657/500000000000000000:ℚ) (19160777589590,19179270227506), powerIntervalFromScaled (1623972080280229437/1000000000000000000:ℚ) (20348016168214,20369471169159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29285043257920,29432452923831), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29559392669020,29709477809018)⟩,⟨powerIntervalFromScaled (553562699673300657/500000000000000000:ℚ) (11607895031082,11610462799929), powerIntervalFromScaled (1165648652188929437/1000000000000000000:ℚ) (12517839270584,12522010158297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (33308093357541,33495895626505), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33620131680894,33811166550889)⟩,⟨powerIntervalFromScaled (754715204654350657/500000000000000000:ℚ) (18280243507649,18296609377268), powerIntervalFromScaled (1575817526376029437/1000000000000000000:ℚ) (19470143304125,19489397588715)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34096713659468,34292712089931), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34394170794136,34593283185431)⟩,⟨powerIntervalFromScaled (786828603115914787/500000000000000000:ℚ) (19431048871590,19450206501224), powerIntervalFromScaled (1639522677682741759/1000000000000000000:ℚ) (20634122256417,20656306780184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29559392669020,29709477809018), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29835105276352,29987891289085)⟩,⟨powerIntervalFromScaled (559962553593514787/500000000000000000:ℚ) (11805043096121,11807949475575), powerIntervalFromScaled (1178983488048141759/1000000000000000000:ℚ) (12728204039756,12732759804015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33620131680894,33811166550889), powerIntervalFromScaled (242575962937/137053184000:ℚ) (33933720470365,34128017779480)⟩,⟨powerIntervalFromScaled (762999504187214787/500000000000000000:ℚ) (18574978588832,18592049461095), powerIntervalFromScaled (1592996137087641759/1000000000000000000:ℚ) (19781903640645,19801932862591)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34394170794136,34593283185431), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34693004701876,34895257698707)⟩,⟨powerIntervalFromScaled (794302401703225307/500000000000000000:ℚ) (19702059463868,19721889517838), powerIntervalFromScaled (33100982729078847/20000000000000000:ℚ) (20921046265945,20943968323564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29835105276352,29987891289085), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971)⟩,⟨powerIntervalFromScaled (566349125814025307/500000000000000000:ℚ) (12002829570110,12006080573244), powerIntervalFromScaled (23845855867606847/20000000000000000:ℚ) (12939272464682,12944219586151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (33933720470365,34128017779480), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34248860667960,34446450341013)⟩,⟨powerIntervalFromScaled (771279885514675307/500000000000000000:ℚ) (18871065417893,18888851528508), powerIntervalFromScaled (32203368013690847/20000000000000000:ℚ) (20095115580774,20115930706432)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34693004701876,34895257698707), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34993216162098,35198636481019)⟩,⟨powerIntervalFromScaled (1603526974387271157/1000000000000000000:ℚ) (19973794696779,19994304539331), powerIntervalFromScaled (1670551300835436307/1000000000000000000:ℚ) (21208773090892,21232440623238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30390623389542,30548887646294)⟩,⟨powerIntervalFromScaled (1145444695013971157/1000000000000000000:ℚ) (12201239466749,12204841046235), powerIntervalFromScaled (1205576417362936307/1000000000000000000:ℚ) (13151029175518,13156374072671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34248860667960,34446450341013), powerIntervalFromScaled (734028563173/411159552000:ℚ) (34565553212183,34766465260447)⟩,⟨powerIntervalFromScaled (1559112570995671157/1000000000000000000:ℚ) (19168491027408,19187002565717), powerIntervalFromScaled (1627334178778236307/1000000000000000000:ℚ) (20409765890913,20431377839927)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34993216162098,35198636481019), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35294805951512,35503420380713)⟩,⟨powerIntervalFromScaled (1618423578452366057/1000000000000000000:ℚ) (20246240041149,20267436968309), powerIntervalFromScaled (1686029016757201291/1000000000000000000:ℚ) (21497287765207,21521708643127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30390623389542,30548887646294), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30670430542644,30831472321379)⟩,⟨powerIntervalFromScaled (1158164301196766057/1000000000000000000:ℚ) (12400257978930,12404216027163), powerIntervalFromScaled (1218834210823801291/1000000000000000000:ℚ) (13363458979261,13369208008491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (34565553212183,34766465260447), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34883799038066,35088063558991)⟩,⟨powerIntervalFromScaled (1575657283460866057/1000000000000000000:ℚ) (19467242597000,19486489706026), powerIntervalFromScaled (1644493334585001291/1000000000000000000:ℚ) (20725841483044,20748261128376)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35294805951512,35503420380713), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35597774844148,35809610243243)⟩,⟨powerIntervalFromScaled (1633294476393477441/1000000000000000000:ℚ) (20519381105363,20541272345092), powerIntervalFromScaled (106342633237794773/62500000000000000:ℚ) (21786575459834,21811757484278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30670430542644,30831472321379), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30951604186517,31115449187284)⟩,⟨powerIntervalFromScaled (1170856935506677441/1000000000000000000:ℚ) (12599870474119,12604190823351), powerIntervalFromScaled (77004126638051023/62500000000000000:ℚ) (13576546855272,13582706311001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34883799038066,35088063558991), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35203599077196,35411246254137)⟩,⟨powerIntervalFromScaled (1592193785048877441/1000000000000000000:ℚ) (19767307449714,19787300226214), powerIntervalFromScaled (103852858305882273/62500000000000000:ℚ) (21043329411196,21066567579156)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35597774844148,35809610243243), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35902123611377,36117206911190)⟩,⟨powerIntervalFromScaled (412034882621807193/250000000000000000:ℚ) (20793203632560,20815796344907), powerIntervalFromScaled (85845524759345927/50000000000000000:ℚ) (22076621479943,22102572382100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30951604186517,31115449187284), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824)⟩,⟨powerIntervalFromScaled (295880616181032193/250000000000000000:ℚ) (12800062489945,12804750912411), powerIntervalFromScaled (62263585877515927/50000000000000000:ℚ) (13790277950985,13796854065780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35203599077196,35411246254137), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35524954257742,35736014359687)⟩,⟨powerIntervalFromScaled (402180488448007193/250000000000000000:ℚ) (20068673048537,20089421543053), powerIntervalFromScaled (83939562001830927/50000000000000000:ℚ) (21362216868032,21386284338311)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35902123611377,36117206911190), powerIntervalFromScaled (375062099153/205579776000:ℚ) (36207853021931,36426211224287)⟩,⟨powerIntervalFromScaled (831479302233106687/500000000000000000:ℚ) (21067693497897,21090994775158), powerIntervalFromScaled (866156978852492407/500000000000000000:ℚ) (22367411262256,22394138703685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31518054207843,31687583051598)⟩,⟨powerIntervalFromScaled (598080378525406687/500000000000000000:ℚ) (13000819729922,13005881937980), powerIntervalFromScaled (629225570218042407/500000000000000000:ℚ) (14004637577777,14011636522463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35524954257742,35736014359687), powerIntervalFromScaled (248876637299/137053184000:ℚ) (35847865504483,36062368885781)⟩,⟨powerIntervalFromScaled (812620834551356687/500000000000000000:ℚ) (20371326993011,20392841209926), powerIntervalFromScaled (847964861927192407/500000000000000000:ℚ) (21682491181548,21707398687247)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (36207853021931,36426211224287), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36514963841920,36736624019437)⟩,⟨powerIntervalFromScaled (1677751563492012799/1000000000000000000:ℚ) (21342836705924,21366853572793), powerIntervalFromScaled (873846185861278441/500000000000000000:ℚ) (22658930372456,22686441945223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31518054207843,31687583051598), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31803332208502,31975741822016)⟩,⟨powerIntervalFromScaled (1208771682083212799/1000000000000000000:ℚ) (13202128059376,13207569705640), powerIntervalFromScaled (635802075990228441/500000000000000000:ℚ) (14219611207015,14227039090797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (35847865504483,36062368885781), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36172333738834,36390310838929)⟩,⟨powerIntervalFromScaled (1641752811747212799/1000000000000000000:ℚ) (20675257016003,20697546913596), powerIntervalFromScaled (856530526835878441/500000000000000000:ℚ) (22004139811914,22029898039582)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36514963841920,36736624019437), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36823456834855,37048446130735)⟩,⟨powerIntervalFromScaled (67700730965112097/40000000000000000:ℚ) (21618619388020,21643358801755), powerIntervalFromScaled (440761397783950489/250000000000000000:ℚ) (22951164502672,22979467729488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31803332208502,31975741822016), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32089979946388,32265296327319)⟩,⟨powerIntervalFromScaled (48854204431440097/40000000000000000:ℚ) (13403973501512,13409800178994), powerIntervalFromScaled (321182652698550489/250000000000000000:ℚ) (14435184466223,14443047336807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36172333738834,36390310838929), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36498359878872,36719841222037)⟩,⟨powerIntervalFromScaled (66330210552768097/40000000000000000:ℚ) (20980450980560,21003526471063), powerIntervalFromScaled (432546275066500489/250000000000000000:ℚ) (22327150348393,22353769938066)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36823456834855,37048446130735), powerIntervalFromScaled (23719483763/12848736000:ℚ) (37133332761663,37361678389487)⟩,⟨powerIntervalFromScaled (213407325539085593/125000000000000000:ℚ) (21895027799936,21920496650509), powerIntervalFromScaled (1778373471344977907/1000000000000000000:ℚ) (23244099469053,23273201803410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32089979946388,32265296327319), powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607)⟩,⟨powerIntervalFromScaled (154238864433248093/125000000000000000:ℚ) (13606342233629,13612559475879), powerIntervalFromScaled (1297830376956977907/1000000000000000000:ℚ) (14651343135423,14659646979138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36498359878872,36719841222037), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36825944839364,37050961034436)⟩,⟨powerIntervalFromScaled (209343613589298093/125000000000000000:ℚ) (21286896876889,21310767826547), powerIntervalFromScaled (1747301735839877907/1000000000000000000:ℚ) (22651510506395,22679002051628)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (37133332761663,37361678389487), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37444592380708,37676321624232)⟩,⟨powerIntervalFromScaled (860986211668062401/500000000000000000:ℚ) (22172048319389,22198253429652), powerIntervalFromScaled (896837934613261971/500000000000000000:ℚ) (23537721209406,23567630035717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32667387848064,32848596051863)⟩,⟨powerIntervalFromScaled (623219484873862401/500000000000000000:ℚ) (13809220583495,13815833864743), powerIntervalFromScaled (655451655994811971/500000000000000000:ℚ) (14868073143594,14876823885521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36825944839364,37050961034436), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37155089531789,37383671271910)⟩,⟨powerIntervalFromScaled (845616815553112401/500000000000000000:ℚ) (21594582819445,21619259048572), powerIntervalFromScaled (882205416997161971/500000000000000000:ℚ) (22977208124609,23005582172523)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37444592380708,37676321624232), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37757236447811,37992376660761)⟩,⟨powerIntervalFromScaled (173665960181287287/100000000000000000:ℚ) (22449667443744,22476615569586), powerIntervalFromScaled (90447632155304587/50000000000000000:ℚ) (23832015780918,23862738414658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32667387848064,32848596051863), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32958149611767,33142343017977)⟩,⟨powerIntervalFromScaled (125893914854847287/100000000000000000:ℚ) (14012595025833,14019609761136), powerIntervalFromScaled (66197463941384587/50000000000000000:ℚ) (15085360565274,15094564069371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37155089531789,37383671271910), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37485794864368,37717972926719)⟩,⟨powerIntervalFromScaled (170770931692097287/100000000000000000:ℚ) (21903497044094,21928988327138), powerIntervalFromScaled (89075613485094587/50000000000000000:ℚ) (23304231162243,23333498213558)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37757236447811,37992376660761), powerIntervalFromScaled (383961381263/205579776000:ℚ) (38071265716265,38309844322137)⟩,⟨powerIntervalFromScaled (437830002914926047/250000000000000000:ℚ) (22727871787777,22755569618285), powerIntervalFromScaled (912101826366176601/500000000000000000:ℚ) (24126969357944,24158513045793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32958149611767,33142343017977), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33250284312564,33437489212768)⟩,⟨powerIntervalFromScaled (317852832013826047/250000000000000000:ℚ) (14216452178967,14223873724355), powerIntervalFromScaled (668484070897726601/500000000000000000:ℚ) (15303191617279,15312853686513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37485794864368,37717972926719), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37818061742085,38053866987634)⟩,⟨powerIntervalFromScaled (431043963328851047/250000000000000000:ℚ) (22213627905412,22239943971010), powerIntervalFromScaled (899302959641026601/500000000000000000:ℚ) (23632567696370,23662738205453)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (38071265716265,38309844322137), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38386680936856,38628725428714)⟩,⟨powerIntervalFromScaled (110372095379443429/62500000000000000:ℚ) (23006648081480,23035102239102), powerIntervalFromScaled (1839428759250482663/1000000000000000000:ℚ) (24422568229849,24454940149830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33250284312564,33437489212768), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009)⟩,⟨powerIntervalFromScaled (80240961606312179/62500000000000000:ℚ) (14420778801553,14428612454175), powerIntervalFromScaled (1349959766579982663/1000000000000000000:ℚ) (15521552655533,15531679032009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37818061742085,38053866987634), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38151891066716,38391354439956)⟩,⟨powerIntervalFromScaled (108789570540818429/62500000000000000:ℚ) (22524963874031,22552114405076), powerIntervalFromScaled (1815691660374682663/1000000000000000000:ℚ) (23962205919318,23993290294227)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38386680936856,38628725428714), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38703482857878,38949020798157)⟩,⟨powerIntervalFromScaled (1780560019497076539/1000000000000000000:ℚ) (23285983167958,23315200208665), powerIntervalFromScaled (1854627825178107253/1000000000000000000:ℚ) (24718798798936,24752006060563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33838675694063,34031982748450)⟩,⟨powerIntervalFromScaled (1296271200142576539/1000000000000000000:ℚ) (14625561789470,14633812787746), powerIntervalFromScaled (1362924020207407253/1000000000000000000:ℚ) (15740430172030,15751026537129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38151891066716,38391354439956), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38487283736847,38730436265546)⟩,⟨powerIntervalFromScaled (1757081032483076539/1000000000000000000:ℚ) (22837493534109,22865488167815), powerIntervalFromScaled (1832769371917007253/1000000000000000000:ℚ) (24293134136204,24325142738726)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38703482857878,38949020798157), powerIntervalFromScaled (194205511159/102789888000:ℚ) (39021672225157,39270731245461)⟩,⟨powerIntervalFromScaled (897569683810132757/500000000000000000:ℚ) (23565864001367,23595850414815), powerIntervalFromScaled (1869800714380142337/1000000000000000000:ℚ) (25015647578416,25049697222837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33838675694063,34031982748450), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842)⟩,⟨powerIntervalFromScaled (654329325619382757/500000000000000000:ℚ) (14830788172787,14839461696559), powerIntervalFromScaled (1375860771018242337/1000000000000000000:ℚ) (15959810791887,15970882766396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38487283736847,38730436265546), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38824240647906,39071113442852)⟩,⟨powerIntervalFromScaled (886759727758582757/500000000000000000:ℚ) (23151205580854,23180053908814), powerIntervalFromScaled (1849838934119242337/1000000000000000000:ℚ) (24625340762498,24658283908204)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (39021672225157,39270731245461), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39341249782058,39593857582970)⟩,⟨powerIntervalFromScaled (1809691447334919567/1000000000000000000:ℚ) (23846277644934,23877039854628), powerIntervalFromScaled (1884947292045656797/1000000000000000000:ℚ) (25313101190453,25348000190596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34432568301919,34632083548957)⟩,⟨powerIntervalFromScaled (1321017620028619567/1000000000000000000:ℚ) (15036445112852,15045546283534), powerIntervalFromScaled (1388769888644356797/1000000000000000000:ℚ) (16179681270506,16191234414759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38824240647906,39071113442852), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39162762692183,39413386946931)⟩,⟨powerIntervalFromScaled (1789948289609819567/1000000000000000000:ℚ) (23466088818150,23495800386407), powerIntervalFromScaled (1866900228441756797/1000000000000000000:ℚ) (24958814321697,24992702279980)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39341249782058,39593857582970), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39662216269515,39918400620394)⟩,⟨powerIntervalFromScaled (912108068362598461/500000000000000000:ℚ) (24127211269017,24158755632477), powerIntervalFromScaled (1900067424664200007/1000000000000000000:ℚ) (25611146364254,25646901624969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34432568301919,34632083548957), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612)⟩,⟨powerIntervalFromScaled (666673994355648461/500000000000000000:ℚ) (15242519899491,15252053780226), powerIntervalFromScaled (1401651243986000007/1000000000000000000:ℚ) (16400028490834,16412068304845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39162762692183,39413386946931), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39502850758852,39757257749479)⟩,⟨powerIntervalFromScaled (903183713868848461/500000000000000000:ℚ) (23782132156260,23812716465368), powerIntervalFromScaled (1883953137572700007/1000000000000000000:ℚ) (25293543443062,25328386437190)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39662216269515,39918400620394), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39984572426038,40244361164832)⟩,⟨powerIntervalFromScaled (919356657522406533/500000000000000000:ℚ) (24408652149233,24440984958155), powerIntervalFromScaled (23939512250045387/12500000000000000:ℚ) (25909769934219,25946388292432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35031968401350,35237798456689)⟩,⟨powerIntervalFromScaled (672824820312556533/500000000000000000:ℚ) (15448999948285,15458971544096), powerIntervalFromScaled (17681308864866637/12500000000000000:ℚ) (16620839460706,16633371384314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39502850758852,39757257749479), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39844505733999,40102726818852)⟩,⟨powerIntervalFromScaled (911388381989256533/500000000000000000:ℚ) (24099324609568,24130791114662), powerIntervalFromScaled (23762469317570387/12500000000000000:ℚ) (25629516859414,25665325066578)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39984572426038,40244361164832), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40308318987736,40571740020785)⟩,⟨powerIntervalFromScaled (1853182862696991253/1000000000000000000:ℚ) (24690587664633,24723715145056), powerIntervalFromScaled (1930227827087624009/1000000000000000000:ℚ) (26208958838140,26246447062994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35031968401350,35237798456689), powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163)⟩,⟨powerIntervalFromScaled (1357922460228191253/1000000000000000000:ℚ) (15655872797955,15666287055906), powerIntervalFromScaled (1427330157625424009/1000000000000000000:ℚ) (16842101310305,16855130723310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39844505733999,40102726818852), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40187728500640,40449795120093)⟩,⟨powerIntervalFromScaled (1839176193493091253/1000000000000000000:ℚ) (24417655294447,24450013405306), powerIntervalFromScaled (1918033337018424009/1000000000000000000:ℚ) (25966723405024,26003506956384)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40308318987736,40571740020785), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40633456688329,40900537990177)⟩,⟨powerIntervalFromScaled (1867624661214772549/1000000000000000000:ℚ) (24973005295936,25006933608406), powerIntervalFromScaled (972633918087325611/500000000000000000:ℚ) (26508700115461,26547064908467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35636882214095,35849134267114)⟩,⟨powerIntervalFromScaled (1370166333079172549/1000000000000000000:ℚ) (15863126107832,15873987917178), powerIntervalFromScaled (720063731934175611/500000000000000000:ℚ) (17063801289669,17077333511978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40187728500640,40449795120093), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40532519938749,40798463614956)⟩,⟨powerIntervalFromScaled (1855565612505172549/1000000000000000000:ℚ) (24737113427144,24770372508261), powerIntervalFromScaled (967530199326275611/500000000000000000:ℚ) (26305152013547,26342920994288)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40633456688329,40900537990177), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40959986259171,41230755872371)⟩,⟨powerIntervalFromScaled (58813706038795823/31250000000000000:ℚ) (25255892623795,25290627863532), powerIntervalFromScaled (78411235149467611/40000000000000000:ℚ) (26808980905571,26848228900758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35636882214095,35849134267114), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758)⟩,⟨powerIntervalFromScaled (43199410806814573/31250000000000000:ℚ) (16070747655402,16082061847752), powerIntervalFromScaled (58115860147015611/40000000000000000:ℚ) (17285926766319,17299967058086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40532519938749,40798463614956), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40878880925276,41148733261933)⟩,⟨powerIntervalFromScaled (58498278696358323/31250000000000000:ℚ) (25057688321759,25091857692409), powerIntervalFromScaled (78083144707715611/40000000000000000:ℚ) (26644791716040,26683556165419)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40959986259171,41230755872371), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41287908429261,41562394464190)⟩,⟨powerIntervalFromScaled (189642454251287743/100000000000000000:ℚ) (25539237327144,25574785524209), powerIntervalFromScaled (197526682743899619/100000000000000000:ℚ) (27109788446157,27149926210222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36247315919062,36466097729460)⟩,⟨powerIntervalFromScaled (139456678614827743/100000000000000000:ℚ) (16278725333948,16290496683424), powerIntervalFromScaled (146563715396599619/100000000000000000:ℚ) (17508465222929,17523018784699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40878880925276,41148733261933), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41226812334173,41500605016273)⟩,⟨powerIntervalFromScaled (188831400912337743/100000000000000000:ℚ) (25379369388273,25414458322582), powerIntervalFromScaled (196908788264729619/100000000000000000:ℚ) (26985631639008,27025401550407)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41287908429261,41562394464190), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41617223925262,41895454559932)⟩,⟨powerIntervalFromScaled (1910782393838333199/1000000000000000000:ℚ) (25823027181557,25859394301018), powerIntervalFromScaled (995112778060143997/500000000000000000:ℚ) (27411110071605,27452144104060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36247315919062,36466097729460), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763)⟩,⟨powerIntervalFromScaled (1406723142818433199/1000000000000000000:ℚ) (16487047150260,16499280373651), powerIntervalFromScaled (739174646401693997/500000000000000000:ℚ) (17731404255104,17746476227962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41226812334173,41500605016273), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41576315036412,41854079830009)⟩,⟨powerIntervalFromScaled (1904672784329533199/1000000000000000000:ℚ) (25702146130649,25738163857660), powerIntervalFromScaled (993044041563993997/500000000000000000:ℚ) (27327661002545,27368446323524)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41617223925262,41895454559932), powerIntervalFromScaled (401759945483/205579776000:ℚ) (41947933471516,42229936951388)⟩,⟨powerIntervalFromScaled (385022406616637459/200000000000000000:ℚ) (26107250057673,26144441999770), powerIntervalFromScaled (2005156939772897071/1000000000000000000:ℚ) (27712933211424,27754869944750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763), powerIntervalFromScaled (296642737/161239040:ℚ) (36863275652960,37088695547399)⟩,⟨powerIntervalFromScaled (283770021121017459/200000000000000000:ℚ) (16695701222417,16708400979345), powerIntervalFromScaled (1491032799373997071/1000000000000000000:ℚ) (17954731569198,17970327034912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41576315036412,41854079830009), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41927389900013,42209158651980)⟩,⟨powerIntervalFromScaled (384204228839637459/200000000000000000:ℚ) (26026008144967,26062963848713), powerIntervalFromScaled (2003079109832097071/1000000000000000000:ℚ) (27670869118503,27712679750852)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (41947933471516,42229936951388), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42280037790059,42565842427857)⟩,⟨powerIntervalFromScaled (969706673575687231/500000000000000000:ℚ) (26391893919655,26429916519969), powerIntervalFromScaled (1010030427261984371/500000000000000000:ℚ) (28015245388735,28058091188532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36863275652960,37088695547399), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (715473782647887231/500000000000000000:ℚ) (16904675777655,16917846670733), powerIntervalFromScaled (751843776985034371/500000000000000000:ℚ) (18178434980231,18194558961401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41927389900013,42209158651980), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42280037790059,42565842427857)⟩,⟨powerIntervalFromScaled (968679495000537231/500000000000000000:ℚ) (26350945117647,26388847937220), powerIntervalFromScaled (1010030427261984371/500000000000000000:ℚ) (28015245388735,28058091188532)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T2Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T2Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T2Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T2Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T2Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T2Pack4Fast.wy smallRowParametersB4T2Pack4Fast.wz smallRowParametersB4T2Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T3Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(5307101273129/8000000000000:ℚ),(4350021273129/8000000000000:ℚ),(98829/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (559686231/4282912000:ℚ) (125846680395,128433911526)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10596709566018657/20000000000000000:ℚ) (3937630657056,3943070487342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (232871063/1606092000:ℚ) (157359142220,160427393869)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10596709566018657/20000000000000000:ℚ) (3937630657056,3943070487342)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (125846680395,128433911526), powerIntervalFromScaled (6508454567/25697472000:ℚ) (522051170049,529269903272)⟩,⟨powerIntervalFromScaled (93095504691553547/200000000000000000:ℚ) (3256200950025,3261617293056), powerIntervalFromScaled (704587745837256177/1000000000000000000:ℚ) (5982417448653,5986971883087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377), powerIntervalFromScaled (296642737/856582400:ℚ) (1022936867857,1033842033751)⟩,⟨powerIntervalFromScaled (83004062081973547/200000000000000000:ℚ) (2751674663079,2756939199923), powerIntervalFromScaled (674391247155456177/1000000000000000000:ℚ) (5610017634230,5614823076454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (157359142220,160427393869), powerIntervalFromScaled (882523/3212184:ℚ) (621856357871,629942373932)⟩,⟨powerIntervalFromScaled (91082055278353547/200000000000000000:ℚ) (3153392125421,3158787566780), powerIntervalFromScaled (701436499654756177/1000000000000000000:ℚ) (5943199451282,5947781974586)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (522051170049,529269903272), powerIntervalFromScaled (1077816421/3426329600:ℚ) (831933599031,841611202769)⟩,⟨powerIntervalFromScaled (631077304697288077/1000000000000000000:ℚ) (5089360308620,5094454726948), powerIntervalFromScaled (748179489523896429/1000000000000000000:ℚ) (6533260922191,6537381716581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1022936867857,1033842033751), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1424900139818,1437872293937)⟩,⟨powerIntervalFromScaled (571451195580488077/1000000000000000000:ℚ) (4399648681357,4405002813926), powerIntervalFromScaled (698090919743096429/1000000000000000000:ℚ) (5901652939158,5906264801157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (621856357871,629942373932), powerIntervalFromScaled (1090913437/3212184000:ℚ) (980907905246,991558486289)⟩,⟨powerIntervalFromScaled (616082576345288077/1000000000000000000:ℚ) (4912916234857,4918091073555), powerIntervalFromScaled (738198970741696429/1000000000000000000:ℚ) (6405783211122,6410010694356)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (831933599031,841611202769), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1219887164901,1231882647931)⟩,⟨powerIntervalFromScaled (675307715828976459/1000000000000000000:ℚ) (5621207468127,5626005889583), powerIntervalFromScaled (395206928275809753/500000000000000000:ℚ) (7081463552073,7085084452106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1424900139818,1437872293937), powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765)⟩,⟨powerIntervalFromScaled (607148353045576459/1000000000000000000:ℚ) (4808733610054,4813951548889), powerIntervalFromScaled (365558601236459753/500000000000000000:ℚ) (6315816843141,6320117365510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (980907905246,991558486289), powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537)⟩,⟨powerIntervalFromScaled (654354797568376459/1000000000000000000:ℚ) (5367162385738,5372111946431), powerIntervalFromScaled (387758212965059753/500000000000000000:ℚ) (6886491418568,6890297568820)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1219887164901,1231882647931), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1443815818329,1456870814153)⟩,⟨powerIntervalFromScaled (363076424759836957/500000000000000000:ℚ) (6252992106903,6257342510333), powerIntervalFromScaled (392268884461988939/500000000000000000:ℚ) (7004352503514,7008047631578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765), powerIntervalFromScaled (296642737/604646400:ℚ) (2163088723802,2178547386316)⟩,⟨powerIntervalFromScaled (326992596151686957/500000000000000000:ℚ) (5362714760930,5367666811498), powerIntervalFromScaled (358325889560088939/500000000000000000:ℚ) (6133313796911,6137756628581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537), powerIntervalFromScaled (561399637/1284873600:ℚ) (1686107272124,1700125902941)⟩,⟨powerIntervalFromScaled (350913670320436957/500000000000000000:ℚ) (5948059095216,5952638158668), powerIntervalFromScaled (381842034984338939/500000000000000000:ℚ) (6732874541119,6736820905560)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1443815818329,1456870814153), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1688034592184,1702060203173)⟩,⟨powerIntervalFromScaled (734638376343286107/1000000000000000000:ℚ) (6360498974064,6364763456687), powerIntervalFromScaled (792633946108336511/1000000000000000000:ℚ) (7110667369179,7114259832119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2163088723802,2178547386316), powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773)⟩,⟨powerIntervalFromScaled (658643585183286107/1000000000000000000:ℚ) (5418857040706,5423777262536), powerIntervalFromScaled (720706655561036511/1000000000000000000:ℚ) (6184300118043,6188703991412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1686107272124,1700125902941), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1966766015695,1981698435755)⟩,⟨powerIntervalFromScaled (706674553085086107/1000000000000000000:ℚ) (6008433423753,6012969014811), powerIntervalFromScaled (768404800728836511/1000000000000000000:ℚ) (6794030390430,6797921549636)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1688034592184,1702060203173), powerIntervalFromScaled (31007339963/68526592000:ℚ) (1817822860520,1832295465973)⟩,⟨powerIntervalFromScaled (376101591512625717/500000000000000000:ℚ) (6584879949468,6588956491544), powerIntervalFromScaled (782553020343127877/1000000000000000000:ℚ) (6978367749014,6982087608007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2594348821405,2610681056617)⟩,⟨powerIntervalFromScaled (337182311980425717/500000000000000000:ℚ) (5609692678397,5614498324013), powerIntervalFromScaled (706762908180427877/1000000000000000000:ℚ) (6009535729220,6014070518191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1966766015695,1981698435755), powerIntervalFromScaled (6239167681/12848736000:ℚ) (2115789421527,2131129196237)⟩,⟨powerIntervalFromScaled (361159904999425717/500000000000000000:ℚ) (6204621386744,6209009559076), powerIntervalFromScaled (754679877992027877/1000000000000000000:ℚ) (6616717149697,6620766099270)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (31007339963/68526592000:ℚ) (1817822860520,1832295465973), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1952766086652,1967657591384)⟩,⟨powerIntervalFromScaled (376531147310609127/500000000000000000:ℚ) (6595918041328,6599985042711), powerIntervalFromScaled (783317095372114249/1000000000000000000:ℚ) (6988367541966,6992077900599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2594348821405,2610681056617), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097)⟩,⟨powerIntervalFromScaled (336713712974959127/500000000000000000:ℚ) (5598257302475,5603070087801), powerIntervalFromScaled (705664499283614249/1000000000000000000:ℚ) (5995836714977,6000381450700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6239167681/12848736000:ℚ) (2115789421527,2131129196237), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2270648700575,2286359927383)⟩,⟨powerIntervalFromScaled (360596030510659127/500000000000000000:ℚ) (6190412646374,6194811807333), powerIntervalFromScaled (753520439271414249/1000000000000000000:ℚ) (6601806810930,6605868711213)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1952766086652,1967657591384), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2092890092531,2108170544594)⟩,⟨powerIntervalFromScaled (94101389532774689/125000000000000000:ℚ) (6592690226646,6596760020797), powerIntervalFromScaled (782971001567760039/1000000000000000000:ℚ) (6983837491983,6987552157041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2905250380955,2922001182996)⟩,⟨powerIntervalFromScaled (83928506552749689/125000000000000000:ℚ) (5573886471197,5578714357058), powerIntervalFromScaled (703502865275260039/1000000000000000000:ℚ) (5968906584655,5973470738989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2270648700575,2286359927383), powerIntervalFromScaled (1331189711/2569747200:ℚ) (2431372688613,2447417372660)⟩,⟨powerIntervalFromScaled (89860804181949689/125000000000000000:ℚ) (6161395881627,6165817333246), powerIntervalFromScaled (751182740175460039/1000000000000000000:ℚ) (6571776683819,6575864516054)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2092890092531,2108170544594), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2238219990641,2253857624696)⟩,⟨powerIntervalFromScaled (37572522762428109/50000000000000000:ℚ) (6575213545505,6579298420177), powerIntervalFromScaled (195378911436986227/250000000000000000:ℚ) (6964798462949,6968531179603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2905250380955,2922001182996), powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500)⟩,⟨powerIntervalFromScaled (33418396958408109/50000000000000000:ℚ) (5536651679830,5541502332084), powerIntervalFromScaled (175069904226386227/250000000000000000:ℚ) (5928822403145,5933415127815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1331189711/2569747200:ℚ) (2431372688613,2447417372660), powerIntervalFromScaled (429021187/803046000:ℚ) (2597989439559,2614327541996)⟩,⟨powerIntervalFromScaled (35770173175928109/50000000000000000:ℚ) (6117644466619,6122099145331), powerIntervalFromScaled (186916846534936227/250000000000000000:ℚ) (6526700553337,6530826928712)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2238219990641,2253857624696), powerIntervalFromScaled (105623368613/205579776000:ℚ) (2388780225104,2404741503487)⟩,⟨powerIntervalFromScaled (46811330450124341/62500000000000000:ℚ) (6543536673430,6547648706521), powerIntervalFromScaled (389476063225352453/500000000000000000:ℚ) (6931302676591,6935066964741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3235042225210,3252067728583)⟩,⟨powerIntervalFromScaled (41515541543274341/62500000000000000:ℚ) (5486654940858,5491535579010), powerIntervalFromScaled (347998263630502453/500000000000000000:ℚ) (5875691370889,5880321346440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2597989439559,2614327541996), powerIntervalFromScaled (7072729429/12848736000:ℚ) (2770526270204,2787115753963)⟩,⟨powerIntervalFromScaled (44421491384649341/62500000000000000:ℚ) (6059268288376,6063766579180), powerIntervalFromScaled (371487590779452453/500000000000000000:ℚ) (6466688280343,6470865254671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (105623368613/205579776000:ℚ) (2388780225104,2404741503487), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2544594609227,2560844260895)⟩,⟨powerIntervalFromScaled (372702380262762809/500000000000000000:ℚ) (6497740025328,6501890921008), powerIntervalFromScaled (9691021741418367/12500000000000000:ℚ) (6883433819772,6887242810699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3235042225210,3252067728583), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097)⟩,⟨powerIntervalFromScaled (329535978252662809/500000000000000000:ℚ) (5424029052100,5428946298307), powerIntervalFromScaled (8633194241285867/12500000000000000:ℚ) (5809651085903,5814326371102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7072729429/12848736000:ℚ) (2770526270204,2787115753963), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2949009801107,2965806674338)⟩,⟨powerIntervalFromScaled (352454259590612809/500000000000000000:ℚ) (5986414152466,5990965702956), powerIntervalFromScaled (9213839185043367/12500000000000000:ℚ) (6391886183668,6396125071984)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2544594609227,2560844260895), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2872078129192,2888791963921)⟩,⟨powerIntervalFromScaled (724061747485911193/1000000000000000000:ℚ) (6226588790469,6230959879099), powerIntervalFromScaled (780735747976600251/1000000000000000000:ℚ) (6954602619918,6958344971969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551)⟩,⟨powerIntervalFromScaled (634680562522911193/1000000000000000000:ℚ) (5132054642757,5137128228652), powerIntervalFromScaled (694488538712000251/1000000000000000000:ℚ) (5857021305946,5861664202803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2949009801107,2965806674338), powerIntervalFromScaled (384895037/642436800:ℚ) (3323920186794,3340992248690)⟩,⟨powerIntervalFromScaled (678841719009011193/1000000000000000000:ℚ) (5664423104335,5669194102270), powerIntervalFromScaled (740294228788600251/1000000000000000000:ℚ) (6432478828019,6436684277454)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2872078129192,2888791963921), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3591080232158,3608226806650)⟩,⟨powerIntervalFromScaled (168322598272675363/250000000000000000:ℚ) (5596585896305,5601399722284), powerIntervalFromScaled (783234130528050551/1000000000000000000:ℚ) (6987281523120,6990992914557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551), powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990)⟩,⟨powerIntervalFromScaled (144608685839175363/250000000000000000:ℚ) (4478765067932,4484097098963), powerIntervalFromScaled (693896049539350551/1000000000000000000:ℚ) (5849691011422,5854338957410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3323920186794,3340992248690), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860)⟩,⟨powerIntervalFromScaled (154447857267425363/250000000000000000:ℚ) (4932924165189,4938090350056), powerIntervalFromScaled (738049924767850551/1000000000000000000:ℚ) (6403885568455,6408114611688)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3591080232158,3608226806650), powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650)⟩,⟨powerIntervalFromScaled (167103934496698207/500000000000000000:ℚ) (2002601582339,2007377613108), powerIntervalFromScaled (384290988392212769/500000000000000000:ℚ) (6796329087353,6800218155598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (113127535704648207/500000000000000000:ℚ) (1129818686932,1133473825611), powerIntervalFromScaled (336841095914462769/500000000000000000:ℚ) (5601365134775,5606175983135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (113127535704648207/500000000000000000:ℚ) (1129818686932,1133473825611), powerIntervalFromScaled (356534821438262769/500000000000000000:ℚ) (6088383733265,6092860375853)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12536710901062,12549962062607)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225678788970901793/500000000000000000:ℚ) (3112302710755,3117688418254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12536710901062,12549962062607), powerIntervalFromScaled (2114076801/1713164800:ℚ) (15682968224838,15715980407309)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (386659984178150551/1000000000000000000:ℚ) (2480232647655,2485360176593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16672281973936,16712153148517)⟩,⟨powerIntervalFromScaled (5855408401830591/62500000000000000:ℚ) (309850705441,311449392281), powerIntervalFromScaled (486277258298950551/1000000000000000000:ℚ) (3471906753314,3477351493225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747), powerIntervalFromScaled (527096249/401523000:ℚ) (17902106067084,17950887324117)⟩,⟨powerIntervalFromScaled (10428843740424341/62500000000000000:ℚ) (722721813575,725539941608), powerIntervalFromScaled (610150675858950551/1000000000000000000:ℚ) (4843664544047,4848868400897)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (2114076801/1713164800:ℚ) (15682968224838,15715980407309), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19206792386898,19265460630056)⟩,⟨powerIntervalFromScaled (92378376709386957/500000000000000000:ℚ) (839247762950,842333732291), powerIntervalFromScaled (165492679501661227/250000000000000000:ℚ) (5459068983728,5463965878415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16672281973936,16712153148517), powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102)⟩,⟨powerIntervalFromScaled (141844064164286957/500000000000000000:ℚ) (1574560897396,1578878384813), powerIntervalFromScaled (187609367777811227/250000000000000000:ℚ) (6562212113504,6566308162446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17902106067084,17950887324117), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506)⟩,⟨powerIntervalFromScaled (203335268821686957/500000000000000000:ℚ) (2670827537462,2676055603964), powerIntervalFromScaled (233440159887911227/250000000000000000:ℚ) (9043300204520,9044647368362)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19206792386898,19265460630056), powerIntervalFromScaled (24291105191/17131648000:ℚ) (21111884581774,21185732493464)⟩,⟨powerIntervalFromScaled (463795219311876459/1000000000000000000:ℚ) (3238947905113,3244361080496), powerIntervalFromScaled (368400232900559753/500000000000000000:ℚ) (6387984590771,6392226673032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102), powerIntervalFromScaled (296642737/205579776:ℚ) (21918060854138,21998580684659)⟩,⟨powerIntervalFromScaled (551573114464376459/1000000000000000000:ℚ) (4176926844031,4182331754167), powerIntervalFromScaled (409042642460309753/500000000000000000:ℚ) (7448181554689,7451432667425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24065167368412,24164125214929)⟩,⟨powerIntervalFromScaled (733412604413676459/1000000000000000000:ℚ) (6344933092167,6349210182829), powerIntervalFromScaled (517319868973809753/500000000000000000:ℚ) (10511575914167,10512353934072)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (24291105191/17131648000:ℚ) (21111884581774,21185732493464), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23113229826727,23203896576729)⟩,⟨powerIntervalFromScaled (571046883151588077/1000000000000000000:ℚ) (4395082007328,4400437351666), powerIntervalFromScaled (865394264201696429/1000000000000000000:ℚ) (8088626200468,8091168163231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21918060854138,21998580684659), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539)⟩,⟨powerIntervalFromScaled (651664510387988077/1000000000000000000:ℚ) (5334815812922,5339783357169), powerIntervalFromScaled (938410417882696429/1000000000000000000:ℚ) (9109452368511,9110711026586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24065167368412,24164125214929), powerIntervalFromScaled (252516587/160609200:ℚ) (26336115168935,26455556876100)⟩,⟨powerIntervalFromScaled (866375161815388077/1000000000000000000:ℚ) (8102082178879,8104608415726), powerIntervalFromScaled (1190560294138796429/1000000000000000000:ℚ) (12911734916896,12916630686957)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23113229826727,23203896576729), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25211400268882,25320576464385)⟩,⟨powerIntervalFromScaled (84732836842708827/125000000000000000:ℚ) (5652440531165,5657219181992), powerIntervalFromScaled (993850060315256177/1000000000000000000:ℚ) (9909892371502,9910025242244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869)⟩,⟨powerIntervalFromScaled (93781252484258827/125000000000000000:ℚ) (6559807116218,6563905227994), powerIntervalFromScaled (1057499818463656177/1000000000000000000:ℚ) (10853591327672,10854910244419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26336115168935,26455556876100), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28716453234344,28858356713285)⟩,⟨powerIntervalFromScaled (125018903620308827/125000000000000000:ℚ) (10002215758069,10002219045424), powerIntervalFromScaled (1347628085205256177/1000000000000000000:ℚ) (15482289870820,15492332423103)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25211400268882,25320576464385), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26296968211555,26416048754166)⟩,⟨powerIntervalFromScaled (837204739301914197/1000000000000000000:ℚ) (7704983529279,7707959701711), powerIntervalFromScaled (202007225933732027/200000000000000000:ℚ) (10147383549031,10147603792261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26877104174939,27001564898346)⟩,⟨powerIntervalFromScaled (900281629196314197/1000000000000000000:ℚ) (8571560167644,8573517405188), powerIntervalFromScaled (213717548817332027/200000000000000000:ℚ) (11020727818994,11022316918699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28716453234344,28858356713285), powerIntervalFromScaled (10725834791/6424368000:ℚ) (29947838552898,30101732366879)⟩,⟨powerIntervalFromScaled (1187710035848114197/1000000000000000000:ℚ) (12866471477447,12871283030989), powerIntervalFromScaled (275720898187992027/200000000000000000:ℚ) (16006462377854,16017636071494)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26296968211555,26416048754166), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27406948005966,27536374138812)⟩,⟨powerIntervalFromScaled (178544266988093547/200000000000000000:ℚ) (8466150163815,8468238544603), powerIntervalFromScaled (1071536050258643001/1000000000000000000:ℚ) (11065306087876,11066967888778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26877104174939,27001564898346), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420)⟩,⟨powerIntervalFromScaled (190146986255773547/200000000000000000:ℚ) (9285533425147,9286553052911), powerIntervalFromScaled (1124711191119443001/1000000000000000000:ℚ) (11879031231647,11882065956095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (29947838552898,30101732366879), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31206802700776,31373202397908)⟩,⟨powerIntervalFromScaled (251561673814953547/200000000000000000:ℚ) (13994158754074,14001136915023), powerIntervalFromScaled (1455218876168243001/1000000000000000000:ℚ) (17326423810661,17340557190675)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27406948005966,27536374138812), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28541405771174,28681624747561)⟩,⟨powerIntervalFromScaled (948098582814616793/1000000000000000000:ℚ) (9247777554363,9248848855003), powerIntervalFromScaled (22658745496364657/20000000000000000:ℚ) (12006540671787,12009798187696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237)⟩,⟨powerIntervalFromScaled (1000775276153716793/1000000000000000000:ℚ) (10011360744788,10011377607579), powerIntervalFromScaled (23609127453716657/20000000000000000:ℚ) (12751507819231,12756106538807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31206802700776,31373202397908), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32493420078090,32672848018694)⟩,⟨powerIntervalFromScaled (1328084052295616793/1000000000000000000:ℚ) (15154435947637,15163784362067), powerIntervalFromScaled (30641192038630657/20000000000000000:ℚ) (18683162325496,18700493722574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28541405771174,28681624747561), powerIntervalFromScaled (85474664297/51394944000:ℚ) (29700406546939,29851871545824)⟩,⟨powerIntervalFromScaled (501664150555125307/500000000000000000:ℚ) (10048801203093,10048873774323), powerIntervalFromScaled (1194230300508358931/1000000000000000000:ℚ) (12970090602210,12975095295934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971)⟩,⟨powerIntervalFromScaled (525196672582575307/500000000000000000:ℚ) (10746897494079,10748045932059), powerIntervalFromScaled (1235812572723058931/1000000000000000000:ℚ) (13637076121894,13643353072459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32493420078090,32672848018694), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33807763875209,34000749136284)⟩,⟨powerIntervalFromScaled (699264865900925307/500000000000000000:ℚ) (16346545376340,16358466658115), powerIntervalFromScaled (1609118059554358931/1000000000000000000:ℚ) (20075913168960,20096679902325)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (29700406546939,29851871545824), powerIntervalFromScaled (345048994369/205579776000:ℚ) (30289130602827,30446390384396)⟩,⟨powerIntervalFromScaled (1089142616936466057/1000000000000000000:ℚ) (11332702123316,11334805575327), powerIntervalFromScaled (1195326691173136307/1000000000000000000:ℚ) (12987540184927,12992577524994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30670430542644,30831472321379)⟩,⟨powerIntervalFromScaled (1130320153056866057/1000000000000000000:ℚ) (11965926782194,11969113115868), powerIntervalFromScaled (1233834884871436307/1000000000000000000:ℚ) (13605113912729,13611328770799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33807763875209,34000749136284), powerIntervalFromScaled (22910402641/12848736000:ℚ) (34475355732718,34675320131497)⟩,⟨powerIntervalFromScaled (1499878349763466057/1000000000000000000:ℚ) (18111005596588,18126969837682), powerIntervalFromScaled (1618219665883236307/1000000000000000000:ℚ) (20242502761903,20263690226901)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (345048994369/205579776000:ℚ) (30289130602827,30446390384396), powerIntervalFromScaled (2321328877/1370531840:ℚ) (30884014331116,31047184375300)⟩,⟨powerIntervalFromScaled (279318776588782193/250000000000000000:ℚ) (11764139871512,11766975592881), powerIntervalFromScaled (76577471563151023/62500000000000000:ℚ) (13466478160644,13472424988465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30670430542644,30831472321379), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824)⟩,⟨powerIntervalFromScaled (288851275084207193/250000000000000000:ℚ) (12356999109075,12360879268481), powerIntervalFromScaled (78787688810176023/62500000000000000:ℚ) (14039736871711,14046805517311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (34475355732718,34675320131497), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35149906114514,35356984397261)⟩,⟨powerIntervalFromScaled (383974404836057193/250000000000000000:ℚ) (18751775354104,18769272466103), powerIntervalFromScaled (103513721700407273/62500000000000000:ℚ) (20942726018138,20965704042059)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (30884014331116,31047184375300), powerIntervalFromScaled (351349668731/205579776000:ℚ) (31485065574555,31654262079405)⟩,⟨powerIntervalFromScaled (1145367694410512799/1000000000000000000:ℚ) (12200037785572,12203637227260), powerIntervalFromScaled (627559521608392407/500000000000000000:ℚ) (13950342852144,13957234234916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31803332208502,31975741822016)⟩,⟨powerIntervalFromScaled (1180380775021212799/1000000000000000000:ℚ) (12750311393884,12754907906573), powerIntervalFromScaled (643633508738942407/500000000000000000:ℚ) (14476957934253,14484905651679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35149906114514,35356984397261), powerIntervalFromScaled (4665436703/2569747200:ℚ) (35831423847393,36045751574421)⟩,⟨powerIntervalFromScaled (1571956872750312799/1000000000000000000:ℚ) (19400296179061,19419377859590), powerIntervalFromScaled (847133996359192407/500000000000000000:ℚ) (21651371496924,21676197069664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (31485065574555,31654262079405), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32092292115102,32267631991995)⟩,⟨powerIntervalFromScaled (146677434785335593/125000000000000000:ℚ) (12640293271924,12644687564069), powerIntervalFromScaled (321241044315450489/250000000000000000:ℚ) (14439029597869,14446900270868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31803332208502,31975741822016), powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607)⟩,⟨powerIntervalFromScaled (150655767709673093/125000000000000000:ℚ) (13145750973332,13151085893689), powerIntervalFromScaled (328456430655750489/250000000000000000:ℚ) (14916660399443,14925511975379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (35831423847393,36045751574421), powerIntervalFromScaled (367743343/200761500:ℚ) (36519917689982,36741631230236)⟩,⟨powerIntervalFromScaled (201006913195810593/125000000000000000:ℚ) (20056489757136,20077207569050), powerIntervalFromScaled (433091025271475489/250000000000000000:ℚ) (22368359850523,22395089834350)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32092292115102,32267631991995), powerIntervalFromScaled (119216781031/68526592000:ℚ) (32705701674940,32887302543849)⟩,⟨powerIntervalFromScaled (120142957525227287/100000000000000000:ℚ) (13084806483449,13090026435718), powerIntervalFromScaled (657386980594111971/500000000000000000:ℚ) (14932436382434,14941320749185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32958149611767,33142343017977)⟩,⟨powerIntervalFromScaled (123000018631997287/100000000000000000:ℚ) (13543207694590,13549302606054), powerIntervalFromScaled (670139004300511971/500000000000000000:ℚ) (15358730024981,15368509750469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36519917689982,36741631230236), powerIntervalFromScaled (23743964389/12848736000:ℚ) (37215396333878,37444632859590)⟩,⟨powerIntervalFromScaled (164419213274027287/100000000000000000:ℚ) (20720279991564,20742685362834), powerIntervalFromScaled (885253496381161971/500000000000000000:ℚ) (23093613894649,23122305023833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (32705701674940,32887302543849), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33325301917454,33513282102300)⟩,⟨powerIntervalFromScaled (76837320121162179/62500000000000000:ℚ) (13533480163947,13539556265988), powerIntervalFromScaled (672273715374326601/500000000000000000:ℚ) (15430463692362,15440395824907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32958149611767,33142343017977), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009)⟩,⟨powerIntervalFromScaled (78415119726330929/62500000000000000:ℚ) (13942573797195,13949449814547), powerIntervalFromScaled (683311385359776601/500000000000000000:ℚ) (15803054915315,15813786587791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (37215396333878,37444632859590), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37917868404740,38154765886171)⟩,⟨powerIntervalFromScaled (105022911739524679/62500000000000000:ℚ) (21391592885517,21415737109166), powerIntervalFromScaled (904347904567876601/500000000000000000:ℚ) (23827058496927,23857767377427)⟩⟩])

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33325301917454,33513282102300), powerIntervalFromScaled (241583899243/137053184000:ℚ) (33637425923682,33828640356697)⟩,⟨powerIntervalFromScaled (1274422117556876539/1000000000000000000:ℚ) (14265803257014,14273323941319), powerIntervalFromScaled (1342589781032107253/1000000000000000000:ℚ) (15397558622806,15407420782771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33838675694063,34031982748450)⟩,⟨powerIntervalFromScaled (1296271200142576539/1000000000000000000:ℚ) (14625561789470,14633812787746), powerIntervalFromScaled (1362924020207407253/1000000000000000000:ℚ) (15740430172030,15751026537129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37917868404740,38154765886171), powerIntervalFromScaled (48113100089/25697472000:ℚ) (38271729653037,38512509599142)⟩,⟨powerIntervalFromScaled (1733678766285476539/1000000000000000000:ℚ) (22393234608013,22420031282301), powerIntervalFromScaled (1810976705276607253/1000000000000000000:ℚ) (23871094695601,23901925801606)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (241583899243/137053184000:ℚ) (33637425923682,33828640356697), powerIntervalFromScaled (72790203491/41115955200:ℚ) (33951100448194,34145578972267)⟩,⟨powerIntervalFromScaled (644266837100332757/500000000000000000:ℚ) (14497833538249,14505823723666), powerIntervalFromScaled (1357285487060742337/1000000000000000000:ℚ) (15645114386215,15655505522902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33838675694063,34031982748450), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842)⟩,⟨powerIntervalFromScaled (654329325619382757/500000000000000000:ℚ) (14830788172787,14839461696559), powerIntervalFromScaled (1375860771018242337/1000000000000000000:ℚ) (15959810791887,15970882766396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (38271729653037,38512509599142), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38627342463364,38872039663626)⟩,⟨powerIntervalFromScaled (875982023568082757/500000000000000000:ℚ) (22740118296128,22767849245362), powerIntervalFromScaled (1829931556196642337/1000000000000000000:ℚ) (24238043782809,24269898059363)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (33951100448194,34145578972267), powerIntervalFromScaled (731052372091/411159552000:ℚ) (34266326432799,34464098977536)⟩,⟨powerIntervalFromScaled (1302634269638619567/1000000000000000000:ℚ) (14730867156732,14739334429502), powerIntervalFromScaled (1371971431502256797/1000000000000000000:ℚ) (15893754307704,15904682599542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34432568301919,34632083548957)⟩,⟨powerIntervalFromScaled (1321017620028619567/1000000000000000000:ℚ) (15036445112852,15045546283534), powerIntervalFromScaled (1388769888644356797/1000000000000000000:ℚ) (16179681270506,16191234414759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38627342463364,38872039663626), powerIntervalFromScaled (48529880963/25697472000:ℚ) (38984707895859,39233357238070)⟩,⟨powerIntervalFromScaled (1770258471155619567/1000000000000000000:ℚ) (23088864739877,23117542915584), powerIntervalFromScaled (1848897257555656797/1000000000000000000:ℚ) (24606976615235,24639867925136)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (731052372091/411159552000:ℚ) (34266326432799,34464098977536), powerIntervalFromScaled (30591779553/17131648000:ℚ) (34583104815811,34784201397254)⟩,⟨powerIntervalFromScaled (658361900899648461/500000000000000000:ℚ) (14964892794036,14973844700224), powerIntervalFromScaled (1386647502350200007/1000000000000000000:ℚ) (16143466830327,16154940414849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34432568301919,34632083548957), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612)⟩,⟨powerIntervalFromScaled (666673994355648461/500000000000000000:ℚ) (15242519899491,15252053780226), powerIntervalFromScaled (1401651243986000007/1000000000000000000:ℚ) (16400028490834,16412068304845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (38984707895859,39233357238070), powerIntervalFromScaled (243691357/128487360:ℚ) (39343827006731,39596463476680)⟩,⟨powerIntervalFromScaled (894280974052648461/500000000000000000:ℚ) (23439465370049,23469103706713), powerIntervalFromScaled (1867873710292800007/1000000000000000000:ℚ) (24977884530639,25011826720724)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (34583104815811,34784201397254), powerIntervalFromScaled (737353046453/411159552000:ℚ) (34901436532069,35105887252425)⟩,⟨powerIntervalFromScaled (665401084837206533/500000000000000000:ℚ) (15199899262686,15209343308227), powerIntervalFromScaled (17516419859536637/12500000000000000:ℚ) (16394240526190,16406267500066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35031968401350,35237798456689)⟩,⟨powerIntervalFromScaled (672824820312556533/500000000000000000:ℚ) (15448999948285,15458971544096), powerIntervalFromScaled (17681308864866637/12500000000000000:ℚ) (16620839460706,16633371384314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39343827006731,39596463476680), powerIntervalFromScaled (48946661837/25697472000:ℚ) (39704700848301,39961359529459)⟩,⟨powerIntervalFromScaled (903437194383206533/500000000000000000:ℚ) (23791911725077,23822523140152), powerIntervalFromScaled (23585760205829137/12500000000000000:ℚ) (25350758973304,25385765874440)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (737353046453/411159552000:ℚ) (34901436532069,35105887252425), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35221322512970,35429157560335)⟩,⟨powerIntervalFromScaled (1344869273300091253/1000000000000000000:ℚ) (15435875502856,15445819153602), powerIntervalFromScaled (1415969581042624009/1000000000000000000:ℚ) (16646064093249,16658652512320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35031968401350,35237798456689), powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163)⟩,⟨powerIntervalFromScaled (1357922460228191253/1000000000000000000:ℚ) (15655872797955,15666287055906), powerIntervalFromScaled (1427330157625424009/1000000000000000000:ℚ) (16842101310305,16855130723310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (39704700848301,39961359529459), powerIntervalFromScaled (24577526137/12848736000:ℚ) (40067330469023,40328046542236)⟩,⟨powerIntervalFromScaled (1825195704923291253/1000000000000000000:ℚ) (24146195448484,24177792842400), powerIntervalFromScaled (1905858479232724009/1000000000000000000:ℚ) (25725591491488,25761676918562)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35221322512970,35429157560335), powerIntervalFromScaled (49576914721/27410636800:ℚ) (35542763686496,35754013334583)⟩,⟨powerIntervalFromScaled (1358925013738172549/1000000000000000000:ℚ) (15672810579185,15683261260958), powerIntervalFromScaled (715307685307625611/500000000000000000:ℚ) (16898926352235,16912084231549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35636882214095,35849134267114)⟩,⟨powerIntervalFromScaled (1370166333079172549/1000000000000000000:ℚ) (15863126107832,15873987917178), powerIntervalFromScaled (720063731934175611/500000000000000000:ℚ) (17063801289669,17077333511978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (40067330469023,40328046542236), powerIntervalFromScaled (49363442711/25697472000:ℚ) (40431716913523,40696525656702)⟩,⟨powerIntervalFromScaled (1843525809343472549/1000000000000000000:ℚ) (24502308286337,24534904542505), powerIntervalFromScaled (962433301413575611/500000000000000000:ℚ) (26102373734976,26139551486893)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (49576914721/27410636800:ℚ) (35542763686496,35754013334583), powerIntervalFromScaled (186701014499/102789888000:ℚ) (35865760977239,36080455585108)⟩,⟨powerIntervalFromScaled (21452645204033849/15625000000000000:ℚ) (15910693677719,15921658776360), powerIntervalFromScaled (57810034000415611/40000000000000000:ℚ) (17152816243677,17166551557526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35636882214095,35849134267114), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758)⟩,⟨powerIntervalFromScaled (43199410806814573/31250000000000000:ℚ) (16070747655402,16082061847752), powerIntervalFromScaled (58115860147015611/40000000000000000:ℚ) (17285926766319,17299967058086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (40431716913523,40696525656702), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40797861222622,41066798010442)⟩,⟨powerIntervalFromScaled (58183269242527073/31250000000000000:ℚ) (24860242084833,24893850069658), powerIntervalFromScaled (77755403701751611/40000000000000000:ℚ) (26481097452708,26519381312378)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (35865760977239,36080455585108), powerIntervalFromScaled (749954395177/411159552000:ℚ) (36190315306430,36408485318221)⟩,⟨powerIntervalFromScaled (138700201431967743/100000000000000000:ℚ) (16149514102956,16161000964376), powerIntervalFromScaled (145987591284209619/100000000000000000:ℚ) (17407722825045,17422043507004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36247315919062,36466097729460)⟩,⟨powerIntervalFromScaled (139456678614827743/100000000000000000:ℚ) (16278725333948,16290496683424), powerIntervalFromScaled (146563715396599619/100000000000000000:ℚ) (17508465222929,17523018784699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40797861222622,41066798010442), powerIntervalFromScaled (9956044717/5139494400:ℚ) (41165764433371,41438864736964)⟩,⟨powerIntervalFromScaled (188021203885797743/100000000000000000:ℚ) (25219988787951,25254621350838), powerIntervalFromScaled (196291385471639619/100000000000000000:ℚ) (26861754490474,26901158224811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (36190315306430,36408485318221), powerIntervalFromScaled (7383379729/4030976000:ℚ) (36516427591960,36738103536629)⟩,⟨powerIntervalFromScaled (1401023081555233199/1000000000000000000:ℚ) (16389261275003,16401277205240), powerIntervalFromScaled (737245226894993997/500000000000000000:ℚ) (17663635267992,17678549210957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36247315919062,36466097729460), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763)⟩,⟨powerIntervalFromScaled (1406723142818433199/1000000000000000000:ℚ) (16487047150260,16499280373651), powerIntervalFromScaled (739174646401693997/500000000000000000:ℚ) (17731404255104,17746476227962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (41165764433371,41438864736964), powerIntervalFromScaled (24994307011/12848736000:ℚ) (41535427579078,41812726965734)⟩,⟨powerIntervalFromScaled (1898567994249333199/1000000000000000000:ℚ) (25581540435184,25617210408554), powerIntervalFromScaled (990976398350243997/500000000000000000:ℚ) (27244336788711,27284874148628)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (36516427591960,36738103536629), powerIntervalFromScaled (756255069539/411159552000:ℚ) (36844098748415,37069311239465)⟩,⟨powerIntervalFromScaled (283006479950597459/200000000000000000:ℚ) (16629924726829,16642476992101), powerIntervalFromScaled (1489094368580597071/1000000000000000000:ℚ) (17920542855680,17936057911914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763), powerIntervalFromScaled (296642737/161239040:ℚ) (36863275652960,37088695547399)⟩,⟨powerIntervalFromScaled (283770021121017459/200000000000000000:ℚ) (16695701222417,16708400979345), powerIntervalFromScaled (1491032799373997071/1000000000000000000:ℚ) (17954731569198,17970327034912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (41535427579078,41812726965734), powerIntervalFromScaled (50197004459/25697472000:ℚ) (41906851689338,42188385822207)⟩,⟨powerIntervalFromScaled (383386479692957459/200000000000000000:ℚ) (25944889159350,25981609358643), powerIntervalFromScaled (2001001826854797071/1000000000000000000:ℚ) (27628836380348,27670521100754)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (36844098748415,37069311239465), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (714514937420637231/500000000000000000:ℚ) (16871494101632,16884589928393), powerIntervalFromScaled (751843776985034371/500000000000000000:ℚ) (18178434980231,18194558961401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36863275652960,37088695547399), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (715473782647887231/500000000000000000:ℚ) (16904675777655,16917846670733), powerIntervalFromScaled (751843776985034371/500000000000000000:ℚ) (18178434980231,18194558961401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (41906851689338,42188385822207), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42280037790059,42565842427857)⟩,⟨powerIntervalFromScaled (967652584466787231/500000000000000000:ℚ) (26310027184465,26347810408159), powerIntervalFromScaled (1010030427261984371/500000000000000000:ℚ) (28015245388735,28058091188532)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T3Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T3Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (4253796047/12848736000:ℚ) (928581342926,938903138932)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10213633125044657/20000000000000000:ℚ) (3730541488003,3735994190977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (739617643/2141456000:ℚ) (1017046781537,1027916763627)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10213633125044657/20000000000000000:ℚ) (3730541488003,3735994190977)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (928581342926,938903138932), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1706226491185,1720317483299)⟩,⟨powerIntervalFromScaled (69274553091013547/200000000000000000:ℚ) (2110460649910,2115329535645), powerIntervalFromScaled (624314279584156177/1000000000000000000:ℚ) (5009533890903,5014665833911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377), powerIntervalFromScaled (296642737/856582400:ℚ) (1022936867857,1033842033751)⟩,⟨powerIntervalFromScaled (83004062081973547/200000000000000000:ℚ) (2751674663079,2756939199923), powerIntervalFromScaled (674391247155456177/1000000000000000000:ℚ) (5610017634230,5614823076454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1017046781537,1027916763627), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1890544135915,1905248082234)⟩,⟨powerIntervalFromScaled (65575941112313547/200000000000000000:ℚ) (1947210567998,1951935593928), powerIntervalFromScaled (615467735723056177/1000000000000000000:ℚ) (4905723773036,4910901693165)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1706226491185,1720317483299), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2190497669172,2206023010807)⟩,⟨powerIntervalFromScaled (494636123893488077/1000000000000000000:ℚ) (3559825761330,3565276307641), powerIntervalFromScaled (629761957410296429/1000000000000000000:ℚ) (5073803327650,5078905205328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1022936867857,1033842033751), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1424900139818,1437872293937)⟩,⟨powerIntervalFromScaled (571451195580488077/1000000000000000000:ℚ) (4399648681357,4405002813926), powerIntervalFromScaled (698090919743096429/1000000000000000000:ℚ) (5901652939158,5906264801157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1890544135915,1905248082234), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2436541723295,2452596291658)⟩,⟨powerIntervalFromScaled (469978795808388077/1000000000000000000:ℚ) (3302507466536,3307931643825), powerIntervalFromScaled (611330192937296429/1000000000000000000:ℚ) (4857409809024,4862608022223)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2190497669172,2206023010807), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2457009003468,2473102208994)⟩,⟨powerIntervalFromScaled (551185759722676459/1000000000000000000:ℚ) (4172623488215,4178029209205), powerIntervalFromScaled (309592149682029293/500000000000000000:ℚ) (4949251591597,4954410625468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1424900139818,1437872293937), powerIntervalFromScaled (296642737/685265920:ℚ) (1652743125252,1666639280993)⟩,⟨powerIntervalFromScaled (631832052522776459/1000000000000000000:ℚ) (5098293768566,5103383871589), powerIntervalFromScaled (347872026149729293/500000000000000000:ℚ) (5872564216812,5877196362755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2436541723295,2452596291658), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2737450283671,2753995553284)⟩,⟨powerIntervalFromScaled (523096425293676459/1000000000000000000:ℚ) (3864362847208,3869809120963), powerIntervalFromScaled (297289946975879293/500000000000000000:ℚ) (4663381825956,4668654295830)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2457009003468,2473102208994), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2739947747733,2756496420504)⟩,⟨powerIntervalFromScaled (560747747578659007/1000000000000000000:ℚ) (4279265091437,4284648798850), powerIntervalFromScaled (313953158053959753/500000000000000000:ℚ) (5051881949136,5056994217883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/685265920:ℚ) (1652743125252,1666639280993), powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765)⟩,⟨powerIntervalFromScaled (645049762052559007/1000000000000000000:ℚ) (5255548983669,5260559366256), powerIntervalFromScaled (354166451964759753/500000000000000000:ℚ) (6029133504901,6033653983736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2737450283671,2753995553284), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046)⟩,⟨powerIntervalFromScaled (528990517224459007/1000000000000000000:ℚ) (3928420127032,3933860879076), powerIntervalFromScaled (299931094043809753/500000000000000000:ℚ) (4724297399355,4729547820522)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2739947747733,2756496420504), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3039439341978,3056321892617)⟩,⟨powerIntervalFromScaled (283103870836636957/500000000000000000:ℚ) (4340541725211,4345910996663), powerIntervalFromScaled (316265855320388939/500000000000000000:ℚ) (5106579622663,5111665702490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765), powerIntervalFromScaled (296642737/604646400:ℚ) (2163088723802,2178547386316)⟩,⟨powerIntervalFromScaled (326992596151686957/500000000000000000:ℚ) (5362714760930,5367666811498), powerIntervalFromScaled (358325889560088939/500000000000000000:ℚ) (6133313796911,6137756628581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3395849029080,3412950659749)⟩,⟨powerIntervalFromScaled (265272432480036957/500000000000000000:ℚ) (3945368655482,3950807686709), powerIntervalFromScaled (300404699989188939/500000000000000000:ℚ) (4735247268028,4740493602076)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3039439341978,3056321892617), powerIntervalFromScaled (120928570373/205579776000:ℚ) (3195430232183,3212431342206)⟩,⟨powerIntervalFromScaled (583601262439986107/1000000000000000000:ℚ) (4537584628506,4542898884658), powerIntervalFromScaled (618129320386437431/1000000000000000000:ℚ) (4936883397226,4942047855389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2163088723802,2178547386316), powerIntervalFromScaled (2076499159/4111595520:ℚ) (2302188907502,2317969639357)⟩,⟨powerIntervalFromScaled (673047432724886107/1000000000000000000:ℚ) (5593622870435,5598438539439), powerIntervalFromScaled (705764382204037431/1000000000000000000:ℚ) (5997082012134,6001625845568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3395849029080,3412950659749), powerIntervalFromScaled (63682706879/102789888000:ℚ) (3572341039764,3589485486330)⟩,⟨powerIntervalFromScaled (545895848027586107/1000000000000000000:ℚ) (4113996322881,4119412433000), powerIntervalFromScaled (582488351676237431/1000000000000000000:ℚ) (4524893766483,4530211953756)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (120928570373/205579776000:ℚ) (3195430232183,3212431342206), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3355604058070,3372690028031)⟩,⟨powerIntervalFromScaled (583170156722068973/1000000000000000000:ℚ) (4532667254961,4537983040563), powerIntervalFromScaled (617472504722936511/1000000000000000000:ℚ) (4929188106249,4934355916174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/4111595520:ℚ) (2302188907502,2317969639357), powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773)⟩,⟨powerIntervalFromScaled (674238348047868973/1000000000000000000:ℚ) (5608151468888,5612958078776), powerIntervalFromScaled (706796637191036511/1000000000000000000:ℚ) (6009956544491,6014491027179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63682706879/102789888000:ℚ) (3572341039764,3589485486330), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3753624325767,3770770523679)⟩,⟨powerIntervalFromScaled (543362107157268973/1000000000000000000:ℚ) (4086009051108,4091429685503), powerIntervalFromScaled (579781423964836511/1000000000000000000:ℚ) (4494073138991,4499400653534)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3355604058070,3372690028031), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3519975118626,3537111186799)⟩,⟨powerIntervalFromScaled (290860805471325717/500000000000000000:ℚ) (4516156975746,4521477838704), powerIntervalFromScaled (615796073754527877/1000000000000000000:ℚ) (4909564283814,4914740560513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2594348821405,2610681056617)⟩,⟨powerIntervalFromScaled (337182311980425717/500000000000000000:ℚ) (5609692678397,5614498324013), powerIntervalFromScaled (706762908180427877/1000000000000000000:ℚ) (6009535729220,6014070518191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3753624325767,3770770523679), powerIntervalFromScaled (22216378083/34263296000:ℚ) (3939715463799,3956821109037)⟩,⟨powerIntervalFromScaled (269875309359425717/500000000000000000:ℚ) (4046222497145,4051649074060), powerIntervalFromScaled (575994046984827877/1000000000000000000:ℚ) (4451063467859,4456403474811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3519975118626,3537111186799), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3688557441992,3705707801570)⟩,⟨powerIntervalFromScaled (289628636801309127/500000000000000000:ℚ) (4488113007438,4493442289649), powerIntervalFromScaled (613101869561514249/1000000000000000000:ℚ) (4878078979535,4883268597842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2594348821405,2610681056617), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097)⟩,⟨powerIntervalFromScaled (336713712974959127/500000000000000000:ℚ) (5598257302475,5603070087801), powerIntervalFromScaled (705664499283614249/1000000000000000000:ℚ) (5995836714977,6000381450700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (3939715463799,3956821109037), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4130630712860,4147652282267)⟩,⟨powerIntervalFromScaled (267531412766459127/500000000000000000:ℚ) (3994763966159,4000197368748), powerIntervalFromScaled (571127835044214249/1000000000000000000:ℚ) (4395996231043,4401351333354)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3688557441992,3705707801570), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3861364796380,3878492612038)⟩,⟨powerIntervalFromScaled (71972363689724689/125000000000000000:ℚ) (4448624310530,4453965007566), powerIntervalFromScaled (609391866033760039/1000000000000000000:ℚ) (4834828466030,4840035920387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2905250380955,2922001182996)⟩,⟨powerIntervalFromScaled (83928506552749689/125000000000000000:ℚ) (5573886471197,5578714357058), powerIntervalFromScaled (703502865275260039/1000000000000000000:ℚ) (5968906584655,5973470738989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4130630712860,4147652282267), powerIntervalFromScaled (69615561619/102789888000:ℚ) (4326386027208,4343278798049)⟩,⟨powerIntervalFromScaled (66162536364587189/125000000000000000:ℚ) (3931796029242,3937236447146), powerIntervalFromScaled (565184538946960039/1000000000000000000:ℚ) (4329037371425,4334409451380)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3861364796380,3878492612038), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4038410700340,4055478124192)⟩,⟨powerIntervalFromScaled (28564420264948109/50000000000000000:ℚ) (4397809797528,4403164418891), powerIntervalFromScaled (151167043840761227/250000000000000000:ℚ) (4779938445506,4785167710372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2905250380955,2922001182996), powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500)⟩,⟨powerIntervalFromScaled (33418396958408109/50000000000000000:ℚ) (5536651679830,5541502332084), powerIntervalFromScaled (175069904226386227/250000000000000000:ℚ) (5928822403145,5933415127815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69615561619/102789888000:ℚ) (4326386027208,4343278798049), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4526997068516,4543715137333)⟩,⟨powerIntervalFromScaled (26123235199243109/50000000000000000:ℚ) (3857517192942,3862963964227), powerIntervalFromScaled (139541513070061227/250000000000000000:ℚ) (4250387916487,4255777977628)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4038410700340,4055478124192), powerIntervalFromScaled (137623675727/205579776000:ℚ) (4219708432405,4236676619389)⟩,⟨powerIntervalFromScaled (35361735975736841/62500000000000000:ℚ) (4335818671076,4341189101015), powerIntervalFromScaled (299466527740402453/500000000000000000:ℚ) (4713564375930,4718818766808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3235042225210,3252067728583)⟩,⟨powerIntervalFromScaled (41515541543274341/62500000000000000:ℚ) (5486654940858,5491535579010), powerIntervalFromScaled (347998263630502453/500000000000000000:ℚ) (5875691370889,5880321346440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4526997068516,4543715137333), powerIntervalFromScaled (72581988989/102789888000:ℚ) (4732479217313,4748975518080)⟩,⟨powerIntervalFromScaled (32159867858918091/62500000000000000:ℚ) (3772162769718,3777614223180), powerIntervalFromScaled (275037209331602453/500000000000000000:ℚ) (4160284778974,4165692788403)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (137623675727/205579776000:ℚ) (4219708432405,4236676619389), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4405271040175,4422100162911)⟩,⟨powerIntervalFromScaled (279639585161962809/500000000000000000:ℚ) (4262830898833,4268218257704), powerIntervalFromScaled (7402361482292117/12500000000000000:ℚ) (4635891922981,4641173958049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3235042225210,3252067728583), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097)⟩,⟨powerIntervalFromScaled (329535978252662809/500000000000000000:ℚ) (5424029052100,5428946298307), powerIntervalFromScaled (8633194241285867/12500000000000000:ℚ) (5809651085903,5814326371102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72581988989/102789888000:ℚ) (4732479217313,4748975518080), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4942847583738,4959073905390)⟩,⟨powerIntervalFromScaled (252790898038012809/500000000000000000:ℚ) (3676005969920,3681459267800), powerIntervalFromScaled (6761398001157117/12500000000000000:ℚ) (4059001756185,4064426487282)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4405271040175,4422100162911), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4789241969507,4805669623547)⟩,⟨powerIntervalFromScaled (532373981523311193/1000000000000000000:ℚ) (3965342984962,3970779849759), powerIntervalFromScaled (594668104881800251/1000000000000000000:ℚ) (4664397008370,4669669120405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551)⟩,⟨powerIntervalFromScaled (634680562522911193/1000000000000000000:ℚ) (5132054642757,5137128228652), powerIntervalFromScaled (694488538712000251/1000000000000000000:ℚ) (5857021305946,5861664202803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4942847583738,4959073905390), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5378302118325,5393839352400)⟩,⟨powerIntervalFromScaled (473557008638011193/1000000000000000000:ℚ) (3339466313582,3344896052739), powerIntervalFromScaled (540910450525500251/1000000000000000000:ℚ) (4058986456310,4064411189653)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4789241969507,4805669623547), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5608912707219,5624017808013)⟩,⟨powerIntervalFromScaled (117927823238600363/250000000000000000:ℚ) (3320385823149,3325812767012), powerIntervalFromScaled (591517746496550551/1000000000000000000:ℚ) (4628184525712,4633469199328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551), powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990)⟩,⟨powerIntervalFromScaled (144608685839175363/250000000000000000:ℚ) (4478765067932,4484097098963), powerIntervalFromScaled (693896049539350551/1000000000000000000:ℚ) (5849691011422,5854338957410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5378302118325,5393839352400), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144)⟩,⟨powerIntervalFromScaled (100477897335325363/250000000000000000:ℚ) (2625093614771,2630299451365), powerIntervalFromScaled (532611731614750551/1000000000000000000:ℚ) (3967941623126,3973378195102)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5608912707219,5624017808013), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505)⟩,⟨powerIntervalFromScaled (55197092903948207/500000000000000000:ℚ) (394207424258,396100051434), powerIntervalFromScaled (283399364639162769/500000000000000000:ℚ) (4347190907791,4352558535411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (113127535704648207/500000000000000000:ℚ) (1129818686932,1133473825611), powerIntervalFromScaled (336841095914462769/500000000000000000:ℚ) (5601365134775,5606175983135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (248420855489962769/500000000000000000:ℚ) (3583140731400,3588592274585)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14701406752791,14727903995840)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10784387487/31250000000:ℚ) (2099095157351,2103954651271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16646192766721,16685879442261)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5408979442261/10000000000000:ℚ) (4058848756107,4064273509656)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14701406752791,14727903995840), powerIntervalFromScaled (15788353/12092928:ℚ) (17693896071378,17741140106104)⟩,⟨powerIntervalFromScaled (12763507051861841/62500000000000000:ℚ) (972080334573,975442414274), powerIntervalFromScaled (589175954057650551/1000000000000000000:ℚ) (4601324589651,4606618309755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16672281973936,16712153148517)⟩,⟨powerIntervalFromScaled (5855408401830591/62500000000000000:ℚ) (309850705441,311449392281), powerIntervalFromScaled (486277258298950551/1000000000000000000:ℚ) (3471906753314,3477351493225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16646192766721,16685879442261), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20055760563649,20121088374988)⟩,⟨powerIntervalFromScaled (24918419638924341/62500000000000000:ℚ) (2594322002106,2599512218234), powerIntervalFromScaled (827170780946050551/1000000000000000000:ℚ) (7569867224674,7572989662941)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17693896071378,17741140106104), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19301261001463,19360661687169)⟩,⟨powerIntervalFromScaled (224721168380175717/500000000000000000:ℚ) (3092944316506,3098325160215), powerIntervalFromScaled (167872705929486227/250000000000000000:ℚ) (5574651090209,5579478504694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16672281973936,16712153148517), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18336146868670,18388169166343)⟩,⟨powerIntervalFromScaled (173640463508075717/500000000000000000:ℚ) (2118584807807,2123460351257), powerIntervalFromScaled (143560392908836227/250000000000000000:ℚ) (4431206881871,4436552448991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20055760563649,20121088374988), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21887877161223,21968144641194)⟩,⟨powerIntervalFromScaled (342814392993725717/500000000000000000:ℚ) (5747713840872,5752430611061), powerIntervalFromScaled (233059779780111227/250000000000000000:ℚ) (9021686976926,9023062902471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19301261001463,19360661687169), powerIntervalFromScaled (9083191921/6424368000:ℚ) (20983275950610,21056072770352)⟩,⟨powerIntervalFromScaled (273293015540636957/500000000000000000:ℚ) (4121630505022,4127045332009), powerIntervalFromScaled (787242804976436511/1000000000000000000:ℚ) (7039816900566,7043478045363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18336146868670,18388169166343), powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102)⟩,⟨powerIntervalFromScaled (225037308900986957/500000000000000000:ℚ) (3099330874311,3104713342428), powerIntervalFromScaled (696648344051436511/1000000000000000000:ℚ) (5883767222394,5888391581531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21887877161223,21968144641194), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23805538752676,23902217405201)⟩,⟨powerIntervalFromScaled (402623823528636957/500000000000000000:ℚ) (7277316616383,7280743430717), powerIntervalFromScaled (1071857268461336511/1000000000000000000:ℚ) (11070166344051,11071836087534)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (20983275950610,21056072770352), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22740350180397,22827819216930)⟩,⟨powerIntervalFromScaled (641443575683076459/1000000000000000000:ℚ) (5212494270749,5217527181387), powerIntervalFromScaled (450504569073859753/500000000000000000:ℚ) (8581725408747,8583669897693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102), powerIntervalFromScaled (296642737/205579776:ℚ) (21918060854138,21998580684659)⟩,⟨powerIntervalFromScaled (551573114464376459/1000000000000000000:ℚ) (4176926844031,4182331754167), powerIntervalFromScaled (409042642460309753/500000000000000000:ℚ) (7448181554689,7451432667425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23805538752676,23902217405201), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25809216751735,25923820541017)⟩,⟨powerIntervalFromScaled (923669855889676459/1000000000000000000:ℚ) (8900268571798,8901804645217), powerIntervalFromScaled (605304635278209753/500000000000000000:ℚ) (13231543373216,13237040846947)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22740350180397,22827819216930), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23647158766500,23742453598846)⟩,⟨powerIntervalFromScaled (6068523104789617/7812500000000000:ℚ) (6902843329664,6906634254026), powerIntervalFromScaled (919249966413396429/1000000000000000000:ℚ) (8837848050853,8839465503821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21918060854138,21998580684659), powerIntervalFromScaled (296642737/201548800:ℚ) (22866858057654,22955408784652)⟩,⟨powerIntervalFromScaled (21704438274599093/31250000000000000:ℚ) (5857683181195,5862325621481), powerIntervalFromScaled (840545484993996429/1000000000000000000:ℚ) (7750138312085,7753064818973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25809216751735,25923820541017), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26843454991771,26967602026839)⟩,⟨powerIntervalFromScaled (16932150227294859/15625000000000000:ℚ) (11249182554492,11251147042065), powerIntervalFromScaled (1241764809212696429/1000000000000000000:ℚ) (13733416133518,13739880914907)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23647158766500,23742453598846), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24572879683912,24676332598515)⟩,⟨powerIntervalFromScaled (824574301624188077/1000000000000000000:ℚ) (7535027476269,7538187053018), powerIntervalFromScaled (194458152910352601/200000000000000000:ℚ) (9596070541700,9596656634838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22866858057654,22955408784652), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539)⟩,⟨powerIntervalFromScaled (746544230739588077/1000000000000000000:ℚ) (6512319573508,6516458148799), powerIntervalFromScaled (179612663210832601/200000000000000000:ℚ) (8540588113543,8542584084222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26843454991771,26967602026839), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27899367212652,28033451371315)⟩,⟨powerIntervalFromScaled (1144203924151288077/1000000000000000000:ℚ) (12181880415619,12185447576663), powerIntervalFromScaled (261600528366352601/200000000000000000:ℚ) (14819897132216,14828548126636)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24572879683912,24676332598515), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25042847161922,25150505070490)⟩,⟨powerIntervalFromScaled (178953085287152449/200000000000000000:ℚ) (8494609085684,8496662250349), powerIntervalFromScaled (976842920925756177/1000000000000000000:ℚ) (9662064585280,9662556613761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539), powerIntervalFromScaled (2076499159/1370531840:ℚ) (24330286803980,24431585671767)⟩,⟨powerIntervalFromScaled (164237553169932449/200000000000000000:ℚ) (7489663685237,7492871261480), powerIntervalFromScaled (904950981053456177/1000000000000000000:ℚ) (8636870131935,8638745151993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27899367212652,28033451371315), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28435468216983,28574670201904)⟩,⟨powerIntervalFromScaled (245482835861952449/200000000000000000:ℚ) (13501510611276,13507524969346), powerIntervalFromScaled (1319259434067156177/1000000000000000000:ℚ) (15007133549016,15016173511831)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25042847161922,25150505070490), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25517560505672,25629508087233)⟩,⟨powerIntervalFromScaled (459375073868635397/500000000000000000:ℚ) (8830798100130,8832424703430), powerIntervalFromScaled (1002360318968181591/1000000000000000000:ℚ) (10034600391592,10034651808701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1370531840:ℚ) (24330286803980,24431585671767), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24828854304392,24934592326354)⟩,⟨powerIntervalFromScaled (423747055971535397/500000000000000000:ℚ) (7844327251959,7847148910625), powerIntervalFromScaled (932868742880281591/1000000000000000000:ℚ) (9030628797128,9031992832666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28435468216983,28574670201904), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28977008192348,29121428337056)⟩,⟨powerIntervalFromScaled (629006126621685397/500000000000000000:ℚ) (13997482319904,14004467071563), powerIntervalFromScaled (1351552343950481591/1000000000000000000:ℚ) (15548387932414,15558571685907)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25517560505672,25629508087233), powerIntervalFromScaled (321269834621/205579776000:ℚ) (25997025549140,26113348011244)⟩,⟨powerIntervalFromScaled (7363877056961577/7812500000000000:ℚ) (9168849892278,9170028476050), powerIntervalFromScaled (256931169945188739/250000000000000000:ℚ) (10408804993779,10409423688144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24828854304392,24934592326354), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25332812728520,25443085873183)⟩,⟨powerIntervalFromScaled (6825825337211577/7812500000000000:ℚ) (8202867072281,8205274474951), powerIntervalFromScaled (240174616493663739/250000000000000000:ℚ) (9428665460804,9429487142820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28977008192348,29121428337056), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29523993855679,29673733106566)⟩,⟨powerIntervalFromScaled (5033285281088601/3906250000000000:ℚ) (14497625135934,14505614897170), powerIntervalFromScaled (345940797328238739/250000000000000000:ℚ) (16094292890394,16105658637777)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (25997025549140,26113348011244), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26481248082635,26602031157949)⟩,⟨powerIntervalFromScaled (120780283372871327/125000000000000000:ℚ) (9508606758000,9509316482474), powerIntervalFromScaled (1052934329013796409/1000000000000000000:ℚ) (10785008401832,10786217554742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25332812728520,25443085873183), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869)⟩,⟨powerIntervalFromScaled (112477623115121327/125000000000000000:ℚ) (8565125722305,8567091020304), powerIntervalFromScaled (988438617805796409/1000000000000000000:ℚ) (9830820211102,9831068681968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29523993855679,29673733106566), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30076431873397,30231591785746)⟩,⟨powerIntervalFromScaled (164867387204608827/125000000000000000:ℚ) (15001795022077,15010823846236), powerIntervalFromScaled (1415890391793496409/1000000000000000000:ℚ) (16644700168816,16657285531659)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26481248082635,26602031157949), powerIntervalFromScaled (326834869739/205579776000:ℚ) (26970233853496,27095563796446)⟩,⟨powerIntervalFromScaled (989746689719388487/1000000000000000000:ℚ) (9849915304001,9850135944525), powerIntervalFromScaled (215597526779332027/200000000000000000:ℚ) (11163052785930,11164874931206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26356930657001,26476564516833)⟩,⟨powerIntervalFromScaled (925838798238488487/1000000000000000000:ℚ) (8930950901427,8932446735667), powerIntervalFromScaled (203217541187072027/200000000000000000:ℚ) (10236582928865,10236938015416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30076431873397,30231591785746), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30634328862227,30795011596302)⟩,⟨powerIntervalFromScaled (1349265068795588487/1000000000000000000:ℚ) (15509851456610,15519952836117), powerIntervalFromScaled (289586482776452027/200000000000000000:ℚ) (17199464964063,17213306983536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (26970233853496,27095563796446), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27463988566774,27593952150246)⟩,⟨powerIntervalFromScaled (1013088097763314197/1000000000000000000:ℚ) (10192338151419,10192626207864), powerIntervalFromScaled (1102883001342436551/1000000000000000000:ℚ) (11542784279791,11545241306904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26356930657001,26476564516833), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26877104174939,27001564898346)⟩,⟨powerIntervalFromScaled (951757778113814197/1000000000000000000:ℚ) (9300195080949,9301194581432), powerIntervalFromScaled (1043644276152436551/1000000000000000000:ℚ) (10645879920804,10646868399966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30634328862227,30795011596302), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31197691389990,31363999707182)⟩,⟨powerIntervalFromScaled (1379497598636414197/1000000000000000000:ℚ) (16021657248703,16032864116914), powerIntervalFromScaled (1479887757036036551/1000000000000000000:ℚ) (17758445746779,17773580885031)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27463988566774,27593952150246), powerIntervalFromScaled (132403458431/82231910400:ℚ) (27712656048250,27844969152941)⟩,⟨powerIntervalFromScaled (16397572116456597/15625000000000000:ℚ) (10732678970814,10733804808495), powerIntervalFromScaled (1102395551671543001/1000000000000000000:ℚ) (11535310533229,11537754883697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26877104174939,27001564898346), powerIntervalFromScaled (3856355581/2418585600:ℚ) (27139222610574,27266133668196)⟩,⟨powerIntervalFromScaled (30961130508428819/31250000000000000:ℚ) (9864659745051,9864858858671), powerIntervalFromScaled (1044512003197043001/1000000000000000000:ℚ) (10658850765181,10659859703941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31197691389990,31363999707182), powerIntervalFromScaled (117110226731/68526592000:ℚ) (31481424270235,31650584101321)⟩,⟨powerIntervalFromScaled (22231482777731597/15625000000000000:ℚ) (16764099106049,16776952641219), powerIntervalFromScaled (1482957046509543001/1000000000000000000:ℚ) (17812433525966,17827694955670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (27712656048250,27844969152941), powerIntervalFromScaled (332399904857/205579776000:ℚ) (27962517885902,28097202397981)⟩,⟨powerIntervalFromScaled (530565919663372017/500000000000000000:ℚ) (10908250131746,10909656988700), powerIntervalFromScaled (1114581502544827481/1000000000000000000:ℚ) (11722609845722,11725374042468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2418585600:ℚ) (27139222610574,27266133668196), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27402696645684,27532082743543)⟩,⟨powerIntervalFromScaled (501894247779572017/500000000000000000:ℚ) (10055554735374,10055637377412), powerIntervalFromScaled (1058069537101027481/1000000000000000000:ℚ) (10862159340101,10863492014890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (31481424270235,31650584101321), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31766525976380,31938563235413)⟩,⟨powerIntervalFromScaled (719004330762622017/500000000000000000:ℚ) (17027031704438,17040480236613), powerIntervalFromScaled (1498717586288027481/1000000000000000000:ℚ) (18090473931319,18106389607014)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (27962517885902,28097202397981), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28213574781262,28350652650799)⟩,⟨powerIntervalFromScaled (268194421892208131/250000000000000000:ℚ) (11084096680838,11085789206696), powerIntervalFromScaled (1126726937144166521/1000000000000000000:ℚ) (11910236565367,11913325626338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27402696645684,27532082743543), powerIntervalFromScaled (66151330351/41115955200:ℚ) (27667527137354,27799413059454)⟩,⟨powerIntervalFromScaled (254198890886758131/250000000000000000:ℚ) (10247032829456,10247403788956), powerIntervalFromScaled (1071602978009666521/1000000000000000000:ℚ) (11066318695700,11067982151134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31766525976380,31938563235413), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32052997315990,32227937991108)⟩,⟨powerIntervalFromScaled (363294624154158131/250000000000000000:ℚ) (17290842495211,17304894078968), powerIntervalFromScaled (1514455471175066521/1000000000000000000:ℚ) (18369475028479,18386053598135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28213574781262,28350652650799), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28465827433342,28605320674107)⟩,⟨powerIntervalFromScaled (216876398382233547/200000000000000000:ℚ) (11260201330184,11262184098785), powerIntervalFromScaled (569415835642088789/500000000000000000:ℚ) (12098172876590,12101591741239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66151330351/41115955200:ℚ) (27667527137354,27799413059454), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420)⟩,⟨powerIntervalFromScaled (205955445504073547/200000000000000000:ℚ) (10439276297854,10439942075251), powerIntervalFromScaled (542556079307738789/500000000000000000:ℚ) (11271311634940,11273312852646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32052997315990,32227937991108), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32340839093718,32518709246908)⟩,⟨powerIntervalFromScaled (293664849076793547/200000000000000000:ℚ) (17555515395250,17570178015490), powerIntervalFromScaled (765085264282138789/500000000000000000:ℚ) (18649420306497,18666670346848)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28465827433342,28605320674107), powerIntervalFromScaled (673147362391/411159552000:ℚ) (28719276538654,28861207227923)⟩,⟨powerIntervalFromScaled (4383778343928521/4000000000000000:ℚ) (11436546999284,11438824508929), powerIntervalFromScaled (23017910457088657/20000000000000000:ℚ) (12286401169298,12290154698812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420), powerIntervalFromScaled (889928211/548212736:ℚ) (28201260902181,28338221135387)⟩,⟨powerIntervalFromScaled (4170933346334521/4000000000000000:ℚ) (10632268528548,10633235562991), powerIntervalFromScaled (21971938272016657/20000000000000000:ℚ) (11477121187632,11479467086320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32340839093718,32518709246908), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32630052111324,32810877878197)⟩,⟨powerIntervalFromScaled (5933783008078921/4000000000000000:ℚ) (17821034493236,17836316065325), powerIntervalFromScaled (30917251757636657/20000000000000000:ℚ) (18930293424984,18948223441636)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (28719276538654,28861207227923), powerIntervalFromScaled (13518597599/8223191040:ℚ) (28973922791227,29118313069586)⟩,⟨powerIntervalFromScaled (221493061053482991/200000000000000000:ℚ) (11613116810076,11615693483782), powerIntervalFromScaled (232583662355192889/200000000000000000:ℚ) (12474904034037,12478997011572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (28201260902181,28338221135387), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28470165873054,28609700747791)⟩,⟨powerIntervalFromScaled (211132748324022991/200000000000000000:ℚ) (10825993133707,10827267803154), powerIntervalFromScaled (222411415919292889/200000000000000000:ℚ) (11683730603867,11686428039405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32630052111324,32810877878197), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32920637167696,33104444757260)⟩,⟨powerIntervalFromScaled (299708572506882991/200000000000000000:ℚ) (18087384045643,18103292415551), powerIntervalFromScaled (312306296108672889/200000000000000000:ℚ) (19212078210195,19230696637744)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (28973922791227,29118313069586), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29229766882627,29376638953778)⟩,⟨powerIntervalFromScaled (44757759482863411/40000000000000000:ℚ) (11789894082154,11792774267919), powerIntervalFromScaled (587449929979685851/500000000000000000:ℚ) (12663664257340,12668101388264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28470165873054,28609700747791), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28740430695971,28882565305577)⟩,⟨powerIntervalFromScaled (42742731810171411/40000000000000000:ℚ) (11020433943159,11022022564479), powerIntervalFromScaled (562746247569635851/500000000000000000:ℚ) (11891123347706,11894179113203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32920637167696,33104444757260), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33212595058879,33399410753312)⟩,⟨powerIntervalFromScaled (60544616988739411/40000000000000000:ℚ) (18354548472881,18371091417321), powerIntervalFromScaled (788588519956385851/500000000000000000:ℚ) (19494758651260,19514073853405)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29229766882627,29376638953778), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29486809501975,29636185632547)⟩,⟨powerIntervalFromScaled (1130380470480716793/1000000000000000000:ℚ) (11966862328177,11970050299240), powerIntervalFromScaled (1186839991264043433/1000000000000000000:ℚ) (12852664817270,12857450729399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28740430695971,28882565305577), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237)⟩,⟨powerIntervalFromScaled (1081446851815116793/1000000000000000000:ℚ) (11215574998134,11217483827210), powerIntervalFromScaled (1138903000633043433/1000000000000000000:ℚ) (12099283091176,12102703917064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33212595058879,33399410753312), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33505926578090,33695776732516)⟩,⟨powerIntervalFromScaled (1528663288105916793/1000000000000000000:ℚ) (18622512355583,18639697582155), powerIntervalFromScaled (1592799101260943433/1000000000000000000:ℚ) (19778318896527,19798339166188)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29486809501975,29636185632547), powerIntervalFromScaled (684277432627/411159552000:ℚ) (29745051335970,29896953855323)⟩,⟨powerIntervalFromScaled (228354919265283927/200000000000000000:ℚ) (12144005249464,12147505204574), powerIntervalFromScaled (1198738531458258931/1000000000000000000:ℚ) (13041888879115,13047028122963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29285043257920,29432452923831)⟩,⟨powerIntervalFromScaled (218859853460243927/200000000000000000:ℚ) (11411400545307,11413635777146), powerIntervalFromScaled (1152288438309058931/1000000000000000000:ℚ) (12308193708498,12311986262622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33505926578090,33695776732516), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33800632515742,33993543558011)⟩,⟨powerIntervalFromScaled (308737260787583927/200000000000000000:ℚ) (18891260431008,18909095578345), powerIntervalFromScaled (1608397501727058931/1000000000000000000:ℚ) (20062743250055,20083476809494)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (29745051335970,29896953855323), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30004493068901,30158944368942)⟩,⟨powerIntervalFromScaled (576563103575800657/500000000000000000:ℚ) (12321306731766,12325122795447), powerIntervalFromScaled (1210595308181329437/1000000000000000000:ℚ) (13231319791266,13236816840293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29285043257920,29432452923831), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29559392669020,29709477809018)⟩,⟨powerIntervalFromScaled (553562699673300657/500000000000000000:ℚ) (11607895031082,11610462799929), powerIntervalFromScaled (1165648652188929437/1000000000000000000:ℚ) (12517839270584,12522010158297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33800632515742,33993543558011), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34096713659468,34292712089931)⟩,⟨powerIntervalFromScaled (779342162564400657/500000000000000000:ℚ) (19160777589590,19179270227506), powerIntervalFromScaled (1623972080280229437/1000000000000000000:ℚ) (20348016168214,20369471169159)⟩⟩])

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (205/256:ℚ) (6202330090586,6216124968335)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30004493068901,30158944368942), powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30134664110654,30290398217497)⟩,⟨powerIntervalFromScaled (234354622067186077/200000000000000000:ℚ) (12614317941051,12618664696036), powerIntervalFromScaled (1209234180889341759/1000000000000000000:ℚ) (13209529581018,13214985265503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29559392669020,29709477809018), powerIntervalFromScaled (136752301757/82231910400:ℚ) (29697078521321,29848510918118)⟩,⟨powerIntervalFromScaled (225452614069566077/200000000000000000:ℚ) (11918540703422,11921644244517), powerIntervalFromScaled (1165045450951441759/1000000000000000000:ℚ) (12508349761413,12512503410619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34096713659468,34292712089931), powerIntervalFromScaled (730842420401/411159552000:ℚ) (34245270178987,34442822263777)⟩,⟨powerIntervalFromScaled (316199033878526077/200000000000000000:ℚ) (19563942464025,19583429128177), powerIntervalFromScaled (1624476585517341759/1000000000000000000:ℚ) (20357278336379,20378756861051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6202330090586,6216124968335), powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154)⟩ ![
    ⟨⟨powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30134664110654,30290398217497), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30265135382668,30422157917660)⟩,⟨powerIntervalFromScaled (588726125675214787/500000000000000000:ℚ) (12703991374178,12708502574963), powerIntervalFromScaled (607547614890353683/500000000000000000:ℚ) (13303439876992,13309074212112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136752301757/82231910400:ℚ) (29697078521321,29848510918118), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29835105276352,29987891289085)⟩,⟨powerIntervalFromScaled (566846846208564787/500000000000000000:ℚ) (12018287298522,12021565440339), powerIntervalFromScaled (585834283461603683/500000000000000000:ℚ) (12612669095407,12617012835540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (730842420401/411159552000:ℚ) (34245270178987,34442822263777), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34394170794136,34593283185431)⟩,⟨powerIntervalFromScaled (794256429091864787/500000000000000000:ℚ) (19700388791954,19720214683636), powerIntervalFromScaled (816103878278903683/500000000000000000:ℚ) (20499381462553,20521221679718)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154), powerIntervalFromScaled (207/256:ℚ) (6333157917534,6346627563075)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30265135382668,30422157917660), powerIntervalFromScaled (1382467453049/822319104000:ℚ) (30395906969811,30554223562061)⟩,⟨powerIntervalFromScaled (47324827784255813/40000000000000000:ℚ) (12793696718808,12798373365142), powerIntervalFromScaled (24418914455786847/20000000000000000:ℚ) (13397391394359,13403205444483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29835105276352,29987891289085), powerIntervalFromScaled (137345587231/82231910400:ℚ) (29973473037547,30127619034810)⟩,⟨powerIntervalFromScaled (45604707358991813/40000000000000000:ℚ) (12118194146084,12121648402353), powerIntervalFromScaled (23565705401284847/20000000000000000:ℚ) (12717161659294,12721697091525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34394170794136,34593283185431), powerIntervalFromScaled (244602949257/137053184000:ℚ) (34543415602595,34744094961574)⟩,⟨powerIntervalFromScaled (63840969430127813/40000000000000000:ℚ) (19837020866970,19857187856274), powerIntervalFromScaled (32798657254812847/20000000000000000:ℚ) (20641686156227,20663890047092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6333157917534,6346627563075), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (1382467453049/822319104000:ℚ) (30395906969811,30554223562061), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30526978956802,30686595243177)⟩,⟨powerIntervalFromScaled (594389210486975307/500000000000000000:ℚ) (12883432021923,12888275104335), powerIntervalFromScaled (613392819557654177/500000000000000000:ℚ) (13491382122579,13497376942584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137345587231/82231910400:ℚ) (29973473037547,30127619034810), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971)⟩,⟨powerIntervalFromScaled (573267513873775307/500000000000000000:ℚ) (12218259369818,12221891246685), powerIntervalFromScaled (592447770797354177/500000000000000000:ℚ) (12821825535156,12826554252918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (244602949257/137053184000:ℚ) (34543415602595,34744094961574), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34693004701876,34895257698707)⟩,⟨powerIntervalFromScaled (801764642126175307/500000000000000000:ℚ) (19973836851204,19994346799640), powerIntervalFromScaled (823825942334154177/500000000000000000:ℚ) (20784190533511,20806760070549)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (209/256:ℚ) (6465447502508,6478575532792)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30526978956802,30686595243177), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (30658351428216,30819273053322)⟩,⟨powerIntervalFromScaled (149303176427847369/125000000000000000:ℚ) (12973195341104,12978205840918), powerIntervalFromScaled (1232614958065736307/1000000000000000000:ℚ) (13585410061669,13591586696960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971), powerIntervalFromScaled (9195924847/5482127360:ℚ) (30251231991189,30408117101043)⟩,⟨powerIntervalFromScaled (144118213319609869/125000000000000000:ℚ) (12318481104663,12322292100692), powerIntervalFromScaled (1191499362837836307/1000000000000000000:ℚ) (12926658816231,12931582405226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34693004701876,34895257698707), powerIntervalFromScaled (736775275141/411159552000:ℚ) (34842938189320,35046771503144)⟩,⟨powerIntervalFromScaled (201378498241272369/125000000000000000:ℚ) (20110834915607,20131689676116), powerIntervalFromScaled (1655364803047936307/1000000000000000000:ℚ) (20926892719291,20949829866247)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6465447502508,6478575532792), powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347)⟩ ![
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (30658351428216,30819273053322), powerIntervalFromScaled (695407502863/411159552000:ℚ) (30790024468480,30952257084654)⟩,⟨powerIntervalFromScaled (1200061647021271157/1000000000000000000:ℚ) (13062984744416,13068163633768), powerIntervalFromScaled (309608414763768837/250000000000000000:ℚ) (13679473222119,13685832708645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5482127360:ℚ) (30251231991189,30408117101043), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30390623389542,30548887646294)⟩,⟨powerIntervalFromScaled (1159349703318571157/1000000000000000000:ℚ) (12418857496647,12422849102832), powerIntervalFromScaled (299524178804768837/250000000000000000:ℚ) (13031659606772,13036779644980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736775275141/411159552000:ℚ) (34842938189320,35046771503144), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34993216162098,35198636481019)⟩,⟨powerIntervalFromScaled (1618520323131671157/1000000000000000000:ℚ) (20248013239853,20269214656812), powerIntervalFromScaled (415767899672893837/250000000000000000:ℚ) (21069790847163,21093097559061)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347), powerIntervalFromScaled (211/256:ℚ) (6599200955379,6611970824535)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (30790024468480,30952257084654), powerIntervalFromScaled (278719504657/164463820800:ℚ) (30921998161876,31085547429177)⟩,⟨powerIntervalFromScaled (241137421787202517/200000000000000000:ℚ) (13152798310311,13158146552166), powerIntervalFromScaled (1244241721603601291/1000000000000000000:ℚ) (13773569624777,13780112989046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30390623389542,30548887646294), powerIntervalFromScaled (138532158179/82231910400:ℚ) (30530356205867,30690006015786)⟩,⟨powerIntervalFromScaled (233149400208442517/200000000000000000:ℚ) (12519386702752,12523560402522), powerIntervalFromScaled (1204687580264501291/1000000000000000000:ℚ) (13136826021897,13142144079582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34993216162098,35198636481019), powerIntervalFromScaled (739741702511/411159552000:ℚ) (35143838717217,35350852738285)⟩,⟨powerIntervalFromScaled (325201255659562517/200000000000000000:ℚ) (20385370012254,20406919921488), powerIntervalFromScaled (1670772252514401291/1000000000000000000:ℚ) (21212883059328,21236561282483)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6599200955379,6611970824535), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (278719504657/164463820800:ℚ) (30921998161876,31085547429177), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31054272592543,31219144178734)⟩,⟨powerIntervalFromScaled (1211301778430166057/1000000000000000000:ℚ) (13242634127505,13248152675676), powerIntervalFromScaled (1250039125336265549/1000000000000000000:ℚ) (13867697300741,13874425559836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138532158179/82231910400:ℚ) (30530356205867,30690006015786), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30670430542644,30831472321379)⟩,⟨powerIntervalFromScaled (1172137582829266057/1000000000000000000:ℚ) (12620066890756,12624424159985), powerIntervalFromScaled (1211271939600765549/1000000000000000000:ℚ) (13242156187468,13247673827182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739741702511/411159552000:ℚ) (35143838717217,35350852738285), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35294805951512,35503420380713)⟩,⟨powerIntervalFromScaled (1633485833964266057/1000000000000000000:ℚ) (20522903429672,20544803658465), powerIntervalFromScaled (1678466745534165549/1000000000000000000:ℚ) (21356167506513,21380219178537)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (213/256:ℚ) (6734420368923,6746815369393)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31054272592543,31219144178734), powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31186847844472,31353047425015)⟩,⟨powerIntervalFromScaled (1216905636863220783/1000000000000000000:ℚ) (13332490294887,13338180094053), powerIntervalFromScaled (78489115623869773/62500000000000000:ℚ) (13961854291257,13968768452855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30670430542644,30831472321379), powerIntervalFromScaled (139125443653/82231910400:ℚ) (30810846502160,30973286674727)⟩,⟨powerIntervalFromScaled (1178521431873320783/1000000000000000000:ℚ) (12720896239115,12725438546129), powerIntervalFromScaled (76115610934569773/62500000000000000:ℚ) (13347648239938,13353367016532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35294805951512,35503420380713), powerIntervalFromScaled (247569376627/137053184000:ℚ) (35446117961654,35656339513895)⟩,⟨powerIntervalFromScaled (1640958972760120783/1000000000000000000:ℚ) (20660611697423,20682864064525), powerIntervalFromScaled (105384691179369773/62500000000000000:ℚ) (21499642347879,21524069397688)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6734420368923,6746815369393), powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911)⟩ ![
    ⟨⟨powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31186847844472,31353047425015), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31319724001514,31487257259556)⟩,⟨powerIntervalFromScaled (1222498665689477441/1000000000000000000:ℚ) (13422364921407,13428226907128), powerIntervalFromScaled (1261601875372522213/1000000000000000000:ℚ) (14056038647624,14063139710009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (139125443653/82231910400:ℚ) (30810846502160,30973286674727), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30951604186517,31115449187284)⟩,⟨powerIntervalFromScaled (1184898531458277441/1000000000000000000:ℚ) (12821872936813,12826601742400), powerIntervalFromScaled (1224421068145322213/1000000000000000000:ℚ) (13453300326233,13459221786862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247569376627/137053184000:ℚ) (35446117961654,35656339513895), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35597774844148,35809610243243)⟩,⟨powerIntervalFromScaled (1648425677407677441/1000000000000000000:ℚ) (20798493029203,20821099344839), powerIntervalFromScaled (1693837173741222213/1000000000000000000:ℚ) (21643305750940,21668110098763)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911), powerIntervalFromScaled (215/256:ℚ) (6871107819123,6883111082777)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31319724001514,31487257259556), powerIntervalFromScaled (82631034913/48371712000:ℚ) (31452901147374,31621773773734)⟩,⟨powerIntervalFromScaled (1228080846457720487/1000000000000000000:ℚ) (13512256125982,13518291224719), powerIntervalFromScaled (63368359072065927/50000000000000000:ℚ) (14150248431076,14157537383158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30951604186517,31115449187284), powerIntervalFromScaled (46572909709/27410636800:ℚ) (31092703697629,31257959970299)⟩,⟨powerIntervalFromScaled (1191268864958020487/1000000000000000000:ℚ) (12922995183240,12927911940658), powerIntervalFromScaled (61549290054890927/50000000000000000:ℚ) (13559110603608,13565236287739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35597774844148,35809610243243), powerIntervalFromScaled (745674557251/411159552000:ℚ) (35749776695331,35963232673989)⟩,⟨powerIntervalFromScaled (1655885930721120487/1000000000000000000:ℚ) (20936545646994,20959507712877), powerIntervalFromScaled (85075653573340927/50000000000000000:ℚ) (21787155891469,21812339448859)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6871107819123,6883111082777), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (31452901147374,31621773773734), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31586379365615,31756597058777)⟩,⟨powerIntervalFromScaled (308413040202457193/250000000000000000:ℚ) (13602162037387,13608371166519), powerIntervalFromScaled (1273121748223018413/1000000000000000000:ℚ) (14244481712706,14251959534038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46572909709/27410636800:ℚ) (31092703697629,31257959970299), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824)⟩,⟨powerIntervalFromScaled (299408103958832193/250000000000000000:ℚ) (13024261188059,13029367343042), powerIntervalFromScaled (1237543955827718413/1000000000000000000:ℚ) (13665077239537,13671408678956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (35749776695331,35963232673989), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35902123611377,36117206911190)⟩,⟨powerIntervalFromScaled (415834928901382193/250000000000000000:ℚ) (21074767780980,21098087390319), powerIntervalFromScaled (1709182733464318413/1000000000000000000:ℚ) (21931190953432,21956755623270)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (217/256:ℚ) (7009265365459,7020859864692)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31586379365615,31756597058777), powerIntervalFromScaled (1410292628639/822319104000:ℚ) (31720158739659,31891727205757)⟩,⟨powerIntervalFromScaled (309803147620011963/250000000000000000:ℚ) (13692080794163,13698464862006), powerIntervalFromScaled (639432777925992407/500000000000000000:ℚ) (14338736573353,14346404234146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824), powerIntervalFromScaled (140312014601/82231910400:ℚ) (31375928606842,31544026791707)⟩,⟨powerIntervalFromScaled (300997291910211963/250000000000000000:ℚ) (13125669171075,13130966161844), powerIntervalFromScaled (622047757223492407/500000000000000000:ℚ) (13771198411569,13777737130387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35902123611377,36117206911190), powerIntervalFromScaled (748640984621/411159552000:ℚ) (36054815688295,36271533059722)⟩,⟨powerIntervalFromScaled (417696753764061963/250000000000000000:ℚ) (21213157669469,21236836606980), powerIntervalFromScaled (858423070624242407/500000000000000000:ℚ) (22075409128888,22101356805397)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (7009265365459,7020859864692), powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954)⟩ ![
    ⟨⟨powerIntervalFromScaled (1410292628639/822319104000:ℚ) (31720158739659,31891727205757), powerIntervalFromScaled (706537573099/411159552000:ℚ) (31854239352785,32027164305592)⟩,⟨powerIntervalFromScaled (622381058647206687/500000000000000000:ℚ) (13782010544524,13788570450347), powerIntervalFromScaled (1284598584561754029/1000000000000000000:ℚ) (14433011103516,14440869564657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140312014601/82231910400:ℚ) (31375928606842,31544026791707), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31518054207843,31687583051598)⟩,⟨powerIntervalFromScaled (605169552006356687/500000000000000000:ℚ) (13227217362118,13232706619391), powerIntervalFromScaled (1250640459162354029/1000000000000000000:ℚ) (13877472307224,13884219821888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (36054815688295,36271533059722), powerIntervalFromScaled (375062099153/205579776000:ℚ) (36207853021931,36426211224287)⟩,⟨powerIntervalFromScaled (839113906079006687/500000000000000000:ℚ) (21351713558814,21375753600727), powerIntervalFromScaled (1724503276431254029/1000000000000000000:ℚ) (22219808617931,22246141186679)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954), powerIntervalFromScaled (219/256:ℚ) (7148895051188,7160063600005)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (31854239352785,32027164305592), powerIntervalFromScaled (1415857663757/822319104000:ℚ) (31988621288130,32162908449050)⟩,⟨powerIntervalFromScaled (250060144633907231/200000000000000000:ℚ) (13871949446257,13878686080301), powerIntervalFromScaled (645160407341928441/500000000000000000:ℚ) (14527303403256,14535353616325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31518054207843,31687583051598), powerIntervalFromScaled (5636212003/3289276416:ℚ) (31660522041400,31831488024950)⟩,⟨powerIntervalFromScaled (243336441735067231/200000000000000000:ℚ) (13328904000919,13334586947916), powerIntervalFromScaled (628589386136928441/500000000000000000:ℚ) (13983897123861,13990854943159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (36207853021931,36426211224287), powerIntervalFromScaled (250535803997/137053184000:ℚ) (36361235707966,36581241509409)⟩,⟨powerIntervalFromScaled (337132418016827231/200000000000000000:ℚ) (21490433703329,21514836617399), powerIntervalFromScaled (866077060359878441/500000000000000000:ℚ) (22364387628587,22391106966499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7148895051188,7160063600005), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (1415857663757/822319104000:ℚ) (31988621288130,32162908449050), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32123304628693,32298959726745)⟩,⟨powerIntervalFromScaled (1255828390111912799/1000000000000000000:ℚ) (13961895666630,13968809910127), powerIntervalFromScaled (324008056661770107/250000000000000000:ℚ) (14621611582108,14629854489392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3289276416:ℚ) (31660522041400,31831488024950), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31803332208502,31975741822016)⟩,⟨powerIntervalFromScaled (1223018465438912799/1000000000000000000:ℚ) (13430727336991,13436605389445), powerIntervalFromScaled (315927609043545107/250000000000000000:ℚ) (14090471068566,14097640693633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (36361235707966,36581241509409), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36514963841920,36736624019437)⟩,⟨powerIntervalFromScaled (1693089832095512799/1000000000000000000:ℚ) (21629316365213,21654083910732), powerIntervalFromScaled (434949663979070107/250000000000000000:ℚ) (22509144376757,22536252352121)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (221/256:ℚ) (7289998903623,7300724158698)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32123304628693,32298959726745), powerIntervalFromScaled (11371381591/6578552832:ℚ) (32258289457330,32435318229143)⟩,⟨powerIntervalFromScaled (630672550108542619/500000000000000000:ℚ) (14051847382305,14058940107493), powerIntervalFromScaled (325433200244150489/250000000000000000:ℚ) (14715933758988,14724370293504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31803332208502,31975741822016), powerIntervalFromScaled (47166195183/27410636800:ℚ) (31946484809956,32120344552852)⟩,⟨powerIntervalFromScaled (614673929098992619/500000000000000000:ℚ) (13532685629502,13538760195668), powerIntervalFromScaled (317558858336875489/250000000000000000:ℚ) (14197192358030,14204575282359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36514963841920,36736624019437), powerIntervalFromScaled (44386696433/24185856000:ℚ) (36669037519151,36892358858546)⟩,⟨powerIntervalFromScaled (850255510769892619/500000000000000000:ℚ) (21768359814468,21793493742274), powerIntervalFromScaled (436859215979225489/250000000000000000:ℚ) (22654077086128,22681575558607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7289998903623,7300724158698), powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175)⟩ ![
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (32258289457330,32435318229143), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32393575856760,32571984046556)⟩,⟨powerIntervalFromScaled (50674033426752097/40000000000000000:ℚ) (14141802779242,14149074849386), powerIntervalFromScaled (1307422518292937913/1000000000000000000:ℚ) (14810268062108,14818899147615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47166195183/27410636800:ℚ) (31946484809956,32120344552852), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32089979946388,32265296327319)⟩,⟨powerIntervalFromScaled (49426814837256097/40000000000000000:ℚ) (13634777147175,13641049627838), powerIntervalFromScaled (1276753746369237913/1000000000000000000:ℚ) (14304059218445,14311656927894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (36669037519151,36892358858546), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36823456834855,37048446130735)⟩,⟨powerIntervalFromScaled (68317025674036097/40000000000000000:ℚ) (21907562328835,21933064381319), powerIntervalFromScaled (1755068726710837913/1000000000000000000:ℚ) (22799183988106,22827074808742)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175), powerIntervalFromScaled (223/256:ℚ) (7432578934401,7442843396126)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32393575856760,32571984046556), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (32529163909560,32708957269148)⟩,⟨powerIntervalFromScaled (636172789369133553/500000000000000000:ℚ) (14231760052619,14239212322027), powerIntervalFromScaled (1313101359311077907/1000000000000000000:ℚ) (14904612628885,14913439179900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32089979946388,32265296327319), powerIntervalFromScaled (142091871023/82231910400:ℚ) (32233817718241,32410597255081)⟩,⟨powerIntervalFromScaled (620992993850533553/500000000000000000:ℚ) (13737000168167,13743471956650), powerIntervalFromScaled (1283265357904377907/1000000000000000000:ℚ) (14411069885385,14418883858184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36823456834855,37048446130735), powerIntervalFromScaled (757540266731/411159552000:ℚ) (36978221884067,37204885939831)⟩,⟨powerIntervalFromScaled (857666838273883553/500000000000000000:ℚ) (22046922193705,22072794104826), powerIntervalFromScaled (1762694226379377907/1000000000000000000:ℚ) (22944463321733,22972748332962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7432578934401,7442843396126), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (32529163909560,32708957269148), powerIntervalFromScaled (44680320361/25697472000:ℚ) (32665053698171,32846237986931)⟩,⟨powerIntervalFromScaled (159728663972898093/125000000000000000:ℚ) (14321717406734,14329350720778), powerIntervalFromScaled (1318769304839633631/1000000000000000000:ℚ) (14998965605854,15007988527676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142091871023/82231910400:ℚ) (32233817718241,32410597255081), powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607)⟩,⟨powerIntervalFromScaled (156036836581410593/125000000000000000:ℚ) (13839352979958,13846025462134), powerIntervalFromScaled (1289770250707233631/1000000000000000000:ℚ) (14518222603700,14526254310458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (36978221884067,37204885939831), powerIntervalFromScaled (23719483763/12848736000:ℚ) (37133332761663,37361678389487)⟩,⟨powerIntervalFromScaled (215341888654235593/125000000000000000:ℚ) (22186437702058,22212681197348), powerIntervalFromScaled (1770313345095233631/1000000000000000000:ℚ) (23089913333625,23118594369281)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (225/256:ℚ) (7576637139742,7586423153258)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (32665053698171,32846237986931), powerIntervalFromScaled (1432552769111/822319104000:ℚ) (32801245304894,32983826289771)⟩,⟨powerIntervalFromScaled (641651008623674299/500000000000000000:ℚ) (14411673054937,14419488250067), powerIntervalFromScaled (662213167890211971/500000000000000000:ℚ) (15093325148597,15102545337317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607), powerIntervalFromScaled (142685156497/82231910400:ℚ) (32522521569085,32702247008174)⟩,⟨powerIntervalFromScaled (627298235004074299/500000000000000000:ℚ) (13941833879247,13948708433546), powerIntervalFromScaled (648134203810361971/500000000000000000:ℚ) (14625515627415,14633766531130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (37133332761663,37361678389487), powerIntervalFromScaled (253502231367/137053184000:ℚ) (37288789562357,37518823583185)⟩,⟨powerIntervalFromScaled (865064961798274299/500000000000000000:ℚ) (22326107154384,22352723950962), powerIntervalFromScaled (888963032560911971/500000000000000000:ℚ) (23235532277898,23264611163222)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7576637139742,7586423153258), powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142)⟩ ![
    ⟨⟨powerIntervalFromScaled (1432552769111/822319104000:ℚ) (32801245304894,32983826289771), powerIntervalFromScaled (143533528667/82231910400:ℚ) (32937738811894,33121722267382)⟩,⟨powerIntervalFromScaled (644381838829612401/500000000000000000:ℚ) (14501625219525,14509623123292), powerIntervalFromScaled (665036216563317201/500000000000000000:ℚ) (15187689421639,15197107764160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142685156497/82231910400:ℚ) (32522521569085,32702247008174), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32667387848064,32848596051863)⟩,⟨powerIntervalFromScaled (630445652039162401/500000000000000000:ℚ) (14044441171837,14051519169254), powerIntervalFromScaled (651379905787367201/500000000000000000:ℚ) (14732947219608,14741418775675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (37288789562357,37518823583185), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37444592380708,37676321624232)⟩,⟨powerIntervalFromScaled (868759051702762401/500000000000000000:ℚ) (22465928858607,22492920665186), powerIntervalFromScaled (892766184405817201/500000000000000000:ℚ) (23381318416084,23410796967734)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142), powerIntervalFromScaled (227/256:ℚ) (7722175500705,7731465256919)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (32937738811894,33121722267382), powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33074534301197,33259926009334)⟩,⟨powerIntervalFromScaled (1294214275631901289/1000000000000000000:ℚ) (14591572131678,14599753562749), powerIntervalFromScaled (66785378898169587/50000000000000000:ℚ) (15282056598390,15291673972446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32667387848064,32848596051863), powerIntervalFromScaled (47759480657/27410636800:ℚ) (32812597162442,32995294685565)⟩,⟨powerIntervalFromScaled (1267179179248901289/1000000000000000000:ℚ) (14147173172539,14154455976647), powerIntervalFromScaled (65462222279324587/50000000000000000:ℚ) (14840515652332,14849209308549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37444592380708,37676321624232), powerIntervalFromScaled (763473121471/411159552000:ℚ) (37600741311112,37834172615769)⟩,⟨powerIntervalFromScaled (1744899632513301289/1000000000000000000:ℚ) (22605901130033,22633269646931), powerIntervalFromScaled (89656611930344587/50000000000000000:ℚ) (23527270017090,23557150043149)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7722175500705,7731465256919), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33074534301197,33259926009334), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33211631854693,33398437605046)⟩,⟨powerIntervalFromScaled (129965379386177287/100000000000000000:ℚ) (14681512031370,14689877799547), powerIntervalFromScaled (268266350293119571/200000000000000000:ℚ) (15376424861047,15386242135217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47759480657/27410636800:ℚ) (32812597162442,32995294685565), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32958149611767,33142343017977)⟩,⟨powerIntervalFromScaled (127346007998627287/100000000000000000:ℚ) (14250028205067,14257517172021), powerIntervalFromScaled (263144458551739571/200000000000000000:ℚ) (14948219206490,14957136403068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (37600741311112,37834172615769), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37757236447811,37992376660761)⟩,⟨powerIntervalFromScaled (175227449485327287/100000000000000000:ℚ) (22746022291257,22773769210409), powerIntervalFromScaled (360145131407419571/200000000000000000:ℚ) (23673385357096,23703668657084)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (229/256:ℚ) (7869195983439,7877971520021)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33211631854693,33398437605046), powerIntervalFromScaled (1443682839347/822319104000:ℚ) (33349031554138,33537257143793)⟩,⟨powerIntervalFromScaled (1305082215128051851/1000000000000000000:ℚ) (14771443167287,14779994073525), powerIntervalFromScaled (673472467448976601/500000000000000000:ℚ) (15470792400524,15480810434252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32958149611767,33142343017977), powerIntervalFromScaled (28774345489/16446382080:ℚ) (33104045295409,33289741157606)⟩,⟨powerIntervalFromScaled (1279733990835451851/1000000000000000000:ℚ) (14353004601932,14360701080484), powerIntervalFromScaled (661096668139626601/500000000000000000:ℚ) (15056056171748,15065198341317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37757236447811,37992376660761), powerIntervalFromScaled (766439548841/411159552000:ℚ) (37914077884886,38150933862008)⟩,⟨powerIntervalFromScaled (1759642674439851851/1000000000000000000:ℚ) (22886290672116,22914417677082), powerIntervalFromScaled (904156303359726601/500000000000000000:ℚ) (23819662719515,23850351084393)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7869195983439,7877971520021), powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148)⟩ ![
    ⟨⟨powerIntervalFromScaled (1443682839347/822319104000:ℚ) (33349031554138,33537257143793), powerIntervalFromScaled (723232678453/411159552000:ℚ) (33486733481148,33676384714700)⟩,⟨powerIntervalFromScaled (327624880573101047/250000000000000000:ℚ) (14861363796761,14870100633188), powerIntervalFromScaled (1352547109613567409/1000000000000000000:ℚ) (15565157416368,15575377059980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28774345489/16446382080:ℚ) (33104045295409,33289741157606), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33250284312564,33437489212768)⟩,⟨powerIntervalFromScaled (321500224104876047/250000000000000000:ℚ) (14456100704352,14464006035854), powerIntervalFromScaled (1328657559420367409/1000000000000000000:ℚ) (15164024846433,15173393414054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (37914077884886,38150933862008), powerIntervalFromScaled (383961381263/205579776000:ℚ) (38071265716265,38309844322137)⟩,⟨powerIntervalFromScaled (441751038841801047/250000000000000000:ℚ) (23026704609609,23055213375584), powerIntervalFromScaled (1815893070357267409/1000000000000000000:ℚ) (23966100394908,23997195607090)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148), powerIntervalFromScaled (231/256:ℚ) (8017700539421,8025943741789)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (33486733481148,33676384714700), powerIntervalFromScaled (289849574893/164463820800:ℚ) (33624737717209,33815820406750)⟩,⟨powerIntervalFromScaled (1315905698296996259/1000000000000000000:ℚ) (14951272185671,14960195735606), powerIntervalFromScaled (1358138257054082663/1000000000000000000:ℚ) (15659518116696,15669940211417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33250284312564,33437489212768), powerIntervalFromScaled (144465012919/82231910400:ℚ) (33396866762250,33585587291589)⟩,⟨powerIntervalFromScaled (1292260781438596259/1000000000000000000:ℚ) (14559314862144,14567430380563), powerIntervalFromScaled (1335114945537982663/1000000000000000000:ℚ) (15272123537442,15281719920612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (38071265716265,38309844322137), powerIntervalFromScaled (256468658737/137053184000:ℚ) (38228800035717,38469108143609)⟩,⟨powerIntervalFromScaled (1774358921808696259/1000000000000000000:ℚ) (23167262447836,23196154641661), powerIntervalFromScaled (1823467030739982663/1000000000000000000:ℚ) (24112696680936,24144200514297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8017700539421,8025943741789), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (289849574893/164463820800:ℚ) (33624737717209,33815820406750), powerIntervalFromScaled (10676694059/6046464000:ℚ) (33763044343668,33955564308778)⟩,⟨powerIntervalFromScaled (82581295385343429/62500000000000000:ℚ) (15041166608395,15050277646364), powerIntervalFromScaled (1363718358747833251/1000000000000000000:ℚ) (15753872718107,15764498096076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (33396866762250,33585587291589), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009)⟩,⟨powerIntervalFromScaled (81157101916849679/62500000000000000:ℚ) (14662645433638,14670972465563), powerIntervalFromScaled (1341565478070933251/1000000000000000000:ℚ) (15380350560148,15390176168809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (38228800035717,38469108143609), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38386680936856,38628725428714)⟩,⟨powerIntervalFromScaled (111356684876018429/62500000000000000:ℚ) (23307962537933,23337239818105), powerIntervalFromScaled (1831034470741433251/1000000000000000000:ℚ) (24259449882276,24291364102162)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (233/256:ℚ) (8167691105695,8175383707986)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (33763044343668,33955564308778), powerIntervalFromScaled (1454812909583/822319104000:ℚ) (33901653441739,34095616509475)⟩,⟨powerIntervalFromScaled (663342294500463383/500000000000000000:ℚ) (15131045347712,15140344639470), powerIntervalFromScaled (1369287396309907253/1000000000000000000:ℚ) (15848219445615,15859048929908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009), powerIntervalFromScaled (48352766131/27410636800:ℚ) (33691062354417,33882833951775)⟩,⟨powerIntervalFromScaled (652379714482613383/500000000000000000:ℚ) (14766090785581,14774630650232), powerIntervalFromScaled (1348009140539907253/1000000000000000000:ℚ) (15488704238298,15498760474847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38386680936856,38628725428714), powerIntervalFromScaled (772372403581/411159552000:ℚ) (38544908513141,38788696279578)⟩,⟨powerIntervalFromScaled (894524124159863383/500000000000000000:ℚ) (23448803238008,23478467254691), powerIntervalFromScaled (1838595373320207253/1000000000000000000:ℚ) (24406358310581,24438684673816)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8167691105695,8175383707986), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (1454812909583/822319104000:ℚ) (33901653441739,34095616509475), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34040565092504,34235977097388)⟩,⟨powerIntervalFromScaled (1332057269985376539/1000000000000000000:ℚ) (15220906694737,15230394997283), powerIntervalFromScaled (274969070288136109/200000000000000000:ℚ) (15942556532570,15953590937213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (33691062354417,33882833951775), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33838675694063,34031982748450)⟩,⟨powerIntervalFromScaled (1310998161253176539/1000000000000000000:ℚ) (14869649293037,14878403302275), powerIntervalFromScaled (270889183309376109/200000000000000000:ℚ) (15597182903930,15607471163225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (38544908513141,38788696279578), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38703482857878,38949020798157)⟩,⟨powerIntervalFromScaled (1796382777125576539/1000000000000000000:ℚ) (23589782913071,23619835308104), powerIntervalFromScaled (369229944303516109/200000000000000000:ℚ) (24553420284387,24586160539285)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (235/256:ℚ) (8319169605100,8326293191129)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34040565092504,34235977097388), powerIntervalFromScaled (1460377944701/822319104000:ℚ) (34179779376910,34376646160919)⟩,⟨powerIntervalFromScaled (1337418752379973799/1000000000000000000:ℚ) (15310748948857,15320427010456), powerIntervalFromScaled (1380392205925942337/1000000000000000000:ℚ) (16036882220601,16048122350591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33838675694063,34031982748450), powerIntervalFromScaled (145651583867/82231910400:ℚ) (33986632860572,34181481999410)⟩,⟨powerIntervalFromScaled (1317229812535873799/1000000000000000000:ℚ) (14973319339309,14982288797646), powerIntervalFromScaled (1360875789775042337/1000000000000000000:ℚ) (15705784897290,15716306566660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38703482857878,38949020798157), powerIntervalFromScaled (775338830951/411159552000:ℚ) (38862404064218,39109699086243)⟩,⟨powerIntervalFromScaled (1803710528917373799/1000000000000000000:ℚ) (23730899934990,23761342341899), powerIntervalFromScaled (1853697498458342337/1000000000000000000:ℚ) (24700634129091,24733790015461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8319169605100,8326293191129), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (1460377944701/822319104000:ℚ) (34179779376910,34376646160919), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34319296375771,34517623788328)⟩,⟨powerIntervalFromScaled (671384509761732757/500000000000000000:ℚ) (15400570417651,15410438977850), powerIntervalFromScaled (13859279416352781/10000000000000000:ℚ) (16131194759529,16142641410847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (33986632860572,34181481999410), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842)⟩,⟨powerIntervalFromScaled (661727183944832757/500000000000000000:ℚ) (15077099315845,15086285520453), powerIntervalFromScaled (13672987439866781/10000000000000000:ℚ) (15814508566727,15825265025981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (38862404064218,39109699086243), powerIntervalFromScaled (194205511159/102789888000:ℚ) (39021672225157,39270731245461)⟩,⟨powerIntervalFromScaled (905515744127132757/500000000000000000:ℚ) (23872152682414,23902986726423), powerIntervalFromScaled (18612386873485781/10000000000000000:ℚ) (24847998176851,24881571426012)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (237/256:ℚ) (8472137946499,8478673950693)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34319296375771,34517623788328), powerIntervalFromScaled (1465942979819/822319104000:ℚ) (34459116169771,34658910067732)⟩,⟨powerIntervalFromScaled (1348108054831401083/1000000000000000000:ℚ) (15490369416815,15500429206463), powerIntervalFromScaled (1391452540521856797/1000000000000000000:ℚ) (16225492407307,16237146366942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842), powerIntervalFromScaled (8602639373/4837171200:ℚ) (34283579066607,34481532292752)⟩,⟨powerIntervalFromScaled (1329671812463701083/1000000000000000000:ℚ) (15180987622143,15190391862862), powerIntervalFromScaled (1373714763023856797/1000000000000000000:ℚ) (15923352268623,15934344890057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (39021672225157,39270731245461), powerIntervalFromScaled (259435086107/137053184000:ℚ) (39181287433539,39432117377271)⟩,⟨powerIntervalFromScaled (1818345639770001083/1000000000000000000:ℚ) (24013539540710,24044766838747), powerIntervalFromScaled (1868773271475756797/1000000000000000000:ℚ) (24995510766551,25029503101334)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8472137946499,8478673950693), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (1465942979819/822319104000:ℚ) (34459116169771,34658910067732), powerIntervalFromScaled (734362748689/411159552000:ℚ) (34599238839459,34800505087104)⟩,⟨powerIntervalFromScaled (1353435841796319567/1000000000000000000:ℚ) (15580144270109,15590396011377), powerIntervalFromScaled (1396965984621654269/1000000000000000000:ℚ) (16319773429953,16331635475915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (34283579066607,34481532292752), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34432568301919,34632083548957)⟩,⟨powerIntervalFromScaled (1335882131479919567/1000000000000000000:ℚ) (15284982665675,15294606225027), powerIntervalFromScaled (1380123830806954269/1000000000000000000:ℚ) (16032314367301,16043544515709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (39181287433539,39432117377271), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39341249782058,39593857582970)⟩,⟨powerIntervalFromScaled (1825652968173119567/1000000000000000000:ℚ) (24155058901915,24186681062628), powerIntervalFromScaled (1876301234208254269/1000000000000000000:ℚ) (25143170243741,25177583378503)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (239/256:ℚ) (8626598024993,8632527733327)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (34599238839459,34800505087104), powerIntervalFromScaled (1471508014937/822319104000:ℚ) (34739664465254,34942408934277)⟩,⟨powerIntervalFromScaled (1358752363986347537/1000000000000000000:ℚ) (15669893309279,15680337715673), powerIntervalFromScaled (1402468256052500007/1000000000000000000:ℚ) (16414036101478,16426107002817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34432568301919,34632083548957), powerIntervalFromScaled (9789210321/5482127360:ℚ) (34581901755667,34782985687093)⟩,⟨powerIntervalFromScaled (1342085310232347537/1000000000000000000:ℚ) (15389082861805,15398927015000), powerIntervalFromScaled (1386525931334100007/1000000000000000000:ℚ) (16141393234943,16152862267624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39341249782058,39593857582970), powerIntervalFromScaled (781271685691/411159552000:ℚ) (39501559363254,39755951963688)⟩,⟨powerIntervalFromScaled (1832953458246247537/1000000000000000000:ℚ) (24296709164680,24328727788444), powerIntervalFromScaled (1883822558993600007/1000000000000000000:ℚ) (25290974960560,25325810601194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8626598024993,8632527733327), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (1471508014937/822319104000:ℚ) (34739664465254,34942408934277), powerIntervalFromScaled (92143158281/51394944000:ℚ) (34880393127445,35084621696943)⟩,⟨powerIntervalFromScaled (682028802522398461/500000000000000000:ℚ) (15759614873988,15770252650376), powerIntervalFromScaled (1407959337013864383/1000000000000000000:ℚ) (16508278703827,16520559220651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (34581901755667,34782985687093), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612)⟩,⟨powerIntervalFromScaled (674140667043048461/500000000000000000:ℚ) (15493286633696,15503352648641), powerIntervalFromScaled (1392921048680764383/1000000000000000000:ℚ) (16250587251511,16262296518276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (39501559363254,39755951963688), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39662216269515,39918400620394)⟩,⟨powerIntervalFromScaled (920123547422398461/500000000000000000:ℚ) (24438488734199,24470905413127), powerIntervalFromScaled (1891337229358964383/1000000000000000000:ℚ) (25438923275705,25474183119643)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (241/256:ℚ) (8782551722138,8787856273045)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (34880393127445,35084621696943), powerIntervalFromScaled (295414610011/164463820800:ℚ) (35021424906190,35227143462652)⟩,⟨powerIntervalFromScaled (273870309737897679/200000000000000000:ℚ) (15849307311759,15860139154382), powerIntervalFromScaled (17667990122320387/12500000000000000:ℚ) (16602499526806,16614990410301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612), powerIntervalFromScaled (147431440289/82231910400:ℚ) (34881601708169,35085843034781)⟩,⟨powerIntervalFromScaled (270894037695357679/200000000000000000:ℚ) (15597592412231,15607881549545), powerIntervalFromScaled (17491364587481637/12500000000000000:ℚ) (16359894804658,16371845647843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39662216269515,39918400620394), powerIntervalFromScaled (784238113061/411159552000:ℚ) (39823220593081,40081203653895)⟩,⟨powerIntervalFromScaled (369506772579297679/200000000000000000:ℚ) (24580396022155,24613212340106), powerIntervalFromScaled (23735565361374137/12500000000000000:ℚ) (25587013554358,25622699290588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8782551722138,8787856273045), powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286)⟩ ![
    ⟨⟨powerIntervalFromScaled (295414610011/164463820800:ℚ) (35021424906190,35227143462652), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35162759881516,35369974318814)⟩,⟨powerIntervalFromScaled (687317089356156533/500000000000000000:ℚ) (15938968977906,15949995574401), powerIntervalFromScaled (709453928363809939/500000000000000000:ℚ) (16696696868025,16709398860469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (34881601708169,35085843034781), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35031968401350,35237798456689)⟩,⟨powerIntervalFromScaled (680325929455106533/500000000000000000:ℚ) (15701998635939,15712512148955), powerIntervalFromScaled (702845135257559939/500000000000000000:ℚ) (16469314289661,16481508044132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (39823220593081,40081203653895), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39984572426038,40244361164832)⟩,⟨powerIntervalFromScaled (927406873700706533/500000000000000000:ℚ) (24722429446675,24755646979270), powerIntervalFromScaled (953173270664709939/500000000000000000:ℚ) (25735244168128,25771357477199)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286), powerIntervalFromScaled (243/256:ℚ) (8940000906155,8944661291429)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35162759881516,35369974318814), powerIntervalFromScaled (1482638085173/822319104000:ℚ) (35304398133321,35513114352698)⟩,⟨powerIntervalFromScaled (1379905478978443099/1000000000000000000:ℚ) (16028598235471,16039820264890), powerIntervalFromScaled (1424365260278924009/1000000000000000000:ℚ) (16790869032830,16803782867612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35031968401350,35237798456689), powerIntervalFromScaled (148024725763/82231910400:ℚ) (35182679701823,35390105185241)⟩,⟨powerIntervalFromScaled (1366826330961843099/1000000000000000000:ℚ) (15806503750915,15817242885697), powerIntervalFromScaled (1412064343533224009/1000000000000000000:ℚ) (16578844109335,16591282102501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39984572426038,40244361164832), powerIntervalFromScaled (262401513477/137053184000:ℚ) (40146271860327,40407873253689)⟩,⟨powerIntervalFromScaled (1862086733430643099/1000000000000000000:ℚ) (24864587432265,24898207746891), powerIntervalFromScaled (1913841150378024009/1000000000000000000:ℚ) (25883613495015,25920156049045)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8940000906155,8944661291429), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (1482638085173/822319104000:ℚ) (35304398133321,35513114352698), powerIntervalFromScaled (371355150683/205579776000:ℚ) (35446339741375,35656563651436)⟩,⟨powerIntervalFromScaled (1385165433425291253/1000000000000000000:ℚ) (16118193455156,16129611587983), powerIntervalFromScaled (285962280591481361/200000000000000000:ℚ) (16885014334247,16898140735887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (35182679701823,35390105185241), powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163)⟩,⟨powerIntervalFromScaled (1372993590275491253/1000000000000000000:ℚ) (15911106210733,15922072206083), powerIntervalFromScaled (283686274086021361/200000000000000000:ℚ) (16688482673962,16701166225778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (40146271860327,40407873253689), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40308318987736,40571740020785)⟩,⟨powerIntervalFromScaled (1869352806125891253/1000000000000000000:ℚ) (25006868409756,25040893065579), powerIntervalFromScaled (384265807978461361/200000000000000000:ℚ) (26032119919333,26069093382021)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (245/256:ℚ) (9098947432130,9102944497817)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (35446339741375,35656563651436), powerIntervalFromScaled (1488203120291/822319104000:ℚ) (35588584785317,35800322302019)⟩,⟨powerIntervalFromScaled (1390414026063174727/1000000000000000000:ℚ) (16207753015278,16219367913448), powerIntervalFromScaled (717623133679425611/500000000000000000:ℚ) (16979131092916,16992470777084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163), powerIntervalFromScaled (49539337079/27410636800:ℚ) (35485136511651,35695772984998)⟩,⟨powerIntervalFromScaled (1379153622563674727/1000000000000000000:ℚ) (16015804476385,16026998563851), powerIntervalFromScaled (712395667828375611/500000000000000000:ℚ) (16798228401209,16811158824190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40308318987736,40571740020785), powerIntervalFromScaled (790170967801/411159552000:ℚ) (40470713899906,40735961566281)⟩,⟨powerIntervalFromScaled (1876611950699274727/1000000000000000000:ℚ) (25149270816258,25183701364235), powerIntervalFromScaled (964405096892525611/500000000000000000:ℚ) (26180761831676,26218167858311)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9098947432130,9102944497817), powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379)⟩ ![
    ⟨⟨powerIntervalFromScaled (1488203120291/822319104000:ℚ) (35588584785317,35800322302019), powerIntervalFromScaled (29819712757/16446382080:ℚ) (35731133344661,35944390391301)⟩,⟨powerIntervalFromScaled (1395651240972872549/1000000000000000000:ℚ) (16297275301682,16309087618601), powerIntervalFromScaled (144066983615623203/100000000000000000:ℚ) (17073217637034,17086771310562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (35485136511651,35695772984998), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35636882214095,35849134267114)⟩,⟨powerIntervalFromScaled (1385306413606272549/1000000000000000000:ℚ) (16120597016194,16132020420082), powerIntervalFromScaled (143114422373753203/100000000000000000:ℚ) (16908079716061,16921258315289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790170967801/411159552000:ℚ) (40470713899906,40735961566281), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40633456688329,40900537990177)⟩,⟨powerIntervalFromScaled (1883864152431772549/1000000000000000000:ℚ) (25291793095091,25326631077979), powerIntervalFromScaled (193628459604383203/100000000000000000:ℚ) (26329537628851,26367377866321)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379), powerIntervalFromScaled (247/256:ℚ) (9259393142218,9262707589490)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (35731133344661,35944390391301), powerIntervalFromScaled (1493768155409/822319104000:ℚ) (35873985498791,36088768005998)⟩,⟨powerIntervalFromScaled (140087706230690219/100000000000000000:ℚ) (16386758707711,16398769088274), powerIntervalFromScaled (57843283683975611/40000000000000000:ℚ) (17167272302295,17181040663202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35636882214095,35849134267114), powerIntervalFromScaled (149211296711/82231910400:ℚ) (35788972910009,36002847277697)⟩,⟨powerIntervalFromScaled (139145194925030219/100000000000000000:ℚ) (16225482305745,16237136243129), powerIntervalFromScaled (57499600770771611/40000000000000000:ℚ) (17018035050745,17031463123878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40633456688329,40900537990177), powerIntervalFromScaled (793137395171/411159552000:ℚ) (40796547444352,41065469392313)⟩,⟨powerIntervalFromScaled (189110939667370219/100000000000000000:ℚ) (25434433695753,25469680648118), powerIntervalFromScaled (77750089229235611/40000000000000000:ℚ) (26478445713836,26516721800636)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9259393142218,9262707589490), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (1493768155409/822319104000:ℚ) (35873985498791,36088768005998), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36017141326964,36233455232687)⟩,⟨powerIntervalFromScaled (43940358571489573/31250000000000000:ℚ) (16476201634127,16488410714738), powerIntervalFromScaled (725741509006959179/500000000000000000:ℚ) (17261293431831,17275277169336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (35788972910009,36002847277697), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758)⟩,⟨powerIntervalFromScaled (43674694231545823/31250000000000000:ℚ) (16330458827816,16342344508547), powerIntervalFromScaled (721914353460509179/500000000000000000:ℚ) (17128092844662,17141771681943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (793137395171/411159552000:ℚ) (40796547444352,41065469392313), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40959986259171,41230755872371)⟩,⟨powerIntervalFromScaled (29661682325683849/15625000000000000:ℚ) (25577191073860,25612848522089), powerIntervalFromScaled (975606540991159179/500000000000000000:ℚ) (26627484495724,26666198061968)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (249/256:ℚ) (9421339865836,9423952251853)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36017141326964,36233455232687), powerIntervalFromScaled (88196070031/48371712000:ℚ) (36160600908310,36378452157809)⟩,⟨powerIntervalFromScaled (1411294461207189043/1000000000000000000:ℚ) (16565602489056,16578010897644), powerIntervalFromScaled (145687259680089619/100000000000000000:ℚ) (17355279376152,17369479170695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758), powerIntervalFromScaled (29960916437/16446382080:ℚ) (36094189666608,36311328904127)⟩,⟨powerIntervalFromScaled (1403721198063289043/1000000000000000000:ℚ) (16435525072300,16447643699017), powerIntervalFromScaled (145016027143269619/100000000000000000:ℚ) (17238251544306,17252182428573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40959986259171,41230755872371), powerIntervalFromScaled (265367940847/137053184000:ℚ) (41123773223839,41396397529875)⟩,⟨powerIntervalFromScaled (1905578954427889043/1000000000000000000:ℚ) (25720063691082,25756133153395), powerIntervalFromScaled (195866713400749619/100000000000000000:ℚ) (26776652389675,26815805057102)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9421339865836,9423952251853), powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530)⟩ ![
    ⟨⟨powerIntervalFromScaled (88196070031/48371712000:ℚ) (36160600908310,36378452157809), powerIntervalFromScaled (751057854043/411159552000:ℚ) (36304364321834,36523758867671)⟩,⟨powerIntervalFromScaled (141648600742677743/100000000000000000:ℚ) (16654959687937,16667568043979), powerIntervalFromScaled (365562702859160029/250000000000000000:ℚ) (17449228493104,17463645016364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (36094189666608,36311328904127), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36247315919062,36466097729460)⟩,⟨powerIntervalFromScaled (140984488325657743/100000000000000000:ℚ) (16540679536140,16553032304279), powerIntervalFromScaled (364121174403885029/250000000000000000:ℚ) (17348509603212,17362693809906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265367940847/137053184000:ℚ) (41123773223839,41396397529875), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41287908429261,41562394464190)⟩,⟨powerIntervalFromScaled (191280323897967743/100000000000000000:ℚ) (25863050015120,25899533001575), powerIntervalFromScaled (491528592772135029/250000000000000000:ℚ) (26925947816869,26965541198856)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530), powerIntervalFromScaled (251/256:ℚ) (9584789419849,9586680158617)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (36304364321834,36523758867671), powerIntervalFromScaled (300979645129/164463820800:ℚ) (36448431646412,36669375448439)⟩,⟨powerIntervalFromScaled (1421666097376319527/1000000000000000000:ℚ) (16744271653463,16757080567999), powerIntervalFromScaled (733808822485493997/500000000000000000:ℚ) (17543139147791,17557773062703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36247315919062,36466097729460), powerIntervalFromScaled (50132622553/27410636800:ℚ) (36400787548527,36621218702238)⟩,⟨powerIntervalFromScaled (1415961257099119527/1000000000000000000:ℚ) (16645920723257,16658508821062), powerIntervalFromScaled (731400985175443997/500000000000000000:ℚ) (17458865481879,17473304279053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41287908429261,41562394464190), powerIntervalFromScaled (799070249911/411159552000:ℚ) (41452391966197,41728746774525)⟩,⟨powerIntervalFromScaled (1920020508119019527/1000000000000000000:ℚ) (26006148519632,26043046532142), powerIntervalFromScaled (986777388789793997/500000000000000000:ℚ) (27075369204450,27115404906019)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9584789419849,9586680158617), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (300979645129/164463820800:ℚ) (36448431646412,36669375448439), powerIntervalFromScaled (376920185801/205579776000:ℚ) (36592802960798,36815301986146)⟩,⟨powerIntervalFromScaled (1426834715553433199/1000000000000000000:ℚ) (16833536815520,16846546891176), powerIntervalFromScaled (1472973080527648119/1000000000000000000:ℚ) (17637009712535,17651861673310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (36400787548527,36621218702238), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763)⟩,⟨powerIntervalFromScaled (1422070305764933199/1000000000000000000:ℚ) (16751247144485,16764071753017), powerIntervalFromScaled (1469112074589348119/1000000000000000000:ℚ) (17569317647697,17584012296026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (799070249911/411159552000:ℚ) (41452391966197,41728746774525), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41617223925262,41895454559932)⟩,⟨powerIntervalFromScaled (1927230747531933199/1000000000000000000:ℚ) (26149357684197,26186672216535), powerIntervalFromScaled (1980988337906248119/1000000000000000000:ℚ) (27224914985486,27265394603313)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (36592802960798,36815301986146), powerIntervalFromScaled (756622889161/411159552000:ℚ) (36882457873377,37108085275839)⟩,⟨powerIntervalFromScaled (284533987327357459/200000000000000000:ℚ) (16761596772440,16774444674317), powerIntervalFromScaled (1492971772217997071/1000000000000000000:ℚ) (17988950531147,18004626574414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763), powerIntervalFromScaled (296642737/161239040:ℚ) (36863275652960,37088695547399)⟩,⟨powerIntervalFromScaled (283770021121017459/200000000000000000:ℚ) (16695701222417,16708400979345), powerIntervalFromScaled (1491032799373997071/1000000000000000000:ℚ) (17954731569198,17970327034912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41617223925262,41895454559932), powerIntervalFromScaled (401759945483/205579776000:ℚ) (41947933471516,42229936951388)⟩,⟨powerIntervalFromScaled (385022406616637459/200000000000000000:ℚ) (26107250057673,26144441999770), powerIntervalFromScaled (2005156939772897071/1000000000000000000:ℚ) (27712933211424,27754869944750)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (36882457873377,37108085275839), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (716432893668737231/500000000000000000:ℚ) (16937887349804,16951133473803), powerIntervalFromScaled (751843776985034371/500000000000000000:ℚ) (18178434980231,18194558961401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36863275652960,37088695547399), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (715473782647887231/500000000000000000:ℚ) (16904675777655,16917846670733), powerIntervalFromScaled (751843776985034371/500000000000000000:ℚ) (18178434980231,18194558961401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (41947933471516,42229936951388), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42280037790059,42565842427857)⟩,⟨powerIntervalFromScaled (969706673575687231/500000000000000000:ℚ) (26391893919655,26429916519969), powerIntervalFromScaled (1010030427261984371/500000000000000000:ℚ) (28015245388735,28058091188532)⟩⟩])

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T3Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T3Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T3Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T3Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T3Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T3Pack4Fast.wy smallRowParametersB4T3Pack4Fast.wz smallRowParametersB4T3Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5058991273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4485871273129/8000000000000:ℚ)):ℝ)*|v|^p+(((201851/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5307101273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4350021273129/8000000000000:ℚ)):ℝ)*|v|^p+(((98829/500000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB4T2Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB4T3Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
