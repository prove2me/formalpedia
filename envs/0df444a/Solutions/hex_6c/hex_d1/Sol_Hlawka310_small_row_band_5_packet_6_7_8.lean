-- Prove2me | solution 1 for Hlawka310.small_row_band_5_packet_6_7_8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:57:36.167713+00:00
-- url     : https://prove2.me/submissions/0d449f09-0df7-4eed-aaaa-4ddbe9e84a47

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

def smallRowParametersB5T6Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(5750663273129/8000000000000:ℚ),(4876231273129/8000000000000:ℚ),(79067/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (747574441/6424368000:ℚ) (95979816361,98066725524)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132843300531299853/250000000000000000:ℚ) (3959848357021,3965243448410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (367153283706,372813509804)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (95979816361,98066725524), powerIntervalFromScaled (2978362567/12848736000:ℚ) (425258559273,431520956668)⟩,⟨powerIntervalFromScaled (477002704394994543/1000000000000000000:ℚ) (3380614510281,3386007357556), powerIntervalFromScaled (709499352652680397/1000000000000000000:ℚ) (6048216853628,6052688191191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (367153283706,372813509804), powerIntervalFromScaled (2782517559/8565824000:ℚ) (881463911519,891431237714)⟩,⟨powerIntervalFromScaled (431011676290394543/1000000000000000000:ℚ) (2913962347647,2919248034289), powerIntervalFromScaled (682382005918180397/1000000000000000000:ℚ) (5712564087580,5717267025366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216), powerIntervalFromScaled (296642737/856582400:ℚ) (1012146731767,1022936867860)⟩,⟨powerIntervalFromScaled (417861113275794543/1000000000000000000:ℚ) (2784631623926,2789868856986), powerIntervalFromScaled (676938717094780397/1000000000000000000:ℚ) (5645924939547,5650670464485)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/12848736000:ℚ) (425258559273,431520956668), powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951)⟩,⟨powerIntervalFromScaled (61428789878131787/100000000000000000:ℚ) (4897115120571,4902256324989), powerIntervalFromScaled (416418219257113229/500000000000000000:ℚ) (7649107245734,7652120671772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (881463911519,891431237714), powerIntervalFromScaled (927505853/2141456000:ℚ) (1640862566348,1654649957005)⟩,⟨powerIntervalFromScaled (55170741817591787/100000000000000000:ℚ) (4183823861582,4189185339997), powerIntervalFromScaled (393607951644813229/500000000000000000:ℚ) (7043125409382,7046754869185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1012146731767,1022936867860), powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942)⟩,⟨powerIntervalFromScaled (52729770758221787/100000000000000000:ℚ) (3915430773647,3920830351391), powerIntervalFromScaled (387073810632413229/500000000000000000:ℚ) (6872486819548,6876276206780)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951), powerIntervalFromScaled (19329518693/51394944000:ℚ) (1209621197611,1221508187914)⟩,⟨powerIntervalFromScaled (751456397662981199/1000000000000000000:ℚ) (6579374648268,6583424137441), powerIntervalFromScaled (806393881142941439/1000000000000000000:ℚ) (7295932647562,7299314052033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1640862566348,1654649957005), powerIntervalFromScaled (927505853/2015488000:ℚ) (1870435407097,1885008663711)⟩,⟨powerIntervalFromScaled (685106350083281199/1000000000000000000:ℚ) (5746009791295,5750690923726), powerIntervalFromScaled (744109620748141439/1000000000000000000:ℚ) (6485346153141,6489475058993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942), powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805)⟩,⟨powerIntervalFromScaled (657298344073881199/1000000000000000000:ℚ) (5407554784457,5412443089353), powerIntervalFromScaled (719782754383241439/1000000000000000000:ℚ) (6177083907353,6181458972962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (19329518693/51394944000:ℚ) (1209621197611,1221508187914), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1419066663407,1431952825502)⟩,⟨powerIntervalFromScaled (763331202863539571/1000000000000000000:ℚ) (6732260768821,6736176929588), powerIntervalFromScaled (204405793944811877/250000000000000000:ℚ) (7445266706134,7448495511357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1870435407097,1885008663711), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2116224099825,2131493711136)⟩,⟨powerIntervalFromScaled (693377114300139571/1000000000000000000:ℚ) (5847925486092,5852538417071), powerIntervalFromScaled (187885438707661877/250000000000000000:ℚ) (6580469623744,6584518176420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805), powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814)⟩,⟨powerIntervalFromScaled (661932914032339571/1000000000000000000:ℚ) (5463508713401,5468364864439), powerIntervalFromScaled (180952830041061877/250000000000000000:ℚ) (6227802707275,6232138795294)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1419066663407,1431952825502), powerIntervalFromScaled (437175413/1007744000:ℚ) (1646568857388,1660377509259)⟩,⟨powerIntervalFromScaled (192744444253749551/250000000000000000:ℚ) (6831297359585,6835124424457), powerIntervalFromScaled (164930146565367413/200000000000000000:ℚ) (7539210792049,7542341339937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2116224099825,2131493711136), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2378377692901,2394244021780)⟩,⟨powerIntervalFromScaled (174397781440724551/250000000000000000:ℚ) (5900070508568,5904647532649), powerIntervalFromScaled (150986997837007413/200000000000000000:ℚ) (6624045399806,6628056466784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580)⟩,⟨powerIntervalFromScaled (165567695745724551/250000000000000000:ℚ) (5467595007166,5472448776935), powerIntervalFromScaled (144712115110007413/200000000000000000:ℚ) (6224642044289,6228980579064)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1646568857388,1660377509259), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1767154205262,1781391144453)⟩,⟨powerIntervalFromScaled (393480133489237971/500000000000000000:ℚ) (7039774725956,7043407385034), powerIntervalFromScaled (407494455988914879/500000000000000000:ℚ) (7410148468600,7413413558715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2378377692901,2394244021780), powerIntervalFromScaled (36172728267/68526592000:ℚ) (2515636025074,2531760291701)⟩,⟨powerIntervalFromScaled (355961676126837971/500000000000000000:ℚ) (6078515603023,6082964664922), powerIntervalFromScaled (370904014213264879/500000000000000000:ℚ) (6455977498432,6460130800172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2888595605356,2905250380958)⟩,⟨powerIntervalFromScaled (337287171663987971/500000000000000000:ℚ) (5617056663741,5621820279717), powerIntervalFromScaled (353273507707964879/500000000000000000:ℚ) (6011379143932,6015877264228)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1767154205262,1781391144453), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1892327896524,1906968989160)⟩,⟨powerIntervalFromScaled (196887677829155433/250000000000000000:ℚ) (7047514580046,7051139845475), powerIntervalFromScaled (40771264154646061/50000000000000000:ℚ) (7415962232195,7419221332255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36172728267/68526592000:ℚ) (2515636025074,2531760291701), powerIntervalFromScaled (927505853/1713164800:ℚ) (2657038427729,2673392099813)⟩,⟨powerIntervalFromScaled (177727100062830433/250000000000000000:ℚ) (6065823375563,6070281795857), powerIntervalFromScaled (37028855055586061/50000000000000000:ℚ) (6440288063359,6444454317620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2888595605356,2905250380958), powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541)⟩,⟨powerIntervalFromScaled (167867502994630433/250000000000000000:ℚ) (5579225148880,5584012142840), powerIntervalFromScaled (35164057154176061/50000000000000000:ℚ) (5970712637182,5975239938823)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1892327896524,1906968989160), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2022113253804,2037132789929)⟩,⟨powerIntervalFromScaled (787091376007806601/1000000000000000000:ℚ) (7041493138673,7045124157281), powerIntervalFromScaled (814813191898562821/1000000000000000000:ℚ) (7407807762343,7411075262251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2657038427729,2673392099813), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2802601723433,2819155106717)⟩,⟨powerIntervalFromScaled (708889144329006601/1000000000000000000:ℚ) (6040597139372,6045074043919), powerIntervalFromScaled (738342138778062821/1000000000000000000:ℚ) (6411832168736,6416021771640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3218105855212,3235042225213)⟩,⟨powerIntervalFromScaled (667300432479406601/1000000000000000000:ℚ) (5528539699227,5533357423225), powerIntervalFromScaled (698949797162462821/1000000000000000000:ℚ) (5916914281588,5921479562177)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2022113253804,2037132789929), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2156532996363,2171903724102)⟩,⟨powerIntervalFromScaled (785583753104266599/1000000000000000000:ℚ) (7021741148488,7025390986001), powerIntervalFromScaled (813154308599019341/1000000000000000000:ℚ) (7385721926826,7389012110929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2802601723433,2819155106717), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2952342385042,2969064643627)⟩,⟨powerIntervalFromScaled (705867661151766599/1000000000000000000:ℚ) (6002912636099,6007416865158), powerIntervalFromScaled (735105461636119341/1000000000000000000:ℚ) (6370693271713,6374916301838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3218105855212,3235042225213), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876)⟩,⟨powerIntervalFromScaled (662067455326866599/1000000000000000000:ℚ) (5465135782086,5469990985495), powerIntervalFromScaled (693555048458219341/1000000000000000000:ℚ) (5850124306023,5854735736651)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2156532996363,2171903724102), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2295609273266,2311302431276)⟩,⟨powerIntervalFromScaled (783029518695931053/1000000000000000000:ℚ) (6988317299019,6991998795485), powerIntervalFromScaled (202612628192628721/250000000000000000:ℚ) (7349769367209,7353096270382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2952342385042,2969064643627), powerIntervalFromScaled (39882751679/68526592000:ℚ) (3106276551247,3123135727085)⟩,⟨powerIntervalFromScaled (701846189115031053/1000000000000000000:ℚ) (5952872382025,5957412357209), powerIntervalFromScaled (182717393475653721/250000000000000000:ℚ) (6316981360314,6321247446221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3566802472822,3583866644342)⟩,⟨powerIntervalFromScaled (655773097389331053/1000000000000000000:ℚ) (5389180262559,5394078941285), powerIntervalFromScaled (171774789241578721/250000000000000000:ℚ) (5770513916700,5775178891771)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2295609273266,2311302431276), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2439363693833,2455349042172)⟩,⟨powerIntervalFromScaled (389715270356955499/500000000000000000:ℚ) (6941308308803,6945033934532), powerIntervalFromScaled (32268156110855221/40000000000000000:ℚ) (7300042597240,7303419861537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39882751679/68526592000:ℚ) (3106276551247,3123135727085), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3264420041074,3281383072689)⟩,⟨powerIntervalFromScaled (348413568831105499/500000000000000000:ℚ) (5890605864305,5895189456165), powerIntervalFromScaled (29025486998931221/40000000000000000:ℚ) (6250833155708,6255151344181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3566802472822,3583866644342), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082)⟩,⟨powerIntervalFromScaled (324209775511455499/500000000000000000:ℚ) (5300871920824,5305819166879), powerIntervalFromScaled (27183383312631221/40000000000000000:ℚ) (5678285791528,5683010779033)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2439363693833,2455349042172), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2740990870336,2757464110799)⟩,⟨powerIntervalFromScaled (94931099727382743/125000000000000000:ℚ) (6682152847564,6686113273650), powerIntervalFromScaled (405468582394187381/500000000000000000:ℚ) (7356236301800,7359556619173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3264420041074,3281383072689), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3593396749819,3610463984142)⟩,⟨powerIntervalFromScaled (84268601310595243/125000000000000000:ℚ) (5611866029334,5616632875071), powerIntervalFromScaled (364215765032137381/500000000000000000:ℚ) (6286132006411,6290422518478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4126141443505,4143086491934)⟩,⟨powerIntervalFromScaled (77610819963195243/125000000000000000:ℚ) (4974379223694,4979486976464), powerIntervalFromScaled (340017178347687381/500000000000000000:ℚ) (5683792687660,5688514153264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2740990870336,2757464110799), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3061577616856,3078400756611)⟩,⟨powerIntervalFromScaled (5968831120147887/8000000000000000:ℚ) (6510827513134,6514935093917), powerIntervalFromScaled (199282751831345163/250000000000000000:ℚ) (7173474597899,7176977792913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3593396749819,3610463984142), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3939393164063,3956419551255)⟩,⟨powerIntervalFromScaled (5266416084432687/8000000000000000:ℚ) (5419656698258,5424538120580), powerIntervalFromScaled (177972604844270163/250000000000000000:ℚ) (6078103637013,6082553003279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4126141443505,4143086491934), powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716)⟩,⟨powerIntervalFromScaled (4799489260063887/8000000000000000:ℚ) (4730402306411,4735609550385), powerIntervalFromScaled (164653987502120163/250000000000000000:ℚ) (5423443850360,5428323110703)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3061577616856,3078400756611), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4536548075956,4553179285496)⟩,⟨powerIntervalFromScaled (153781003724328061/250000000000000000:ℚ) (4906883993434,4912021066718), powerIntervalFromScaled (647119184441413/800000000000000:ℚ) (7329163701945,7332511533773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3939393164063,3956419551255), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5495843947040,5511095502471)⟩,⟨powerIntervalFromScaled (129833098299953061/250000000000000000:ℚ) (3829080012465,3834486185164), powerIntervalFromScaled (576893940664853/800000000000000:ℚ) (6193872554601,6198234785541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6310638945743,6324102783559)⟩,⟨powerIntervalFromScaled (109507916272753061/250000000000000000:ℚ) (2983759959980,2989068265148), powerIntervalFromScaled (530170665711093/800000000000000:ℚ) (5472948803304,5477799446385)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4536548075956,4553179285496), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (337017596202312769/500000000000000000:ℚ) (5610480377759,5615248084496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5495843947040,5511095502471), powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001)⟩,⟨powerIntervalFromScaled (380411658936783307/1000000000000000000:ℚ) (2426738816477,2431794562744), powerIntervalFromScaled (289052802648112769/500000000000000000:ℚ) (4480359322215,4485649331570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6310638945743,6324102783559), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (248313052712962769/500000000000000000:ℚ) (3586310912217,3591720075642)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141)⟩,⟨powerIntervalFromScaled (396027004859/10000000000000:ℚ) (88207147649,88822567013), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001), powerIntervalFromScaled (927505853/856582400:ℚ) (11865257043272,11874699442669)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (112903050065721939/250000000000000000:ℚ) (3120265555240,3125611208284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (123427550420095163/250000000000000000:ℚ) (3555502477357,3560910326139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11865257043272,11874699442669), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17559689411049,17605733256078)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (144105854991695163/250000000000000000:ℚ) (4461271452609,4466566951897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694), powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (209359997684720163/250000000000000000:ℚ) (7711133216405,7714079512894)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214), powerIntervalFromScaled (34137785149/25697472000:ℚ) (18415843660024,18468221250317)⟩,⟨powerIntervalFromScaled (109424751620629061/500000000000000000:ℚ) (1079534498831,1083072180692), powerIntervalFromScaled (233402209736613229/500000000000000000:ℚ) (3275248394081,3280625825492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17559689411049,17605733256078), powerIntervalFromScaled (927505853/685265920:ℚ) (19170510540584,19228626079955)⟩,⟨powerIntervalFromScaled (150486773816679061/500000000000000000:ℚ) (1721802616396,1726260196236), powerIntervalFromScaled (271422451218513229/500000000000000000:ℚ) (4085725099215,4091103525709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799), powerIntervalFromScaled (296642737/205579776:ℚ) (21998580684656,22079396318858)⟩,⟨powerIntervalFromScaled (280008711319179061/500000000000000000:ℚ) (4276475369266,4281817735468), powerIntervalFromScaled (413960963163663229/500000000000000000:ℚ) (7583067329051,7586151417056)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (34137785149/25697472000:ℚ) (18415843660024,18468221250317), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20179190350068,20245191725271)⟩,⟨powerIntervalFromScaled (30337677987881787/100000000000000000:ℚ) (1741982908251,1746462823341), powerIntervalFromScaled (571401569686995433/1000000000000000000:ℚ) (4404442361558,4409753493202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19170510540584,19228626079955), powerIntervalFromScaled (12057576089/8565824000:ℚ) (20857168920198,20928604314861)⟩,⟨powerIntervalFromScaled (37884346793481787/100000000000000000:ℚ) (2412096040747,2417142781559), powerIntervalFromScaled (639742828645995433/1000000000000000000:ℚ) (5197271349858,5202272816018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21998580684656,22079396318858), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945)⟩,⟨powerIntervalFromScaled (66165048234201787/100000000000000000:ℚ) (5460093639678,5464951777392), powerIntervalFromScaled (950023147554395433/1000000000000000000:ℚ) (9276368555325,9277392706345)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20179190350068,20245191725271), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22029039268575,22110109084834)⟩,⟨powerIntervalFromScaled (96587572314630457/250000000000000000:ℚ) (2482444191040,2487533015899), powerIntervalFromScaled (674728242772180397/1000000000000000000:ℚ) (5618934298739,5623696744661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (20857168920198,20928604314861), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22620112121419,22706153321868)⟩,⟨powerIntervalFromScaled (113537036567880457/250000000000000000:ℚ) (3145969761175,3151321452763), powerIntervalFromScaled (734332666475580397/1000000000000000000:ℚ) (6360883309739,6365114253392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102)⟩,⟨powerIntervalFromScaled (190459266401330457/250000000000000000:ℚ) (6712962751333,6716896025029), powerIntervalFromScaled (1070966318098980397/1000000000000000000:ℚ) (11055055083324,11056687308486)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22029039268575,22110109084834), powerIntervalFromScaled (25230546241/17131648000:ℚ) (22986568734829,23075728625638)⟩,⟨powerIntervalFromScaled (260401281617302347/500000000000000000:ℚ) (3844971859170,3850377031131), powerIntervalFromScaled (33894429238781021/50000000000000000:ℚ) (5657535752052,5662273939581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22620112121419,22706153321868), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23530326429514,23624164288570)⟩,⟨powerIntervalFromScaled (289954924259502347/500000000000000000:ℚ) (4500860922651,4506144902390), powerIntervalFromScaled (36636607553441021/50000000000000000:ℚ) (6340581429566,6344828679789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27001564898343,27126601966269)⟩,⟨powerIntervalFromScaled (456803020481852347/500000000000000000:ℚ) (8760064769663,8761769334503), powerIntervalFromScaled (54148795941936021/50000000000000000:ℚ) (11236887213708,11238816153976)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (25230546241/17131648000:ℚ) (22986568734829,23075728625638), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23965921495326,24063549390898)⟩,⟨powerIntervalFromScaled (563431673544694543/1000000000000000000:ℚ) (4314728467733,4320062079066), powerIntervalFromScaled (726081453038663229/1000000000000000000:ℚ) (6256441144995,6260754955987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23530326429514,23624164288570), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24459773308762,24561743019527)⟩,⟨powerIntervalFromScaled (617807443013194543/1000000000000000000:ℚ) (4938277888431,4943401492464), powerIntervalFromScaled (775900815901563229/1000000000000000000:ℚ) (6895301843881,6899070205162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27001564898343,27126601966269), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394)⟩,⟨powerIntervalFromScaled (964931289896094543/1000000000000000000:ℚ) (9490419460080,9491149015734), powerIntervalFromScaled (1140044804788263229/1000000000000000000:ℚ) (12113639932811,12117059246656)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23965921495326,24063549390898), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24967161171297,25073640425148)⟩,⟨powerIntervalFromScaled (37852205966138789/62500000000000000:ℚ) (4796385157122,4801567278975), powerIntervalFromScaled (193471025207449853/250000000000000000:ℚ) (6869059598305,6872852134408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24459773308762,24561743019527), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25408504813199,25518946011805)⟩,⟨powerIntervalFromScaled (40938779800113789/62500000000000000:ℚ) (5380120822653,5385024582279), powerIntervalFromScaled (204603664873874853/250000000000000000:ℚ) (7455828529171,7459046374076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605)⟩,⟨powerIntervalFromScaled (63490981291707539/62500000000000000:ℚ) (10232812000527,10233158637667), powerIntervalFromScaled (299187453018874853/250000000000000000:ℚ) (13005170142564,13010200940297)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24967161171297,25073640425148), powerIntervalFromScaled (158799345871/102789888000:ℚ) (25476008201295,25587058566108)⟩,⟨powerIntervalFromScaled (169227619067250863/250000000000000000:ℚ) (5645579850625,5650325593104), powerIntervalFromScaled (153876864860168707/200000000000000000:ℚ) (6810621492409,6814467332984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25408504813199,25518946011805), powerIntervalFromScaled (21332634619/13705318400:ℚ) (25890118351600,26004924030490)⟩,⟨powerIntervalFromScaled (180261210114800863/250000000000000000:ℚ) (6192959141349,6197322072301), powerIntervalFromScaled (162234174147808707/200000000000000000:ℚ) (7359342573473,7362659724511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29709477809015,29860324992723)⟩,⟨powerIntervalFromScaled (273968982940675863/250000000000000000:ℚ) (11433243136764,11435497361821), powerIntervalFromScaled (239342193392468707/200000000000000000:ℚ) (13004552582605,13009582232138)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (158799345871/102789888000:ℚ) (25476008201295,25587058566108), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25990350352892,26106069667007)⟩,⟨powerIntervalFromScaled (349144236431349/500000000000000:ℚ) (5908713782575,5913284789367), powerIntervalFromScaled (792371043215410457/1000000000000000000:ℚ) (7110802898730,7114367239686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (25890118351600,26004924030490), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26376572212587,26495828921196)⟩,⟨powerIntervalFromScaled (369849743946599/500000000000000:ℚ) (6429109383104,6433284831765), powerIntervalFromScaled (831346968634310457/1000000000000000000:ℚ) (7629072947864,7632107899162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29709477809015,29860324992723), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031)⟩,⟨powerIntervalFromScaled (560817716817349/500000000000000:ℚ) (11828542127487,11831466202611), powerIntervalFromScaled (1224165052617810457/1000000000000000000:ℚ) (13443322992119,13449179205629)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25990350352892,26106069667007), powerIntervalFromScaled (161765773241/102789888000:ℚ) (26510195294606,26630682053622)⟩,⟨powerIntervalFromScaled (719556142769278061/1000000000000000000:ℚ) (6174234828162,6178612065203), powerIntervalFromScaled (407626337812369913/500000000000000000:ℚ) (7413662413330,7416923883747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26376572212587,26495828921196), powerIntervalFromScaled (108518184801/68526592000:ℚ) (26867872686483,26991667513870)⟩,⟨powerIntervalFromScaled (758178328738778061/1000000000000000000:ℚ) (6665781476277,6669756245441), powerIntervalFromScaled (425675610824769913/500000000000000000:ℚ) (7899529253810,7902267185853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30831472321376,30993359685061)⟩,⟨powerIntervalFromScaled (1147290534276878061/1000000000000000000:ℚ) (12226439111002,12230057111116), powerIntervalFromScaled (625760219384319913/500000000000000000:ℚ) (13885071068603,13891780792031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (161765773241/102789888000:ℚ) (26510195294606,26630682053622), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27035550634869,27160903987257)⟩,⟨powerIntervalFromScaled (740712364736546507/1000000000000000000:ℚ) (6442011544657,6446176378828), powerIntervalFromScaled (209506994395820571/250000000000000000:ℚ) (7719066904305,7722004561352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (26867872686483,26991667513870), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27364026017684,27492446589179)⟩,⟨powerIntervalFromScaled (776480103924246507/1000000000000000000:ℚ) (6902845625468,6906607010120), powerIntervalFromScaled (217795559443870571/250000000000000000:ℚ) (8170577217945,8173003840204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30831472321376,30993359685061), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760)⟩,⟨powerIntervalFromScaled (1172840067413546507/1000000000000000000:ℚ) (12626814245645,12631149766846), powerIntervalFromScaled (319693958483395571/250000000000000000:ℚ) (14329673058750,14337262736019)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27035550634869,27160903987257), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27566423923047,27696743665832)⟩,⟨powerIntervalFromScaled (761756041548863649/1000000000000000000:ℚ) (6711916761476,6715850960400), powerIntervalFromScaled (34427829279385217/40000000000000000:ℚ) (8026887214030,8029480542589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27364026017684,27492446589179), powerIntervalFromScaled (6492540971/4030976000:ℚ) (27865038405385,27998172879280)⟩,⟨powerIntervalFromScaled (794603579830363649/1000000000000000000:ℚ) (7140175679297,7143711463106), powerIntervalFromScaled (35633546133177217/40000000000000000:ℚ) (8442086056522,8444187604047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31975741822013,32149086088370)⟩,⟨powerIntervalFromScaled (1198282891544063649/1000000000000000000:ℚ) (13029550462738,13034626624159), powerIntervalFromScaled (52237198969537217/40000000000000000:ℚ) (14777007912894,14785503487467)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27566423923047,27696743665832), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28102822650424,28238209224936)⟩,⟨powerIntervalFromScaled (156537219821537127/200000000000000000:ℚ) (6983827288726,6987513020254), powerIntervalFromScaled (883254747524243287/1000000000000000000:ℚ) (8336997903838,8339226815879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (27865038405385,27998172879280), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28370916004283,28508853068575)⟩,⟨powerIntervalFromScaled (162509509468297127/200000000000000000:ℚ) (7377648934466,7380947386094), powerIntervalFromScaled (910319131888143287/1000000000000000000:ℚ) (8713928297062,8715691526915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31975741822013,32149086088370), powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299)⟩,⟨powerIntervalFromScaled (244723577800857127/200000000000000000:ℚ) (13434533328470,13440372774217), powerIntervalFromScaled (1332981622360543287/1000000000000000000:ℚ) (15226957154921,15236384071462)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28102822650424,28238209224936), powerIntervalFromScaled (111304680759/68526592000:ℚ) (28373096379194,28511054235268)⟩,⟨powerIntervalFromScaled (819997242072053433/1000000000000000000:ℚ) (7476961287051,7480157135947), powerIntervalFromScaled (878278407359272417/1000000000000000000:ℚ) (8268269559442,8270580718506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28370916004283,28508853068575), powerIntervalFromScaled (223528910573/137053184000:ℚ) (28625681169277,28766052951419)⟩,⟨powerIntervalFromScaled (846806577457953433/1000000000000000000:ℚ) (7837823674674,7840630586766), powerIntervalFromScaled (903778278974372417/1000000000000000000:ℚ) (8622348526980,8624227141338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32848596051860,33030809429788)⟩,⟨powerIntervalFromScaled (1265339721590053433/1000000000000000000:ℚ) (14109943111620,14117095317877), powerIntervalFromScaled (1330253926811272417/1000000000000000000:ℚ) (15181394151078,15190725855376)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (111304680759/68526592000:ℚ) (28373096379194,28511054235268), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28644754251166,28785308738856)⟩,⟨powerIntervalFromScaled (166105771687542979/200000000000000000:ℚ) (7618075955335,7621122689204), powerIntervalFromScaled (222330085167559033/250000000000000000:ℚ) (8421013763142,8423141004515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (28625681169277,28766052951419), powerIntervalFromScaled (112228208213/68526592000:ℚ) (28881664925269,29024493794445)⟩,⟨powerIntervalFromScaled (171157467489202979/200000000000000000:ℚ) (7959909222263,7962578971127), powerIntervalFromScaled (228309711557284033/250000000000000000:ℚ) (8754906829549,8756617970731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32848596051860,33030809429788), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33142343017974,33327565826966)⟩,⟨powerIntervalFromScaled (255615765140862979/200000000000000000:ℚ) (14318248003886,14325814811325), powerIntervalFromScaled (335886512370309033/250000000000000000:ℚ) (15403830806682,15413629233178)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28644754251166,28785308738856), powerIntervalFromScaled (336880469647/205579776000:ℚ) (28917797186841,29060973735572)⟩,⟨powerIntervalFromScaled (210257910373836089/250000000000000000:ℚ) (7759635627207,7762528919811), powerIntervalFromScaled (900334271374961819/1000000000000000000:ℚ) (8574251906368,8576190548430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (28881664925269,29024493794445), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29138868029385,29284176420099)⟩,⟨powerIntervalFromScaled (216180677226411089/250000000000000000:ℚ) (8081970601879,8084500466448), powerIntervalFromScaled (922654539827661819/1000000000000000000:ℚ) (8887472091322,8889012804115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33142343017974,33327565826966), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33437489212765,33625748109209)⟩,⟨powerIntervalFromScaled (322697629544036089/250000000000000000:ℚ) (14527065030516,14535051944494), powerIntervalFromScaled (1356811708738661819/1000000000000000000:ℚ) (15626842729478,15637113841477)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (336880469647/205579776000:ℚ) (28917797186841,29060973735572), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29192226103266,29338050221581)⟩,⟨powerIntervalFromScaled (425752732023084473/500000000000000000:ℚ) (7901626196707,7904361772135), powerIntervalFromScaled (911320060606632123/1000000000000000000:ℚ) (8727969572915,8729714986398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29138868029385,29284176420099), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29397291236098,29545101647972)⟩,⟨powerIntervalFromScaled (436806274150284473/500000000000000000:ℚ) (8203993575557,8206380894738), powerIntervalFromScaled (932025203245732123/1000000000000000000:ℚ) (9020029579920,9021396972088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33437489212765,33625748109209), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621)⟩,⟨powerIntervalFromScaled (651737333319284473/500000000000000000:ℚ) (14736380727144,14744793193842), powerIntervalFromScaled (1370050760210632123/1000000000000000000:ℚ) (15850416052109,15861165751810)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29192226103266,29338050221581), powerIntervalFromScaled (339846897017/205579776000:ℚ) (29468041914063,29616539189370)⟩,⟨powerIntervalFromScaled (86195020016030403/100000000000000000:ℚ) (8044033750062,8046607382649), powerIntervalFromScaled (28821174090049811/31250000000000000:ℚ) (8882152533594,8883700141498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29397291236098,29545101647972), powerIntervalFromScaled (45447786797/27410636800:ℚ) (29656935297246,29807270294832)⟩,⟨powerIntervalFromScaled (88245671344350403/100000000000000000:ℚ) (8325964082024,8328206254434), powerIntervalFromScaled (29417208794618561/31250000000000000:ℚ) (9152564737083,9153755979119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34031982748447,34226394090060)⟩,⟨powerIntervalFromScaled (131613114003430403/100000000000000000:ℚ) (14946181766453,14955025173010), powerIntervalFromScaled (43226970654706061/31250000000000000:ℚ) (16074537043014,16085771171627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (339846897017/205579776000:ℚ) (29468041914063,29616539189370), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29745245529455,29896441627779)⟩,⟨powerIntervalFromScaled (87236572515461849/100000000000000000:ℚ) (8186844560111,8189252074337), powerIntervalFromScaled (233301666518594749/250000000000000000:ℚ) (9036786740936,9038132018445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (29656935297246,29807270294832), powerIntervalFromScaled (114083219919/68526592000:ℚ) (29917800962051,30070683174637)⟩,⟨powerIntervalFromScaled (89125506347291849/100000000000000000:ℚ) (8447868232700,8449962716400), powerIntervalFromScaled (237657705190044749/250000000000000000:ℚ) (9285063174805,9286075499671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34031982748447,34226394090060), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158)⟩,⟨powerIntervalFromScaled (132875980859301849/100000000000000000:ℚ) (15156454955170,15165734629824), powerIntervalFromScaled (349112117353069749/250000000000000000:ℚ) (16299192103484,16310916441355)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29745245529455,29896441627779), powerIntervalFromScaled (114271108129/68526592000:ℚ) (30023837856295,30177758522029)⟩,⟨powerIntervalFromScaled (8827519155699617/10000000000000000:ℚ) (8330045080946,8332282351341), powerIntervalFromScaled (472053605696663199/500000000000000000:ℚ) (9191858324135,9192996798529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (29917800962051,30070683174637), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30179888977142,30335341098559)⟩,⟨powerIntervalFromScaled (9000074588295617/10000000000000000:ℚ) (8569692307842,8571636620062), powerIntervalFromScaled (479932734523163199/500000000000000000:ℚ) (9417510671643,9418341374513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34632083548954,34832754862349)⟩,⟨powerIntervalFromScaled (13413605438083617/10000000000000000:ℚ) (15367187231160,15376908443388), powerIntervalFromScaled (704803422712663199/500000000000000000:ℚ) (16524367764841,16536588031575)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (114271108129/68526592000:ℚ) (30023837856295,30177758522029), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30303819798093,30460490853751)⟩,⟨powerIntervalFromScaled (893108649149592653/1000000000000000000:ℚ) (8473621942820,8475684893860), powerIntervalFromScaled (95497907335686927/100000000000000000:ℚ) (9347353584208,9348280834768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30179888977142,30335341098559), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30443200086571,30601244875007)⟩,⟨powerIntervalFromScaled (908713761234292653/1000000000000000000:ℚ) (8691422752856,8693214469726), powerIntervalFromScaled (96905447548246927/100000000000000000:ℚ) (9549893169163,9550539607158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34632083548954,34832754862349), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894)⟩,⟨powerIntervalFromScaled (1353933218415492653/1000000000000000000:ℚ) (15578365660616,15588533621276), powerIntervalFromScaled (142273805017116927/100000000000000000:ℚ) (16750050685707,16762772540291)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30303819798093,30460490853751), powerIntervalFromScaled (345779751757/205579776000:ℚ) (30585192255044,30744639601015)⟩,⟨powerIntervalFromScaled (451717902409042851/500000000000000000:ℚ) (8617561947263,8619446553266), powerIntervalFromScaled (965822119770723361/1000000000000000000:ℚ) (9503258989373,9503970647286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30443200086571,30601244875007), powerIntervalFromScaled (230948957397/137053184000:ℚ) (30707735031836,30868395309642)⟩,⟨powerIntervalFromScaled (458686916832942851/500000000000000000:ℚ) (8813046174748,8814682931020), powerIntervalFromScaled (978197690633423361/1000000000000000000:ℚ) (9682196768521,9682656360448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35237798456686,35444837864900)⟩,⟨powerIntervalFromScaled (683238853184842851/500000000000000000:ℚ) (15789977435360,15800597296831), powerIntervalFromScaled (1435841946159223361/1000000000000000000:ℚ) (16976227649359,16989456690290)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (345779751757/205579776000:ℚ) (30585192255044,30744639601015), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30867956124048,31030205738358)⟩,⟨powerIntervalFromScaled (182746652532202583/200000000000000000:ℚ) (8761852062429,8763554347442), powerIntervalFromScaled (39065448788199029/40000000000000000:ℚ) (9659561170614,9660052918872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (30707735031836,30868395309642), powerIntervalFromScaled (927505853/548212736:ℚ) (30973494551895,31136793205404)⟩,⟨powerIntervalFromScaled (185197508068042583/200000000000000000:ℚ) (8934549338722,8936028827491), powerIntervalFromScaled (39491798656383029/40000000000000000:ℚ) (9814407727185,9814677953269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35237798456686,35444837864900), powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345)⟩,⟨powerIntervalFromScaled (275798776565042583/200000000000000000:ℚ) (16002009870225,16013086726553), powerIntervalFromScaled (57956735888147029/40000000000000000:ℚ) (17202885561180,17216627326591)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30867956124048,31030205738358), powerIntervalFromScaled (348746179127/205579776000:ℚ) (31152112298746,31317190236813)⟩,⟨powerIntervalFromScaled (3609378530875203/3906250000000000:ℚ) (8906479418617,8907995456304), powerIntervalFromScaled (987421243472626617/1000000000000000000:ℚ) (9816246917441,9816514490735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (30973494551895,31136793205404), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31240479383191,31406439362528)⟩,⟨powerIntervalFromScaled (29204835834023499/31250000000000000:ℚ) (9055919164898,9057239137320), powerIntervalFromScaled (996346156044126617/1000000000000000000:ℚ) (9946512455776,9946590857385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35849134267111,36062650486106)⟩,⟨powerIntervalFromScaled (5435475094200203/3906250000000000:ℚ) (16214450400540,16225989287585), powerIntervalFromScaled (1461967268401926617/1000000000000000000:ℚ) (17430011446203,17444271413995)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (31152112298746,31317190236813), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31437661669537,31605594063934)⟩,⟨powerIntervalFromScaled (934238610894257883/1000000000000000000:ℚ) (9051431304010,9052757217535), powerIntervalFromScaled (998177062607731389/1000000000000000000:ℚ) (9973303173815,9973342358431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31240479383191,31406439362528), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31508690259665,31677334578563)⟩,⟨powerIntervalFromScaled (943075319338757883/1000000000000000000:ℚ) (9177142725164,9178300990175), powerIntervalFromScaled (1005351114070631389/1000000000000000000:ℚ) (10078381694395,10078497515021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35849134267111,36062650486106), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974)⟩,⟨powerIntervalFromScaled (1403940807730757883/1000000000000000000:ℚ) (16427286579674,16439292475252), powerIntervalFromScaled (1474988426111731389/1000000000000000000:ℚ) (17657592446715,17672376034685)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (249/256:ℚ) (9418728203993,9421339865839)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31437661669537,31605594063934), powerIntervalFromScaled (701941999309/411159552000:ℚ) (31580959080838,31750328527161)⟩,⟨powerIntervalFromScaled (953641091622901809/1000000000000000000:ℚ) (9328172394924,9329125907664), powerIntervalFromScaled (497197292089222269/500000000000000000:ℚ) (9917981305559,9918101355403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31508690259665,31677334578563), powerIntervalFromScaled (93678091153/54821273600:ℚ) (31643255693521,31813250832177)⟩,⟨powerIntervalFromScaled (960743950635701809/1000000000000000000:ℚ) (9430141240806,9430954480286), powerIntervalFromScaled (500343407340022269/500000000000000000:ℚ) (10010049441651,10010064240737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974), powerIntervalFromScaled (29960916437/16446382080:ℚ) (36311328904124,36529774430797)⟩,⟨powerIntervalFromScaled (1425566136844701809/1000000000000000000:ℚ) (16798782989433,16811613744153), powerIntervalFromScaled (736169587271022269/500000000000000000:ℚ) (17611213727975,17625890254521)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9418728203993,9421339865839), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (701941999309/411159552000:ℚ) (31580959080838,31750328527161), powerIntervalFromScaled (117237535499/68526592000:ℚ) (31724605123608,31895418183825)⟩,⟨powerIntervalFromScaled (958776008210549687/1000000000000000000:ℚ) (9401854167546,9402706483034), powerIntervalFromScaled (999711257546413383/1000000000000000000:ℚ) (9995769871391,9995776087201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93678091153/54821273600:ℚ) (31643255693521,31813250832177), powerIntervalFromScaled (234658980809/137053184000:ℚ) (31778127912776,31949479648394)⟩,⟨powerIntervalFromScaled (965005669478849687/1000000000000000000:ℚ) (9491491282001,9492219344557), powerIntervalFromScaled (1005117404003313383/1000000000000000000:ℚ) (10074954328909,10075065066255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (36311328904124,36529774430797), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36466097729457,36686200064682)⟩,⟨powerIntervalFromScaled (1431812990539149687/1000000000000000000:ℚ) (16906584557102,16919656951743), powerIntervalFromScaled (1478789445632113383/1000000000000000000:ℚ) (17724201794007,17739139458408)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (251/256:ℚ) (9582899053986,9584789419852)⟩ ![
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (31724605123608,31895418183825), powerIntervalFromScaled (704908426679/411159552000:ℚ) (31868599908248,32040863153905)⟩,⟨powerIntervalFromScaled (240975848568377453/250000000000000000:ℚ) (9475611252083,9476361418071), powerIntervalFromScaled (251255134693072323/250000000000000000:ℚ) (10073533905391,10073642536546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (31778127912776,31949479648394), powerIntervalFromScaled (470245467471/274106368000:ℚ) (31913307008479,32086021126162)⟩,⟨powerIntervalFromScaled (242313918297577453/250000000000000000:ℚ) (9552798304791,9553440668753), powerIntervalFromScaled (252384083999497323/250000000000000000:ℚ) (10139820512864,10140027747068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36466097729457,36686200064682), powerIntervalFromScaled (50132622553/27410636800:ℚ) (36621218702235,36842984714249)⟩,⟨powerIntervalFromScaled (359513163714602453/250000000000000000:ℚ) (17014479646901,17027794906431), powerIntervalFromScaled (371308173701672323/250000000000000000:ℚ) (17837294882804,17852494991895)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9582899053986,9584789419852), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (704908426679/411159552000:ℚ) (31868599908248,32040863153905), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32012943544959,32186663557167)⟩,⟨powerIntervalFromScaled (242255808864639691/250000000000000000:ℚ) (9549442113108,9550089183527), powerIntervalFromScaled (505161206148876383/500000000000000000:ℚ) (10151373242428,10151597727100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (470245467471/274106368000:ℚ) (31913307008479,32086021126162), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32048793071524,32222875364263)⟩,⟨powerIntervalFromScaled (243373486370414691/250000000000000000:ℚ) (9614060742719,9614616893581), powerIntervalFromScaled (506971796503676383/500000000000000000:ℚ) (10204646380580,10204950662787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (36621218702235,36842984714249), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925)⟩,⟨powerIntervalFromScaled (361071278714314691/250000000000000000:ℚ) (17122466741564,17136026083718), powerIntervalFromScaled (745834452936776383/500000000000000000:ℚ) (17950491433573,17965955286761)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (253/256:ℚ) (9748594381038,9749743608767)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32012943544959,32186663557167), powerIntervalFromScaled (13879899099/8061952000:ℚ) (32157636143749,32332819513164)⟩,⟨powerIntervalFromScaled (974135517478854177/1000000000000000000:ℚ) (9623345224109,9623888259068), powerIntervalFromScaled (1015616862635316579/1000000000000000000:ℚ) (10229292539575,10229633877961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32048793071524,32222875364263), powerIntervalFromScaled (472100479177/274106368000:ℚ) (32184586192653,32360042461318)⟩,⟨powerIntervalFromScaled (977720470135354177/1000000000000000000:ℚ) (9675277038112,9675746468520), powerIntervalFromScaled (1018339157450716579/1000000000000000000:ℚ) (10269430327859,10269832201780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925), powerIntervalFromScaled (150991153133/82231910400:ℚ) (36932517507162,37157631513952)⟩,⟨powerIntervalFromScaled (1450510355658954177/1000000000000000000:ℚ) (17230544330672,17244348965956), powerIntervalFromScaled (1498098062714116579/1000000000000000000:ℚ) (18063789892340,18079518781613)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9748594381038,9749743608767), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (13879899099/8061952000:ℚ) (32157636143749,32332819513164), powerIntervalFromScaled (354679033867/205579776000:ℚ) (32302677814426,32479331141242)⟩,⟨powerIntervalFromScaled (195848045222566087/200000000000000000:ℚ) (9697319067379,9697757133149), powerIntervalFromScaled (510451937184462889/500000000000000000:ℚ) (10307290246824,10307749432769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (472100479177/274106368000:ℚ) (32184586192653,32360042461318), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32320686462459,32497522515784)⟩,⟨powerIntervalFromScaled (196387046200646087/200000000000000000:ℚ) (9736445641988,9736827851717), powerIntervalFromScaled (511361505911562889/500000000000000000:ℚ) (10334170759167,10334670761091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (36932517507162,37157631513952), powerIntervalFromScaled (296642737/161239040:ℚ) (37088695547396,37315493890383)⟩,⟨powerIntervalFromScaled (291345672490826087/200000000000000000:ℚ) (17338710910568,17352762042274), powerIntervalFromScaled (752260074641512889/500000000000000000:ℚ) (18177188711892,18193183921828)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (255/256:ℚ) (9915816122250,9916204224908)⟩ ![
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (32302677814426,32479331141242), powerIntervalFromScaled (710841281419/411159552000:ℚ) (32448068666605,32626198560533)⟩,⟨powerIntervalFromScaled (246084336800987437/250000000000000000:ℚ) (9771362133908,9771694302918), powerIntervalFromScaled (256545858037891537/250000000000000000:ℚ) (10385364822762,10385942843766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32320686462459,32497522515784), powerIntervalFromScaled (473955490883/274106368000:ℚ) (32457093971380,32635315625954)⟩,⟨powerIntervalFromScaled (246534553001812437/250000000000000000:ℚ) (9797565013994,9797859509931), powerIntervalFromScaled (256773784673416537/250000000000000000:ℚ) (10398866087531,10399464746351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37088695547396,37315493890383), powerIntervalFromScaled (151584438607/82231910400:ℚ) (37245226151244,37473715735085)⟩,⟨powerIntervalFromScaled (365734780125237437/250000000000000000:ℚ) (17446964984317,17461263808527), powerIntervalFromScaled (377733787401691537/250000000000000000:ℚ) (18290686351699,18306949159473)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915816122250,9916204224908), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (710841281419/411159552000:ℚ) (32448068666605,32626198560533), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (494713433330137231/500000000000000000:ℚ) (9845472923280,9845698274110), powerIntervalFromScaled (4125822082825159/4000000000000000:ℚ) (10463514734491,10464212571715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473955490883/274106368000:ℚ) (32457093971380,32635315625954), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (495164698568887231/500000000000000000:ℚ) (9858633622308,9858839918433), powerIntervalFromScaled (4125822082825159/4000000000000000:ℚ) (10463514734491,10464212571715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (37245226151244,37473715735085), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (734571307562087231/500000000000000000:ℚ) (17555305061625,17569852767226), powerIntervalFromScaled (6069372191136359/4000000000000000:ℚ) (18404281277868,18420812953263)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T6Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T6Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (1017471559/3212184000:ℚ) (834755378429,844407354696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (367153283706,372813509804)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (834755378429,844407354696), powerIntervalFromScaled (536919011/1284873600:ℚ) (1518673768114,1531983217502)⟩,⟨powerIntervalFromScaled (366956478311594543/1000000000000000000:ℚ) (2302023236336,2306998039808), powerIntervalFromScaled (635621796445880397/1000000000000000000:ℚ) (5148293893542,5153319939980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (367153283706,372813509804), powerIntervalFromScaled (2782517559/8565824000:ℚ) (881463911519,891431237714)⟩,⟨powerIntervalFromScaled (431011676290394543/1000000000000000000:ℚ) (2913962347647,2919248034289), powerIntervalFromScaled (682382005918180397/1000000000000000000:ℚ) (5712564087580,5717267025366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216), powerIntervalFromScaled (296642737/856582400:ℚ) (1012146731767,1022936867860)⟩,⟨powerIntervalFromScaled (417861113275794543/1000000000000000000:ℚ) (2784631623926,2789868856986), powerIntervalFromScaled (676938717094780397/1000000000000000000:ℚ) (5645924939547,5650670464485)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1518673768114,1531983217502), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1943611621698,1958407040807)⟩,⟨powerIntervalFromScaled (52133170979571787/100000000000000000:ℚ) (3850696796154,3856101583934), powerIntervalFromScaled (650395020348495433/1000000000000000000:ℚ) (5324549702961,5329484137392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (881463911519,891431237714), powerIntervalFromScaled (6492540971/17131648000:ℚ) (1229729529626,1241719342775)⟩,⟨powerIntervalFromScaled (59300047959891787/100000000000000000:ℚ) (4650495745541,4655731600746), powerIntervalFromScaled (714116006007995433/1000000000000000000:ℚ) (6105964015546,6110392705835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1012146731767,1022936867860), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1412045017502,1424900139821)⟩,⟨powerIntervalFromScaled (57468239989431787/100000000000000000:ℚ) (4441543247391,4446844294673), powerIntervalFromScaled (701047723983195433/1000000000000000000:ℚ) (5942952700378,5947499688453)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1943611621698,1958407040807), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (278130488181729061/500000000000000000:ℚ) (4234513493127,4239864884564), powerIntervalFromScaled (340500566135863229/500000000000000000:ℚ) (5695635331378,5700349196558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/17131648000:ℚ) (1229729529626,1241719342775), powerIntervalFromScaled (927505853/2141456000:ℚ) (1640862566348,1654649957005)⟩,⟨powerIntervalFromScaled (317459805413979061/500000000000000000:ℚ) (5139963280507,5144993439890), powerIntervalFromScaled (376194670739463229/500000000000000000:ℚ) (6591345740049,6595384976210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1412045017502,1424900139821), powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942)⟩,⟨powerIntervalFromScaled (305254950117129061/500000000000000000:ℚ) (4853051523996,4858211005722), powerIntervalFromScaled (367078896345663229/500000000000000000:ℚ) (6358664105215,6362896835981)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2687680642452,2704079361428)⟩,⟨powerIntervalFromScaled (603199280311581199/1000000000000000000:ℚ) (4768146227744,4773339265521), powerIntervalFromScaled (665668096533841439/1000000000000000000:ℚ) (5508737044046,5513566589096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1640862566348,1654649957005), powerIntervalFromScaled (927505853/2015488000:ℚ) (1870435407097,1885008663711)⟩,⟨powerIntervalFromScaled (685106350083281199/1000000000000000000:ℚ) (5746009791295,5750690923726), powerIntervalFromScaled (744109620748141439/1000000000000000000:ℚ) (6485346153141,6489475058993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942), powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805)⟩,⟨powerIntervalFromScaled (657298344073881199/1000000000000000000:ℚ) (5407554784457,5412443089353), powerIntervalFromScaled (719782754383241439/1000000000000000000:ℚ) (6177083907353,6181458972962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2687680642452,2704079361428), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2964611736080,2981346246796)⟩,⟨powerIntervalFromScaled (608391860734139571/1000000000000000000:ℚ) (4828403756583,4833573206049), powerIntervalFromScaled (167454307823786877/250000000000000000:ℚ) (5559116365030,5563915632008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1870435407097,1885008663711), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2116224099825,2131493711136)⟩,⟨powerIntervalFromScaled (693377114300139571/1000000000000000000:ℚ) (5847925486092,5852538417071), powerIntervalFromScaled (187885438707661877/250000000000000000:ℚ) (6580469623744,6584518176420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805), powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814)⟩,⟨powerIntervalFromScaled (661932914032339571/1000000000000000000:ℚ) (5463508713401,5468364864439), powerIntervalFromScaled (180952830041061877/250000000000000000:ℚ) (6227802707275,6232138795294)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2964611736080,2981346246796), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3108558645573,3125419580898)⟩,⟨powerIntervalFromScaled (156118392462774551/250000000000000000:ℚ) (5016540508230,5021629261908), powerIntervalFromScaled (328205298746473193/500000000000000000:ℚ) (5396857759009,5401752114373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2116224099825,2131493711136), powerIntervalFromScaled (34317716561/68526592000:ℚ) (2245246242253,2260827284255)⟩,⟨powerIntervalFromScaled (177733199878849551/250000000000000000:ℚ) (6066128395623,6070586591473), powerIntervalFromScaled (370624680559223193/500000000000000000:ℚ) (6448855206837,6453014395382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2578118759500,2594348821408)⟩,⟨powerIntervalFromScaled (169395161450024551/250000000000000000:ℚ) (5653770796487,5658511367104), powerIntervalFromScaled (354937473741723193/500000000000000000:ℚ) (6052908448569,6057376351425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3108558645573,3125419580898), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3256177041356,3273135551644)⟩,⟨powerIntervalFromScaled (62404292439678957/100000000000000000:ℚ) (5011472788848,5016563853797), powerIntervalFromScaled (131140306922047413/200000000000000000:ℚ) (5388318639359,5393217802282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34317716561/68526592000:ℚ) (2245246242253,2260827284255), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2378377692901,2394244021780)⟩,⟨powerIntervalFromScaled (71193207738318957/100000000000000000:ℚ) (6078624749447,6083073730699), powerIntervalFromScaled (148406554988447413/200000000000000000:ℚ) (6458843432117,6462994361814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2578118759500,2594348821408), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580)⟩,⟨powerIntervalFromScaled (67661173460318957/100000000000000000:ℚ) (5641929785348,5646677826901), powerIntervalFromScaled (141749104643507413/200000000000000000:ℚ) (6038804175822,6043282388263)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3256177041356,3273135551644), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3407479563536,3424505914763)⟩,⟨powerIntervalFromScaled (311324394973737971/500000000000000000:ℚ) (4995078148931,5000176639492), powerIntervalFromScaled (327014046790514879/500000000000000000:ℚ) (5368182712745,5373093133518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2378377692901,2394244021780), powerIntervalFromScaled (36172728267/68526592000:ℚ) (2515636025074,2531760291701)⟩,⟨powerIntervalFromScaled (355961676126837971/500000000000000000:ℚ) (6078515603023,6082964664922), powerIntervalFromScaled (370904014213264879/500000000000000000:ℚ) (6455977498432,6460130800172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2888595605356,2905250380958)⟩,⟨powerIntervalFromScaled (337287171663987971/500000000000000000:ℚ) (5617056663741,5621820279717), powerIntervalFromScaled (353273507707964879/500000000000000000:ℚ) (6011379143932,6015877264228)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3407479563536,3424505914763), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3562478628540,3579542215503)⟩,⟨powerIntervalFromScaled (155073347170580433/250000000000000000:ℚ) (4967418055363,4972528894662), powerIntervalFromScaled (32569637363276061/50000000000000000:ℚ) (5336521085978,5341448983997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36172728267/68526592000:ℚ) (2515636025074,2531760291701), powerIntervalFromScaled (927505853/1713164800:ℚ) (2657038427729,2673392099813)⟩,⟨powerIntervalFromScaled (177727100062830433/250000000000000000:ℚ) (6065823375563,6070281795857), powerIntervalFromScaled (37028855055586061/50000000000000000:ℚ) (6440288063359,6444454317620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2888595605356,2905250380958), powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541)⟩,⟨powerIntervalFromScaled (167867502994630433/250000000000000000:ℚ) (5579225148880,5584012142840), powerIntervalFromScaled (35164057154176061/50000000000000000:ℚ) (5970712637182,5975239938823)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3562478628540,3579542215503), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3721186437611,3738255796660)⟩,⟨powerIntervalFromScaled (616979075334706601/1000000000000000000:ℚ) (4928579889020,4933707685271), powerIntervalFromScaled (647798118696962821/1000000000000000000:ℚ) (5293430423635,5298381664097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2657038427729,2673392099813), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2802601723433,2819155106717)⟩,⟨powerIntervalFromScaled (708889144329006601/1000000000000000000:ℚ) (6040597139372,6045074043919), powerIntervalFromScaled (738342138778062821/1000000000000000000:ℚ) (6411832168736,6416021771640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3218105855212,3235042225213)⟩,⟨powerIntervalFromScaled (667300432479406601/1000000000000000000:ℚ) (5528539699227,5533357423225), powerIntervalFromScaled (698949797162462821/1000000000000000000:ℚ) (5916914281588,5921479562177)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3721186437611,3738255796660), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3883614984809,3900657806156)⟩,⟨powerIntervalFromScaled (612708344898866599/1000000000000000000:ℚ) (4878677070418,4883825994001), powerIntervalFromScaled (643246990218319341/1000000000000000000:ℚ) (5239033082389,5244013053839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2802601723433,2819155106717), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2952342385042,2969064643627)⟩,⟨powerIntervalFromScaled (705867661151766599/1000000000000000000:ℚ) (6002912636099,6007416865158), powerIntervalFromScaled (735105461636119341/1000000000000000000:ℚ) (6370693271713,6374916301838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3218105855212,3235042225213), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876)⟩,⟨powerIntervalFromScaled (662067455326866599/1000000000000000000:ℚ) (5465135782086,5469990985495), powerIntervalFromScaled (693555048458219341/1000000000000000000:ℚ) (5850124306023,5854735736651)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3883614984809,3900657806156), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4049776064566,4066759204177)⟩,⟨powerIntervalFromScaled (607483841405831053/1000000000000000000:ℚ) (4817849283300,4823022944604), powerIntervalFromScaled (159435578481478721/250000000000000000:ℚ) (5173477337081,5178490829804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2952342385042,2969064643627), powerIntervalFromScaled (39882751679/68526592000:ℚ) (3106276551247,3123135727085)⟩,⟨powerIntervalFromScaled (701846189115031053/1000000000000000000:ℚ) (5952872382025,5957412357209), powerIntervalFromScaled (182717393475653721/250000000000000000:ℚ) (6316981360314,6321247446221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3566802472822,3583866644342)⟩,⟨powerIntervalFromScaled (655773097389331053/1000000000000000000:ℚ) (5389180262559,5394078941285), powerIntervalFromScaled (171774789241578721/250000000000000000:ℚ) (5770513916700,5775178891771)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4049776064566,4066759204177), powerIntervalFromScaled (574496653/856582400:ℚ) (4219681278829,4236570769921)⟩,⟨powerIntervalFromScaled (300654183969505499/500000000000000000:ℚ) (4746262800254,4751464128292), powerIntervalFromScaled (25251488945655221/40000000000000000:ℚ) (5096937702618,5101988787887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39882751679/68526592000:ℚ) (3106276551247,3123135727085), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3264420041074,3281383072689)⟩,⟨powerIntervalFromScaled (348413568831105499/500000000000000000:ℚ) (5890605864305,5895189456165), powerIntervalFromScaled (29025486998931221/40000000000000000:ℚ) (6250833155708,6255151344181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3566802472822,3583866644342), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082)⟩,⟨powerIntervalFromScaled (324209775511455499/500000000000000000:ℚ) (5300871920824,5305819166879), powerIntervalFromScaled (27183383312631221/40000000000000000:ℚ) (5678285791528,5683010779033)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4219681278829,4236570769921), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4570769596341,4587366654396)⟩,⟨powerIntervalFromScaled (72057317932420243/125000000000000000:ℚ) (4461669736713,4466965122673), powerIntervalFromScaled (316452703144387381/500000000000000000:ℚ) (5116090872226,5121132707798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3264420041074,3281383072689), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3593396749819,3610463984142)⟩,⟨powerIntervalFromScaled (84268601310595243/125000000000000000:ℚ) (5611866029334,5616632875071), powerIntervalFromScaled (364215765032137381/500000000000000000:ℚ) (6286132006411,6290422518478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4126141443505,4143086491934)⟩,⟨powerIntervalFromScaled (77610819963195243/125000000000000000:ℚ) (4974379223694,4979486976464), powerIntervalFromScaled (340017178347687381/500000000000000000:ℚ) (5683792687660,5688514153264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4570769596341,4587366654396), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627)⟩,⟨powerIntervalFromScaled (4469049079335087/8000000000000000:ℚ) (4260974369540,4266320140509), powerIntervalFromScaled (153538283681220163/250000000000000000:ℚ) (4895541165382,4900683032730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3593396749819,3610463984142), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3939393164063,3956419551255)⟩,⟨powerIntervalFromScaled (5266416084432687/8000000000000000:ℚ) (5419656698258,5424538120580), powerIntervalFromScaled (177972604844270163/250000000000000000:ℚ) (6078103637013,6082553003279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4126141443505,4143086491934), powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716)⟩,⟨powerIntervalFromScaled (4799489260063887/8000000000000000:ℚ) (4730402306411,4735609550385), powerIntervalFromScaled (164653987502120163/250000000000000000:ℚ) (5423443850360,5428323110703)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6554573579744,6567404623523)⟩,⟨powerIntervalFromScaled (103425370273653061/250000000000000000:ℚ) (2744113021571,2749333276326), powerIntervalFromScaled (497087861720293/800000000000000:ℚ) (4979935480695,4985040759592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3939393164063,3956419551255), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5495843947040,5511095502471)⟩,⟨powerIntervalFromScaled (129833098299953061/250000000000000000:ℚ) (3829080012465,3834486185164), powerIntervalFromScaled (576893940664853/800000000000000:ℚ) (6193872554601,6198234785541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6310638945743,6324102783559)⟩,⟨powerIntervalFromScaled (109507916272753061/250000000000000000:ℚ) (2983759959980,2989068265148), powerIntervalFromScaled (530170665711093/800000000000000:ℚ) (5472948803304,5477799446385)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6554573579744,6567404623523), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (236116321012912769/500000000000000000:ℚ) (3331199603721,3336585831652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5495843947040,5511095502471), powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001)⟩,⟨powerIntervalFromScaled (380411658936783307/1000000000000000000:ℚ) (2426738816477,2431794562744), powerIntervalFromScaled (289052802648112769/500000000000000000:ℚ) (4480359322215,4485649331570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6310638945743,6324102783559), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (248313052712962769/500000000000000000:ℚ) (3586310912217,3591720075642)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001), powerIntervalFromScaled (927505853/856582400:ℚ) (11865257043272,11874699442669)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (112903050065721939/250000000000000000:ℚ) (3120265555240,3125611208284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15520671269009,15552437200819)⟩,⟨powerIntervalFromScaled (25427577736606601/1000000000000000000:ℚ) (46087842887,46453695002), powerIntervalFromScaled (92773453610220163/250000000000000000:ℚ) (2340149391700,2345149970160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11865257043272,11874699442669), powerIntervalFromScaled (10202564383/8565824000:ℚ) (14563689934456,14589178100637)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68691976105670163/250000000000000000:ℚ) (1506676295912,1510873274907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16712153148514,16752119673603)⟩,⟨powerIntervalFromScaled (96988885948106601/1000000000000000000:ℚ) (327664856829,329315196652), powerIntervalFromScaled (122765515429820163/250000000000000000:ℚ) (3527596365997,3533002685406)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15520671269009,15552437200819), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (170294343355281199/1000000000000000000:ℚ) (747513310622,750368162992), powerIntervalFromScaled (29109421813986061/50000000000000000:ℚ) (4526794913293,4532071069242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/8565824000:ℚ) (14563689934456,14589178100637), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17559689411049,17605733256078)⟩,⟨powerIntervalFromScaled (74596209899981199/1000000000000000000:ℚ) (223048330707,224298502711), powerIntervalFromScaled (24866701461346061/50000000000000000:ℚ) (3593803311447,3599212735652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16712153148514,16752119673603), powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799)⟩,⟨powerIntervalFromScaled (289442531305781199/1000000000000000000:ℚ) (1626021299759,1630368052858), powerIntervalFromScaled (37917529999951061/50000000000000000:ℚ) (6668000630971,6671973459373)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (1041916289/755808000:ℚ) (19941411155324,20005531837247)⟩,⟨powerIntervalFromScaled (192602484789229061/500000000000000000:ℚ) (2471669684211,2476752255712), powerIntervalFromScaled (310267739083113229/500000000000000000:ℚ) (4970258726713,4975368308209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17559689411049,17605733256078), powerIntervalFromScaled (927505853/685265920:ℚ) (19170510540584,19228626079955)⟩,⟨powerIntervalFromScaled (150486773816679061/500000000000000000:ℚ) (1721802616396,1726260196236), powerIntervalFromScaled (271422451218513229/500000000000000000:ℚ) (4085725099215,4091103525709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799), powerIntervalFromScaled (296642737/205579776:ℚ) (21998580684656,22079396318858)⟩,⟨powerIntervalFromScaled (280008711319179061/500000000000000000:ℚ) (4276475369266,4281817735468), powerIntervalFromScaled (413960963163663229/500000000000000000:ℚ) (7583067329051,7586151417056)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19941411155324,20005531837247), powerIntervalFromScaled (122414859/85658240:ℚ) (21547144703038,21624216365636)⟩,⟨powerIntervalFromScaled (45593352940881787/100000000000000000:ℚ) (3164106412995,3169462179398), powerIntervalFromScaled (709304033723495433/1000000000000000000:ℚ) (6045777560610,6050250681862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19170510540584,19228626079955), powerIntervalFromScaled (12057576089/8565824000:ℚ) (20857168920198,20928604314861)⟩,⟨powerIntervalFromScaled (37884346793481787/100000000000000000:ℚ) (2412096040747,2417142781559), powerIntervalFromScaled (639742828645995433/1000000000000000000:ℚ) (5197271349858,5202272816018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21998580684656,22079396318858), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945)⟩,⟨powerIntervalFromScaled (66165048234201787/100000000000000000:ℚ) (5460093639678,5464951777392), powerIntervalFromScaled (950023147554395433/1000000000000000000:ℚ) (9276368555325,9277392706345)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21547144703038,21624216365636), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22374996473505,22458967158403)⟩,⟨powerIntervalFromScaled (571104348959816649/1000000000000000000:ℚ) (4401086159151,4406398180451), powerIntervalFromScaled (709614050129080397/1000000000000000000:ℚ) (6049649429504,6054119718848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (20857168920198,20928604314861), powerIntervalFromScaled (49157810209/34263296000:ℚ) (21729077519573,21807652752708)⟩,⟨powerIntervalFromScaled (502106770675816649/1000000000000000000:ℚ) (3644445521629,3649856108859), powerIntervalFromScaled (644482609559580397/1000000000000000000:ℚ) (5253784170916,5258756432928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24934592326351,25040780652187)⟩,⟨powerIntervalFromScaled (809795690009616649/1000000000000000000:ℚ) (7341070525129,7344406273857), powerIntervalFromScaled (967795399507480397/1000000000000000000:ℚ) (9531719480808,9532391375327)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22374996473505,22458967158403), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23219563677557,23310720726472)⟩,⟨powerIntervalFromScaled (151482725400555457/250000000000000000:ℚ) (4799815501431,4804996280598), powerIntervalFromScaled (749378309432107861/1000000000000000000:ℚ) (6552734454684,6556806645803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (21729077519573,21807652752708), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22620112121419,22706153321868)⟩,⟨powerIntervalFromScaled (135334751552255457/250000000000000000:ℚ) (4069129990188,4074510943710), powerIntervalFromScaled (688921568971707861/1000000000000000000:ℚ) (5792951775529,5797601821621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24934592326351,25040780652187), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102)⟩,⟨powerIntervalFromScaled (215472621721705457/250000000000000000:ℚ) (8043217303648,8045791875293), powerIntervalFromScaled (1025555220595107861/1000000000000000000:ℚ) (10376065004600,10376628825099)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23219563677557,23310720726472), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24080889581623,24179524018068)⟩,⟨powerIntervalFromScaled (319927502066402347/500000000000000000:ℚ) (5198606584929,5203607371454), powerIntervalFromScaled (39413406200931021/50000000000000000:ℚ) (7056922434496,7060538696082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22620112121419,22706153321868), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23530326429514,23624164288570)⟩,⟨powerIntervalFromScaled (289954924259502347/500000000000000000:ℚ) (4500860922651,4506144902390), powerIntervalFromScaled (36636607553441021/50000000000000000:ℚ) (6340581429566,6344828679789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27001564898343,27126601966269)⟩,⟨powerIntervalFromScaled (456803020481852347/500000000000000000:ℚ) (8760064769663,8761769334503), powerIntervalFromScaled (54148795941936021/50000000000000000:ℚ) (11236887213708,11238816153976)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24080889581623,24179524018068), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24517850395788,24620333797987)⟩,⟨powerIntervalFromScaled (349875315113114107/500000000000000000:ℚ) (5926849537673,5931407858360), powerIntervalFromScaled (781759893747563229/1000000000000000000:ℚ) (6971722263644,6975419391735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23530326429514,23624164288570), powerIntervalFromScaled (102953149683/68526592000:ℚ) (23992642525680,24090504132407)⟩,⟨powerIntervalFromScaled (322347157507664107/500000000000000000:ℚ) (5256312876935,5261283811243), powerIntervalFromScaled (728776927189563229/1000000000000000000:ℚ) (6290499511874,6294786579285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27001564898343,27126601966269), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27532082743540,27662079758002)⟩,⟨powerIntervalFromScaled (495909080949114107/500000000000000000:ℚ) (9880354981380,9880529771877), powerIntervalFromScaled (1085934489749063229/1000000000000000000:ℚ) (11281825546433,11283828488683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24517850395788,24620333797987), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24959016828229,25065423312329)⟩,⟨powerIntervalFromScaled (716559839640594543/1000000000000000000:ℚ) (6136603008893,6141008745595), powerIntervalFromScaled (49999619140912589/62500000000000000:ℚ) (7211252716518,7214718664313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102953149683/68526592000:ℚ) (23992642525680,24090504132407), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24459773308762,24561743019527)⟩,⟨powerIntervalFromScaled (664039052629794543/1000000000000000000:ℚ) (5488996830958,5493838055717), powerIntervalFromScaled (46851617310900089/62500000000000000:ℚ) (6555906362906,6559975859351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27532082743540,27662079758002), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394)⟩,⟨powerIntervalFromScaled (1017983074415794543/1000000000000000000:ℚ) (10264177376650,10264571314934), powerIntervalFromScaled (69610616616318839/62500000000000000:ℚ) (11707388488225,11710105162964)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24959016828229,25065423312329), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25404394114935,25514798244813)⟩,⟨powerIntervalFromScaled (146627529480826679/200000000000000000:ℚ) (6345723035022,6349966164496), powerIntervalFromScaled (204499970699074853/250000000000000000:ℚ) (7450293017608,7453516609619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24459773308762,24561743019527), powerIntervalFromScaled (104808161389/68526592000:ℚ) (24931725260392,25037887985119)⟩,⟨powerIntervalFromScaled (136642659091486679/200000000000000000:ℚ) (5722762930966,5727459249887), powerIntervalFromScaled (192577214206724853/250000000000000000:ℚ) (6822615353702,6826450313889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28609700747788,28749919495648)⟩,⟨powerIntervalFromScaled (208809703864586679/200000000000000000:ℚ) (10650933278434,10651921952086), powerIntervalFromScaled (285378001969949853/250000000000000000:ℚ) (12136454153434,12139913528132)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25404394114935,25514798244813), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25853987455261,25968464239853)⟩,⟨powerIntervalFromScaled (46842659838695039/62500000000000000:ℚ) (6554070051182,6558141107928), powerIntervalFromScaled (208944043058658821/250000000000000000:ℚ) (7688697405406,7691668068621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (24931725260392,25037887985119), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25408504813199,25518946011805)⟩,⟨powerIntervalFromScaled (43888479497801289/62500000000000000:ℚ) (5957464406208,5962001126759), powerIntervalFromScaled (197706087357458821/250000000000000000:ℚ) (7090476089182,7094060088249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28609700747788,28749919495648), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605)⟩,⟨powerIntervalFromScaled (66875826294026289/62500000000000000:ℚ) (11040664903472,11042273833963), powerIntervalFromScaled (292289875502458821/250000000000000000:ℚ) (12568886437929,12573116972913)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25853987455261,25968464239853), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26307802012478,26426426903153)⟩,⟨powerIntervalFromScaled (191398276166350863/250000000000000000:ℚ) (6761508539771,6765398609683), powerIntervalFromScaled (170664231601068707/200000000000000000:ℚ) (7926324038927,7929031796673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25408504813199,25518946011805), powerIntervalFromScaled (21332634619/13705318400:ℚ) (25890118351600,26004924030490)⟩,⟨powerIntervalFromScaled (180261210114800863/250000000000000000:ℚ) (6192959141349,6197322072301), powerIntervalFromScaled (162234174147808707/200000000000000000:ℚ) (7359342573473,7362659724511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29709477809015,29860324992723)⟩,⟨powerIntervalFromScaled (273968982940675863/250000000000000000:ℚ) (11433243136764,11435497361821), powerIntervalFromScaled (239342193392468707/200000000000000000:ℚ) (13004552582605,13009582232138)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26307802012478,26426426903153), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26765842914314,26888691802279)⟩,⟨powerIntervalFromScaled (390733926990499/500000000000000:ℚ) (6967906837566,6971607551385), powerIntervalFromScaled (870633256742610457/1000000000000000000:ℚ) (8163034818939,8165470284564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (25890118351600,26004924030490), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26376572212587,26495828921196)⟩,⟨powerIntervalFromScaled (369849743946599/500000000000000:ℚ) (6429109383104,6433284831765), powerIntervalFromScaled (831346968634310457/1000000000000000000:ℚ) (7629072947864,7632107899162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29709477809015,29860324992723), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031)⟩,⟨powerIntervalFromScaled (560817716817349/500000000000000:ℚ) (11828542127487,11831466202611), powerIntervalFromScaled (1224165052617810457/1000000000000000000:ℚ) (13443322992119,13449179205629)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26765842914314,26888691802279), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26996449837291,27121439319853)⟩,⟨powerIntervalFromScaled (101533908764620373/125000000000000000:ℚ) (7373973979380,7377276190222), powerIntervalFromScaled (432164201123919913/500000000000000000:ℚ) (8076571760781,8079107870015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26376572212587,26495828921196), powerIntervalFromScaled (216108863749/137053184000:ℚ) (26621616231579,26743131079850)⟩,⟨powerIntervalFromScaled (96668024993032873/125000000000000000:ℚ) (6862039599834,6865838577951), powerIntervalFromScaled (413248789123769913/500000000000000000:ℚ) (7563961323012,7567065697070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30548887646291,30707976090643)⟩,⟨powerIntervalFromScaled (145307050685295373/125000000000000000:ℚ) (12463604348347,12467645083173), powerIntervalFromScaled (611491039663419913/500000000000000000:ℚ) (13424321935556,13430141912000)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26996449837291,27121439319853), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27228115253484,27355264467226)⟩,⟨powerIntervalFromScaled (820166091209178061/1000000000000000000:ℚ) (7479217107221,7482410602965), powerIntervalFromScaled (10908387624960441/12500000000000000:ℚ) (8191042445981,8193445021558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (216108863749/137053184000:ℚ) (26621616231579,26743131079850), powerIntervalFromScaled (108518184801/68526592000:ℚ) (26867872686483,26991667513870)⟩,⟨powerIntervalFromScaled (782682730637978061/1000000000000000000:ℚ) (6983783252492,6987469025534), powerIntervalFromScaled (10453891433265441/12500000000000000:ℚ) (7695911285478,7698874124428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30548887646291,30707976090643), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30831472321376,30993359685061)⟩,⟨powerIntervalFromScaled (1175409872109178061/1000000000000000000:ℚ) (12667309914672,12671719061562), powerIntervalFromScaled (15456006647254191/12500000000000000:ℚ) (13641639875886,13647876654538)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27228115253484,27355264467226), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27460839794095,27590167929868)⟩,⟨powerIntervalFromScaled (828001329415980233/1000000000000000000:ℚ) (7584132881186,7587215835746), powerIntervalFromScaled (220238592961095571/250000000000000000:ℚ) (8305204917237,8307471979659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (26867872686483,26991667513870), powerIntervalFromScaled (43592775091/27410636800:ℚ) (27115342356420,27241439069308)⟩,⟨powerIntervalFromScaled (791977072715880233/1000000000000000000:ℚ) (7105623544468,7109192902500), powerIntervalFromScaled (211520371447095571/250000000000000000:ℚ) (7827992854042,7830810690191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30831472321376,30993359685061), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31115449187281,31280161515767)⟩,⟨powerIntervalFromScaled (1188337036205180233/1000000000000000000:ℚ) (12871640665103,12876424207553), powerIntervalFromScaled (312488432608570571/250000000000000000:ℚ) (13859649300669,13866309337754)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27460839794095,27590167929868), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27694624088204,27826150390968)⟩,⟨powerIntervalFromScaled (835776814685446507/1000000000000000000:ℚ) (7688706064548,7691676718376), powerIntervalFromScaled (889178302524490079/1000000000000000000:ℚ) (8419043305481,8421172945516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43592775091/27410636800:ℚ) (27115342356420,27241439069308), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27364026017684,27492446589179)⟩,⟨powerIntervalFromScaled (801227070917946507/1000000000000000000:ℚ) (7227544657102,7230994452139), powerIntervalFromScaled (855807922345590079/1000000000000000000:ℚ) (7960189743364,7962859173881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31115449187281,31280161515767), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760)⟩,⟨powerIntervalFromScaled (1201237754004046507/1000000000000000000:ℚ) (13076581915794,13081745777094), powerIntervalFromScaled (1263401518503690079/1000000000000000000:ℚ) (14078335136578,14085424826331)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27694624088204,27826150390968), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27929468762780,28063212531452)⟩,⟨powerIntervalFromScaled (33739695143956743/40000000000000000:ℚ) (7792921623310,7795778282959), powerIntervalFromScaled (35893704741865217/40000000000000000:ℚ) (8532541942440,8534532320683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27364026017684,27492446589179), powerIntervalFromScaled (219818887161/137053184000:ℚ) (27613924443769,27744690913495)⟩,⟨powerIntervalFromScaled (32417302861876743/40000000000000000:ℚ) (7349530987587,7352858133362), powerIntervalFromScaled (34619618270037217/40000000000000000:ℚ) (8092485879684,8095003566376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31687583051595,31858023754588)⟩,⟨powerIntervalFromScaled (48564475330424743/40000000000000000:ℚ) (13282119148574,13287669191928), powerIntervalFromScaled (51072949634409217/40000000000000000:ℚ) (14297682473887,14305208148658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27929468762780,28063212531452), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28165374442698,28301355029998)⟩,⟨powerIntervalFromScaled (851147854339963649/1000000000000000000:ℚ) (7896764722217,7899505759885), powerIntervalFromScaled (56590446135177691/62500000000000000:ℚ) (8645685356772,8647534703217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (219818887161/137053184000:ℚ) (27613924443769,27744690913495), powerIntervalFromScaled (6492540971/4030976000:ℚ) (27865038405385,27998172879280)⟩,⟨powerIntervalFromScaled (819593422438863649/1000000000000000000:ℚ) (7471567143266,7474768614997), powerIntervalFromScaled (54695557693190191/62500000000000000:ℚ) (8224865395373,8227228064467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31687583051595,31858023754588), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31975741822013,32149086088370)⟩,⟨powerIntervalFromScaled (1226959283221463649/1000000000000000000:ℚ) (13488238006866,13494180035515), powerIntervalFromScaled (80638765250002691/62500000000000000:ℚ) (14517676562509,14525644492865)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28165374442698,28301355029998), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28402341750757,28540578563053)⟩,⟨powerIntervalFromScaled (2146857691664349/2500000000000000:ℚ) (8000220720934,8002844574015), powerIntervalFromScaled (913491681335943287/1000000000000000000:ℚ) (8758458270370,8760164883965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (27865038405385,27998172879280), powerIntervalFromScaled (221673898867/137053184000:ℚ) (28117368670485,28252893320599)⟩,⟨powerIntervalFromScaled (2071773682336099/2500000000000000:ℚ) (7593637936198,7596710770344), powerIntervalFromScaled (884723157090543287/1000000000000000000:ℚ) (8357312623750,8359517065660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31975741822013,32149086088370), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32265296327316,32441570509825)⟩,⟨powerIntervalFromScaled (3099449536493099/2500000000000000:ℚ) (13694924291765,13701264049114), powerIntervalFromScaled (1303590876013143287/1000000000000000000:ℚ) (14738302808191,14746719203021)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28402341750757,28540578563053), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28640371307689,28780883804851)⟩,⟨powerIntervalFromScaled (173255576375737127/200000000000000000:ℚ) (8103275170379,8105780341009), powerIntervalFromScaled (921476069708957311/1000000000000000000:ℚ) (8870845594807,8872407843016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (28117368670485,28252893320599), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28370916004283,28508853068575)⟩,⟨powerIntervalFromScaled (167556114770297127/200000000000000000:ℚ) (7715728377959,7718669671976), powerIntervalFromScaled (894272996081357311/1000000000000000000:ℚ) (8489812094110,8491855163202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32265296327316,32441570509825), powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299)⟩,⟨powerIntervalFromScaled (250514667906917127/200000000000000000:ℚ) (13902163958262,13908907128007), powerIntervalFromScaled (1316935486553757311/1000000000000000000:ℚ) (14959546768856,14968417775485)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28640371307689,28780883804851), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28879463732180,29022271427424)⟩,⟨powerIntervalFromScaled (873752107798553433/1000000000000000000:ℚ) (8205913809200,8208298863794), powerIntervalFromScaled (929400126574872417/1000000000000000000:ℚ) (8982832427919,8984248746274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28370916004283,28508853068575), powerIntervalFromScaled (223528910573/137053184000:ℚ) (28625681169277,28766052951419)⟩,⟨powerIntervalFromScaled (846806577457953433/1000000000000000000:ℚ) (7837823674674,7840630586766), powerIntervalFromScaled (903778278974372417/1000000000000000000:ℚ) (8622348526980,8624227141338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32848596051860,33030809429788)⟩,⟨powerIntervalFromScaled (1265339721590053433/1000000000000000000:ℚ) (14109943111620,14117095317877), powerIntervalFromScaled (1330253926811272417/1000000000000000000:ℚ) (15181394151078,15190725855376)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28879463732180,29022271427424), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29119619640881,29264742100623)⟩,⟨powerIntervalFromScaled (176233118747262979/200000000000000000:ℚ) (8308122560390,8310386129186), powerIntervalFromScaled (234315919211734033/250000000000000000:ℚ) (9094404050513,9095672942165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (28625681169277,28766052951419), powerIntervalFromScaled (112228208213/68526592000:ℚ) (28881664925269,29024493794445)⟩,⟨powerIntervalFromScaled (171157467489202979/200000000000000000:ℚ) (7959909222263,7962578971127), powerIntervalFromScaled (228309711557284033/250000000000000000:ℚ) (8754906829549,8756617970731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32848596051860,33030809429788), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33142343017974,33327565826966)⟩,⟨powerIntervalFromScaled (255615765140862979/200000000000000000:ℚ) (14318248003886,14325814811325), powerIntervalFromScaled (335886512370309033/250000000000000000:ℚ) (15403830806682,15413629233178)⟩⟩])

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29119619640881,29264742100623), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29360839648424,29508296492130)⟩,⟨powerIntervalFromScaled (222129545116711089/250000000000000000:ℚ) (8409887528025,8412028304615), powerIntervalFromScaled (945066547030761819/1000000000000000000:ℚ) (9205545923214,9206665958480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (28881664925269,29024493794445), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29138868029385,29284176420099)⟩,⟨powerIntervalFromScaled (216180677226411089/250000000000000000:ℚ) (8081970601879,8084500466448), powerIntervalFromScaled (922654539827661819/1000000000000000000:ℚ) (8887472091322,8889012804115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33142343017974,33327565826966), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33437489212765,33625748109209)⟩,⟨powerIntervalFromScaled (322697629544036089/250000000000000000:ℚ) (14527065030516,14535051944494), powerIntervalFromScaled (1356811708738661819/1000000000000000000:ℚ) (15626842729478,15637113841477)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (231/256:ℚ) (8009465803398,8017700539424)⟩ ![
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29360839648424,29508296492130), powerIntervalFromScaled (339920949127/205579776000:ℚ) (29481848880785,29630480290310)⟩,⟨powerIntervalFromScaled (28257684147252967/31250000000000000:ℚ) (8628885478712,8630755904082), powerIntervalFromScaled (940563067479532123/1000000000000000000:ℚ) (9141347333749,9142553594332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29138868029385,29284176420099), powerIntervalFromScaled (451695350411/274106368000:ℚ) (29267927072866,29414483657644)⟩,⟨powerIntervalFromScaled (6891005709439023/7812500000000000:ℚ) (8320325002831,8322573943960), powerIntervalFromScaled (918963404212932123/1000000000000000000:ℚ) (8835428567559,8837036536956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33437489212765,33625748109209), powerIntervalFromScaled (144465012919/82231910400:ℚ) (33585587291586,33775374251452)⟩,⟨powerIntervalFromScaled (1281162938619331/976562500000000:ℚ) (14876119505943,14884818515666), powerIntervalFromScaled (1355052463593732123/1000000000000000000:ℚ) (15597209365692,15607417396302)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8009465803398,8017700539424), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (339920949127/205579776000:ℚ) (29481848880785,29630480290310), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29603124367435,29752935267473)⟩,⟨powerIntervalFromScaled (453955316720284473/500000000000000000:ℚ) (8680170713755,8681976641145), powerIntervalFromScaled (472192038781955469/500000000000000000:ℚ) (9195807928651,9196941085438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (451695350411/274106368000:ℚ) (29267927072866,29414483657644), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29397291236098,29545101647972)⟩,⟨powerIntervalFromScaled (443259226324334473/500000000000000000:ℚ) (8382170964082,8384345364231), powerIntervalFromScaled (461800357806905469/500000000000000000:ℚ) (8900828404468,8902351784465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (33585587291586,33775374251452), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621)⟩,⟨powerIntervalFromScaled (659142237260334473/500000000000000000:ℚ) (14981970004941,14990887357357), powerIntervalFromScaled (680813136289355469/500000000000000000:ℚ) (15708031935803,15718476301767)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (233/256:ℚ) (8160005741736,8167691105698)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29603124367435,29752935267473), powerIntervalFromScaled (341220253001/205579776000:ℚ) (29724666184642,29875661506476)⟩,⟨powerIntervalFromScaled (455780039222521119/500000000000000000:ℚ) (8731337669257,8733078804175), powerIntervalFromScaled (29630931331006061/31250000000000000:ℚ) (9250152637072,9251212373729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29397291236098,29545101647972), powerIntervalFromScaled (453550362117/274106368000:ℚ) (29526960612980,29676030493091)⟩,⟨powerIntervalFromScaled (445488382655671119/500000000000000000:ℚ) (8444003708670,8446102914129), powerIntervalFromScaled (1812942775886121/1953125000000000:ℚ) (8966220862698,8967658957619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621), powerIntervalFromScaled (48352766131/27410636800:ℚ) (33882833951772,34075697124847)⟩,⟨powerIntervalFromScaled (662325595951071119/500000000000000000:ℚ) (15087942587787,15097079639672), powerIntervalFromScaled (10689010659603859/7812500000000000:ℚ) (15818988869521,15829671012765)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8160005741736,8167691105698), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (341220253001/205579776000:ℚ) (29724666184642,29875661506476), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29846474408549,29998659090045)⟩,⟨powerIntervalFromScaled (91519420829790403/100000000000000000:ℚ) (8782384666809,8784060722568), powerIntervalFromScaled (118997527689334127/125000000000000000:ℚ) (9304379714042,9305365722396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453550362117/274106368000:ℚ) (29526960612980,29676030493091), powerIntervalFromScaled (45447786797/27410636800:ℚ) (29656935297246,29807270294832)⟩,⟨powerIntervalFromScaled (89542365113170403/100000000000000000:ℚ) (8505821496046,8507844860589), powerIntervalFromScaled (116605167749171627/125000000000000000:ℚ) (9031604148549,9032956270473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (33882833951772,34075697124847), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34031982748447,34226394090060)⟩,⟨powerIntervalFromScaled (133101098501090403/100000000000000000:ℚ) (15194035601591,15203393702324), powerIntervalFromScaled (171844215189521627/125000000000000000:ℚ) (15930078470948,15940999825828)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (235/256:ℚ) (8312052113681,8319169605103)⟩ ![
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29846474408549,29998659090045), powerIntervalFromScaled (913385485/548212736:ℚ) (29968549115178,30121928100770)⟩,⟨powerIntervalFromScaled (918813003657039793/1000000000000000000:ℚ) (8833310038585,8834920736275), powerIntervalFromScaled (238938828343369749/250000000000000000:ℚ) (9358487425167,9359399405175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (29656935297246,29807270294832), powerIntervalFromScaled (455405373823/274106368000:ℚ) (29787215382466,29938821154853)⟩,⟨powerIntervalFromScaled (899859092526739793/1000000000000000000:ℚ) (8567622596220,8569569481087), powerIntervalFromScaled (234361154695444749/250000000000000000:ℚ) (9096976478819,9098241947567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34031982748447,34226394090060), powerIntervalFromScaled (145651583867/82231910400:ℚ) (34181481999407,34377448229987)⟩,⟨powerIntervalFromScaled (1337363837646839793/1000000000000000000:ℚ) (15300247401684,15309827893252), powerIntervalFromScaled (345326831573794749/250000000000000000:ℚ) (16041299052359,16052461045664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8312052113681,8319169605103), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (913385485/548212736:ℚ) (29968549115178,30121928100770), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30090890380425,30245468621114)⟩,⟨powerIntervalFromScaled (92241644526611849/100000000000000000:ℚ) (8884112127267,8885657195726), powerIntervalFromScaled (959515057303707311/1000000000000000000:ℚ) (9412474046572,9413311706292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (455405373823/274106368000:ℚ) (29787215382466,29938821154853), powerIntervalFromScaled (114083219919/68526592000:ℚ) (29917800962051,30070683174637)⟩,⟨powerIntervalFromScaled (90428307199491849/100000000000000000:ℚ) (8629405289652,8631275063530), powerIntervalFromScaled (942036512656007311/1000000000000000000:ℚ) (9162336080703,9163514223820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (34181481999407,34377448229987), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158)⟩,⟨powerIntervalFromScaled (134370973368901849/100000000000000000:ℚ) (15406576351534,15416380568543), powerIntervalFromScaled (1387854161308107311/1000000000000000000:ℚ) (16152648934140,16164052985103)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (237/256:ℚ) (8465606980755,8472137946502)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30090890380425,30245468621114), powerIntervalFromScaled (343818860749/205579776000:ℚ) (30213498280067,30369280733406)⟩,⟨powerIntervalFromScaled (463002256976707981/500000000000000000:ℚ) (8934789285960,8936268461743), powerIntervalFromScaled (481629716265513199/500000000000000000:ℚ) (9466337864792,9467100920357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (29917800962051,30070683174637), powerIntervalFromScaled (26897669737/16123904000:ℚ) (30048692129247,30202856455494)⟩,⟨powerIntervalFromScaled (454347786058007981/500000000000000000:ℚ) (8691167867145,8692959906155), powerIntervalFromScaled (473308502369913199/500000000000000000:ℚ) (9227681191672,9228771344411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158), powerIntervalFromScaled (8602639373/4837171200:ℚ) (34481532292749,34680628499901)⟩,⟨powerIntervalFromScaled (675024328547407981/500000000000000000:ℚ) (15513020822655,15523050092340), powerIntervalFromScaled (697197104590263199/500000000000000000:ℚ) (16264126444678,16275773964982)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8465606980755,8472137946502), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (343818860749/205579776000:ℚ) (30213498280067,30369280733406), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30336372889758,30493364519843)⟩,⟨powerIntervalFromScaled (9295771906311617/10000000000000000:ℚ) (8985339878108,8986752905458), powerIntervalFromScaled (193397683674307881/200000000000000000:ℚ) (9520077176709,9520765352295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/16123904000:ℚ) (30048692129247,30202856455494), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30179888977142,30335341098559)⟩,⟨powerIntervalFromScaled (9130965755491617/10000000000000000:ℚ) (8752908629717,8754622317393), powerIntervalFromScaled (190237215248627881/200000000000000000:ℚ) (9293010059366,9294011564671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (34481532292749,34680628499901), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34632083548954,34832754862349)⟩,⟨powerIntervalFromScaled (13563805918993617/10000000000000000:ℚ) (15619579194525,15629834836755), powerIntervalFromScaled (280185490524427881/200000000000000000:ℚ) (16375729920297,16387622314083)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (239/256:ℚ) (8620672389796,8626598024996)⟩ ![
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30336372889758,30493364519843), powerIntervalFromScaled (345118164623/205579776000:ℚ) (30459514285029,30617720062495)⟩,⟨powerIntervalFromScaled (233283614073756519/250000000000000000:ℚ) (9035762277418,9037108908235), powerIntervalFromScaled (97070199423126927/100000000000000000:ℚ) (9573690289469,9574303317266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30179888977142,30335341098559), powerIntervalFromScaled (91823079447/54821273600:ℚ) (30311391598661,30468137204799)⟩,⟨powerIntervalFromScaled (229371516258356519/250000000000000000:ℚ) (8814625888509,8816260615784), powerIntervalFromScaled (95574370846166927/100000000000000000:ℚ) (9358320941493,9359233149983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34632083548954,34832754862349), powerIntervalFromScaled (9789210321/5482127360:ℚ) (34782985687090,34985238864435)⟩,⟨powerIntervalFromScaled (340676380553656519/250000000000000000:ℚ) (15726249854497,15736733181788), powerIntervalFromScaled (140745387442526927/100000000000000000:ℚ) (16487457705158,16499596369035)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8620672389796,8626598024996), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (345118164623/205579776000:ℚ) (30459514285029,30617720062495), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30582922541293,30742347443299)⟩,⟨powerIntervalFromScaled (936676292022992653/1000000000000000000:ℚ) (9086054867774,9087334861588), powerIntervalFromScaled (243600034901248719/250000000000000000:ℚ) (9627175520399,9627713140584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91823079447/54821273600:ℚ) (30311391598661,30468137204799), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30443200086571,30601244875007)⟩,⟨powerIntervalFromScaled (921864023386192653/1000000000000000000:ℚ) (8876317964661,8877873129847), powerIntervalFromScaled (240072470693948719/250000000000000000:ℚ) (9423612105714,9424434375667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (34782985687090,34985238864435), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894)⟩,⟨powerIntervalFromScaled (1369023432229092653/1000000000000000000:ℚ) (15833031197722,15843743515245), powerIntervalFromScaled (353493364366123719/250000000000000000:ℚ) (16599308151188,16611694474238)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (241/256:ℚ) (8777250373182,8782551722141)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30582922541293,30742347443299), powerIntervalFromScaled (115472489499/68526592000:ℚ) (30706597733840,30867246744065)⟩,⟨powerIntervalFromScaled (940202678975181571/1000000000000000000:ℚ) (9136216043168,9137429167104), powerIntervalFromScaled (978082834075723361/1000000000000000000:ℚ) (9680531196940,9680993157642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30443200086571,30601244875007), powerIntervalFromScaled (460970408941/274106368000:ℚ) (30575314533480,30734664209804)⟩,⟨powerIntervalFromScaled (926230433502981571/1000000000000000000:ℚ) (8937983189219,8939458197990), powerIntervalFromScaled (964824580649623361/1000000000000000000:ℚ) (9488881829541,9489613526876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894), powerIntervalFromScaled (147431440289/82231910400:ℚ) (35085843034778,35291280250267)⟩,⟨powerIntervalFromScaled (1375334306206781571/1000000000000000000:ℚ) (15939921627065,15950864232654), powerIntervalFromScaled (1420486184695923361/1000000000000000000:ℚ) (16711279617996,16723914981785)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8777250373182,8782551722141), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (115472489499/68526592000:ℚ) (30706597733840,30867246744065), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30830539937841,30992418046472)⟩,⟨powerIntervalFromScaled (471856799196392851/500000000000000000:ℚ) (9186244207617,9187390236370), powerIntervalFromScaled (490875028656919521/500000000000000000:ℚ) (9733755656562,9734141713839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (460970408941/274106368000:ℚ) (30575314533480,30734664209804), powerIntervalFromScaled (230948957397/137053184000:ℚ) (30707735031836,30868395309642)⟩,⟨powerIntervalFromScaled (465292639178392851/500000000000000000:ℚ) (8999619903025,9001014168402), powerIntervalFromScaled (484673891815419521/500000000000000000:ℚ) (9554128400241,9554768898502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (35085843034778,35291280250267), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35237798456686,35444837864900)⟩,⟨powerIntervalFromScaled (690819064243292851/500000000000000000:ℚ) (16046919553022,16058093737182), powerIntervalFromScaled (713496019578319521/500000000000000000:ℚ) (16823370472801,16836256251382)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (243/256:ℚ) (8935342949056,8940000906158)⟩ ![
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30830539937841,30992418046472), powerIntervalFromScaled (347716772371/205579776000:ℚ) (30954749228347,31117861432072)⟩,⟨powerIntervalFromScaled (473604515798784249/500000000000000000:ℚ) (9236137775092,9237216490891), powerIntervalFromScaled (39416071563055029/40000000000000000:ℚ) (9786847246695,9787157164499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (30707735031836,30868395309642), powerIntervalFromScaled (462825420647/274106368000:ℚ) (30840461673930,31002438274805)⟩,⟨powerIntervalFromScaled (467464270498534249/500000000000000000:ℚ) (9061226456615,9062539398946), powerIntervalFromScaled (38954378933987029/40000000000000000:ℚ) (9619350114732,9619898795072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35237798456686,35444837864900), powerIntervalFromScaled (148024725763/82231910400:ℚ) (35390105185238,35598753580940)⟩,⟨powerIntervalFromScaled (693967441741034249/500000000000000000:ℚ) (16154023393649,16165430439568), powerIntervalFromScaled (57339640158527029/40000000000000000:ℚ) (16935579090335,16948716650262)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8935342949056,8940000906158), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (347716772371/205579776000:ℚ) (30954749228347,31117861432072), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31079225680290,31243576982288)⟩,⟨powerIntervalFromScaled (190137791998262583/200000000000000000:ℚ) (9285895169443,9286906362029), powerIntervalFromScaled (15453718893854749/15625000000000000:ℚ) (9839804324662,9840037874814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (462825420647/274106368000:ℚ) (30840461673930,31002438274805), powerIntervalFromScaled (927505853/548212736:ℚ) (30973494551895,31136793205404)⟩,⟨powerIntervalFromScaled (187852040909922583/200000000000000000:ℚ) (9122801210126,9124032257069), powerIntervalFromScaled (15286869242473499/15625000000000000:ℚ) (9684545279488,9685001530650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (35390105185238,35598753580940), powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345)⟩,⟨powerIntervalFromScaled (278844911136082583/200000000000000000:ℚ) (16261231574482,16272872758037), powerIntervalFromScaled (44999470697262623/31250000000000000:ℚ) (17047903852800,17061294553132)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (245/256:ℚ) (9094952121541,9098947432133)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31079225680290,31243576982288), powerIntervalFromScaled (69803215249/41115955200:ℚ) (31203969368482,31369564778415)⟩,⟨powerIntervalFromScaled (954153365054793723/1000000000000000000:ℚ) (9335514824328,9336458290915), powerIntervalFromScaled (992658697632826617/1000000000000000000:ℚ) (9892625257594,9892782219749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (30973494551895,31136793205404), powerIntervalFromScaled (464680432353/274106368000:ℚ) (31106833757709,31271460201386)⟩,⟨powerIntervalFromScaled (943580252215293723/1000000000000000000:ℚ) (9184342533190,9185491119695), powerIntervalFromScaled (982848239929926617/1000000000000000000:ℚ) (9749712210440,9750075428742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345), powerIntervalFromScaled (49539337079/27410636800:ℚ) (35695772984995,35907659776878)⟩,⟨powerIntervalFromScaled (1400507129641793723/1000000000000000000:ℚ) (16368542528455,16380419118225), powerIntervalFromScaled (1446468197479126617/1000000000000000000:ℚ) (17160343149758,17173988342069)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9094952121541,9098947432133), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (69803215249/41115955200:ℚ) (31203969368482,31369564778415), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31328980367618,31495824901622)⟩,⟨powerIntervalFromScaled (14962534817928937/15625000000000000:ℚ) (9384995183139,9385870728390), powerIntervalFromScaled (996263834368142971/1000000000000000000:ℚ) (9945308422378,9945388584000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (464680432353/274106368000:ℚ) (31106833757709,31271460201386), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31240479383191,31406439362528)⟩,⟨powerIntervalFromScaled (29621520852192249/31250000000000000:ℚ) (9245848804846,9246914373137), powerIntervalFromScaled (987325280458742971/1000000000000000000:ℚ) (9814849232890,9815118822205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (35695772984995,35907659776878), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35849134267111,36062650486106)⟩,⟨powerIntervalFromScaled (43961955937460999/31250000000000000:ℚ) (16475954695832,16488067953103), powerIntervalFromScaled (1452946392816542971/1000000000000000000:ℚ) (17272895378080,17286796406467)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (247/256:ℚ) (9256079880949,9259393142221)⟩ ![
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31328980367618,31495824901622), powerIntervalFromScaled (116771793373/68526592000:ℚ) (31454258752273,31622357432950)⟩,⟨powerIntervalFromScaled (961035531506680051/1000000000000000000:ℚ) (9434334698940,9435142134932), powerIntervalFromScaled (999853399509331389/1000000000000000000:ℚ) (9997852205574,9997855361903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31240479383191,31406439362528), powerIntervalFromScaled (466535444059/274106368000:ℚ) (31374431520007,31541730788439)⟩,⟨powerIntervalFromScaled (952185433063980051/1000000000000000000:ℚ) (9307318413437,9308300412997), powerIntervalFromScaled (991790735058231389/1000000000000000000:ℚ) (9879954681403,9880130053147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35849134267111,36062650486106), powerIntervalFromScaled (149211296711/82231910400:ℚ) (36002847277694,36217999755410)⟩,⟨powerIntervalFromScaled (1413050921455980051/1000000000000000000:ℚ) (16583466524134,16595817702911), powerIntervalFromScaled (1459417631755331389/1000000000000000000:ℚ) (17385558941870,17399717142960)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9256079880949,9259393142221), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (116771793373/68526592000:ℚ) (31454258752273,31622357432950), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31579804596907,31749162453314)⟩,⟨powerIntervalFromScaled (964453256246957883/1000000000000000000:ℚ) (9483531834386,9484270980584), powerIntervalFromScaled (1003427373236662219/1000000000000000000:ℚ) (10050180957375,10050255003359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (466535444059/274106368000:ℚ) (31374431520007,31541730788439), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31508690259665,31677334578563)⟩,⟨powerIntervalFromScaled (956470533020357883/1000000000000000000:ℚ) (9368749756527,9369647644077), powerIntervalFromScaled (996244585761562219/1000000000000000000:ℚ) (9945026899736,9945107472847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (36002847277694,36217999755410), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974)⟩,⟨powerIntervalFromScaled (1419312108789057883/1000000000000000000:ℚ) (16691076468061,16703666815076), powerIntervalFromScaled (1465881897802662219/1000000000000000000:ℚ) (17498332252384,17512748955345)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (249/256:ℚ) (9418728203993,9421339865839)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31579804596907,31749162453314), powerIntervalFromScaled (351614683993/205579776000:ℚ) (31705617975861,31876240043503)⟩,⟨powerIntervalFromScaled (967855384359901809/1000000000000000000:ℚ) (9532585061674,9533255744897), powerIntervalFromScaled (503492867906322269/500000000000000000:ℚ) (10102363783855,10102515221441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31508690259665,31677334578563), powerIntervalFromScaled (93678091153/54821273600:ℚ) (31643255693521,31813250832177)⟩,⟨powerIntervalFromScaled (960743950635701809/1000000000000000000:ℚ) (9430141240806,9430954480286), powerIntervalFromScaled (500343407340022269/500000000000000000:ℚ) (10010049441651,10010064240737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974), powerIntervalFromScaled (29960916437/16446382080:ℚ) (36311328904124,36529774430797)⟩,⟨powerIntervalFromScaled (1425566136844701809/1000000000000000000:ℚ) (16798782989433,16811613744153), powerIntervalFromScaled (736169587271022269/500000000000000000:ℚ) (17611213727975,17625890254521)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9418728203993,9421339865839), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (351614683993/205579776000:ℚ) (31705617975861,31876240043503), powerIntervalFromScaled (11742144531/6852659200:ℚ) (31831698963359,32003590284181)⟩,⟨powerIntervalFromScaled (971241897712849687/1000000000000000000:ℚ) (9581492862460,9582094916851), powerIntervalFromScaled (1010528467582013383/1000000000000000000:ℚ) (10154402264227,10154631275024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93678091153/54821273600:ℚ) (31643255693521,31813250832177), powerIntervalFromScaled (234658980809/137053184000:ℚ) (31778127912776,31949479648394)⟩,⟨powerIntervalFromScaled (965005669478849687/1000000000000000000:ℚ) (9491491282001,9492219344557), powerIntervalFromScaled (1005117404003313383/1000000000000000000:ℚ) (10074954328909,10075065066255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (36311328904124,36529774430797), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36466097729457,36686200064682)⟩,⟨powerIntervalFromScaled (1431812990539149687/1000000000000000000:ℚ) (16906584557102,16919656951743), powerIntervalFromScaled (1478789445632113383/1000000000000000000:ℚ) (17724201794007,17739139458408)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (251/256:ℚ) (9582899053986,9584789419852)⟩ ![
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (31831698963359,32003590284181), powerIntervalFromScaled (352913987867/205579776000:ℚ) (31958047633508,32131213255886)⟩,⟨powerIntervalFromScaled (243653194562152453/250000000000000000:ℚ) (9630253727804,9630786994799), powerIntervalFromScaled (253513887242597323/250000000000000000:ℚ) (10206294830758,10206601588720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (31778127912776,31949479648394), powerIntervalFromScaled (470245467471/274106368000:ℚ) (31913307008479,32086021126162)⟩,⟨powerIntervalFromScaled (242313918297577453/250000000000000000:ℚ) (9552798304791,9553440668753), powerIntervalFromScaled (252384083999497323/250000000000000000:ℚ) (10139820512864,10140027747068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36466097729457,36686200064682), powerIntervalFromScaled (50132622553/27410636800:ℚ) (36621218702235,36842984714249)⟩,⟨powerIntervalFromScaled (359513163714602453/250000000000000000:ℚ) (17014479646901,17027794906431), powerIntervalFromScaled (371308173701672323/250000000000000000:ℚ) (17837294882804,17852494991895)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9582899053986,9584789419852), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (352913987867/205579776000:ℚ) (31958047633508,32131213255886), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32084664060301,32259109039032)⟩,⟨powerIntervalFromScaled (244492001996139691/250000000000000000:ℚ) (9678866158097,9679330486397), powerIntervalFromScaled (508783480242126383/500000000000000000:ℚ) (10258039925044,10258424596498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (470245467471/274106368000:ℚ) (31913307008479,32086021126162), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32048793071524,32222875364263)⟩,⟨powerIntervalFromScaled (243373486370414691/250000000000000000:ℚ) (9614060742719,9614616893581), powerIntervalFromScaled (506971796503676383/500000000000000000:ℚ) (10204646380580,10204950662787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (36621218702235,36842984714249), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925)⟩,⟨powerIntervalFromScaled (361071278714314691/250000000000000000:ℚ) (17122466741564,17136026083718), powerIntervalFromScaled (745834452936776383/500000000000000000:ℚ) (17950491433573,17965955286761)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (253/256:ℚ) (9748594381038,9749743608767)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32084664060301,32259109039032), powerIntervalFromScaled (118071097247/68526592000:ℚ) (32211548317614,32387277713909)⟩,⟨powerIntervalFromScaled (981307569013054177/1000000000000000000:ℚ) (9727328663017,9727723908553), powerIntervalFromScaled (1021062682709816579/1000000000000000000:ℚ) (10309635997939,10310098741614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32048793071524,32222875364263), powerIntervalFromScaled (472100479177/274106368000:ℚ) (32184586192653,32360042461318)⟩,⟨powerIntervalFromScaled (977720470135354177/1000000000000000000:ℚ) (9675277038112,9675746468520), powerIntervalFromScaled (1018339157450716579/1000000000000000000:ℚ) (10269430327859,10269832201780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925), powerIntervalFromScaled (150991153133/82231910400:ℚ) (36932517507162,37157631513952)⟩,⟨powerIntervalFromScaled (1450510355658954177/1000000000000000000:ℚ) (17230544330672,17244348965956), powerIntervalFromScaled (1498098062714116579/1000000000000000000:ℚ) (18063789892340,18079518781613)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9748594381038,9749743608767), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (118071097247/68526592000:ℚ) (32211548317614,32387277713909), powerIntervalFromScaled (177431471839/102789888000:ℚ) (32338700479208,32515719360682)⟩,⟨powerIntervalFromScaled (196926288699866087/200000000000000000:ℚ) (9775639761444,9775965787350), powerIntervalFromScaled (512271348156462889/500000000000000000:ℚ) (10361081509501,10361622476564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (472100479177/274106368000:ℚ) (32184586192653,32360042461318), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32320686462459,32497522515784)⟩,⟨powerIntervalFromScaled (196387046200646087/200000000000000000:ℚ) (9736445641988,9736827851717), powerIntervalFromScaled (511361505911562889/500000000000000000:ℚ) (10334170759167,10334670761091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (36932517507162,37157631513952), powerIntervalFromScaled (296642737/161239040:ℚ) (37088695547396,37315493890383)⟩,⟨powerIntervalFromScaled (291345672490826087/200000000000000000:ℚ) (17338710910568,17352762042274), powerIntervalFromScaled (752260074641512889/500000000000000000:ℚ) (18177188711892,18193183921828)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (255/256:ℚ) (9915816122250,9916204224908)⟩ ![
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (32338700479208,32515719360682), powerIntervalFromScaled (71102519123/41115955200:ℚ) (32466120618728,32644434059393)⟩,⟨powerIntervalFromScaled (246984903420537437/250000000000000000:ℚ) (9823797981418,9824054657999), powerIntervalFromScaled (257001745509391537/250000000000000000:ℚ) (10412374928924,10412994263005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32320686462459,32497522515784), powerIntervalFromScaled (473955490883/274106368000:ℚ) (32457093971380,32635315625954)⟩,⟨powerIntervalFromScaled (246534553001812437/250000000000000000:ℚ) (9797565013994,9797859509931), powerIntervalFromScaled (256773784673416537/250000000000000000:ℚ) (10398866087531,10399464746351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37088695547396,37315493890383), powerIntervalFromScaled (151584438607/82231910400:ℚ) (37245226151244,37473715735085)⟩,⟨powerIntervalFromScaled (365734780125237437/250000000000000000:ℚ) (17446964984317,17461263808527), powerIntervalFromScaled (377733787401691537/250000000000000000:ℚ) (18290686351699,18306949159473)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915816122250,9916204224908), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (71102519123/41115955200:ℚ) (32466120618728,32644434059393), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (495616030936287231/500000000000000000:ℚ) (9871801860071,9871989064770), powerIntervalFromScaled (4125822082825159/4000000000000000:ℚ) (10463514734491,10464212571715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473955490883/274106368000:ℚ) (32457093971380,32635315625954), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (495164698568887231/500000000000000000:ℚ) (9858633622308,9858839918433), powerIntervalFromScaled (4125822082825159/4000000000000000:ℚ) (10463514734491,10464212571715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (37245226151244,37473715735085), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (734571307562087231/500000000000000000:ℚ) (17555305061625,17569852767226), powerIntervalFromScaled (6069372191136359/4000000000000000:ℚ) (18404281277868,18420812953263)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T6Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T6Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T6Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T6Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T6Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T6Pack4Fast.wy smallRowParametersB5T6Pack4Fast.wz smallRowParametersB5T6Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T7Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)]⟩,(5992953273129/8000000000000:ℚ),(5589273273129/8000000000000:ℚ),(-53189/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (747574441/6424368000:ℚ) (95979816361,98066725524)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132843300531299853/250000000000000000:ℚ) (3959848357021,3965243448410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (316738968457,321841982503)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (367153283706,372813509804)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (95979816361,98066725524), powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951)⟩,⟨powerIntervalFromScaled (417270284966694543/1000000000000000000:ℚ) (2778864937735,2784099807614), powerIntervalFromScaled (432882156402713229/500000000000000000:ℚ) (8096237734828,8098751071593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (316738968457,321841982503), powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457)⟩,⟨powerIntervalFromScaled (377312384616094543/1000000000000000000:ℚ) (2397826925643,2402864765048), powerIntervalFromScaled (421844198797913229/500000000000000000:ℚ) (7795575085303,7798428815685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (367153283706,372813509804), powerIntervalFromScaled (927505853/2141456000:ℚ) (1640862566348,1654649957005)⟩,⟨powerIntervalFromScaled (354689804361294543/1000000000000000000:ℚ) (2190160838849,2195054599678), powerIntervalFromScaled (419323483035463229/500000000000000000:ℚ) (7727421694281,7730350240381)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1419066663407,1431952825502)⟩,⟨powerIntervalFromScaled (730411933904181199/1000000000000000000:ℚ) (6311187039604,6315457730295), powerIntervalFromScaled (209195824825086877/250000000000000000:ℚ) (7702275561828,7705231489761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1825642499063,1840073236740)⟩,⟨powerIntervalFromScaled (689599892780381199/1000000000000000000:ℚ) (5801310474829,5805954926820), powerIntervalFromScaled (199257486326586877/250000000000000000:ℚ) (7172142159559,7175646662962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1640862566348,1654649957005), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2116224099825,2131493711136)⟩,⟨powerIntervalFromScaled (660457845340781199/1000000000000000000:ℚ) (5445680132073,5450546620070), powerIntervalFromScaled (193624759726386877/250000000000000000:ℚ) (6877058034314,6880843217687)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1419066663407,1431952825502), powerIntervalFromScaled (437175413/1007744000:ℚ) (1646568857388,1660377509259)⟩,⟨powerIntervalFromScaled (192744444253749551/250000000000000000:ℚ) (6831297359585,6835124424457), powerIntervalFromScaled (164930146565367413/200000000000000000:ℚ) (7539210792049,7542341339937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1825642499063,1840073236740), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2051799426791,2066899997727)⟩,⟨powerIntervalFromScaled (182581382042049551/250000000000000000:ℚ) (6310093219477,6314364778558), powerIntervalFromScaled (156798629852247413/200000000000000000:ℚ) (7000921095747,7004590681449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2116224099825,2131493711136), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2378377692901,2394244021780)⟩,⟨powerIntervalFromScaled (174397781440724551/250000000000000000:ℚ) (5900070508568,5904647532649), powerIntervalFromScaled (150986997837007413/200000000000000000:ℚ) (6624045399806,6628056466784)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1646568857388,1660377509259), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1892327896524,1906968989160)⟩,⟨powerIntervalFromScaled (387201241253887971/500000000000000000:ℚ) (6875801939672,6879588278640), powerIntervalFromScaled (41374190894016061/50000000000000000:ℚ) (7577188974257,7580279311219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2051799426791,2066899997727), powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927)⟩,⟨powerIntervalFromScaled (367155560565537971/500000000000000000:ℚ) (6360609879115,6364841043021), powerIntervalFromScaled (39348038047001061/50000000000000000:ℚ) (7039781199935,7043413852833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2378377692901,2394244021780), powerIntervalFromScaled (927505853/1713164800:ℚ) (2657038427729,2673392099813)⟩,⟨powerIntervalFromScaled (348880085721237971/500000000000000000:ℚ) (5902165377698,5906740945076), powerIntervalFromScaled (37715146716451061/50000000000000000:ℚ) (6615921659490,6619939746855)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1892327896524,1906968989160), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2156532996363,2171903724102)⟩,⟨powerIntervalFromScaled (773614282590506601/1000000000000000000:ℚ) (6865551033192,6869346790303), powerIntervalFromScaled (826132844327019341/1000000000000000000:ℚ) (7559071294556,7562180849286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369)⟩,⟨powerIntervalFromScaled (734491612163806601/1000000000000000000:ℚ) (6362900594860,6367129913017), powerIntervalFromScaled (786145946154019341/1000000000000000000:ℚ) (7029104612213,7032747443638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2657038427729,2673392099813), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2952342385042,2969064643627)⟩,⟨powerIntervalFromScaled (693898190638006601/1000000000000000000:ℚ) (5854365423664,5858973956962), powerIntervalFromScaled (749661791206519341/1000000000000000000:ℚ) (6556366547091,6560435652403)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2156532996363,2171903724102), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2439363693833,2455349042172)⟩,⟨powerIntervalFromScaled (768624857606331053/1000000000000000000:ℚ) (6800774025906,6804628776555), powerIntervalFromScaled (32824461218467221/40000000000000000:ℚ) (7485169200838,7488356482878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900)⟩,⟨powerIntervalFromScaled (730884932533531053/1000000000000000000:ℚ) (6317175849936,6321441781146), powerIntervalFromScaled (31262784208907221/40000000000000000:ℚ) (6969236116674,6972935581588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2952342385042,2969064643627), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3264420041074,3281383072689)⟩,⟨powerIntervalFromScaled (686021454554631053/1000000000000000000:ℚ) (5757258068021,5761931802659), powerIntervalFromScaled (29641223663751221/40000000000000000:ℚ) (6446066856108,6450228346169)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2439363693833,2455349042172), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2740990870336,2757464110799)⟩,⟨powerIntervalFromScaled (94931099727382743/125000000000000000:ℚ) (6682152847564,6686113273650), powerIntervalFromScaled (405468582394187381/500000000000000000:ℚ) (7356236301800,7359556619173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356)⟩,⟨powerIntervalFromScaled (90438940457920243/125000000000000000:ℚ) (6224023799522,6228362812621), powerIntervalFromScaled (386627862153037381/500000000000000000:ℚ) (6860889422964,6864689455554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3264420041074,3281383072689), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3593396749819,3610463984142)⟩,⟨powerIntervalFromScaled (84268601310595243/125000000000000000:ℚ) (5611866029334,5616632875071), powerIntervalFromScaled (364215765032137381/500000000000000000:ℚ) (6286132006411,6290422518478)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2740990870336,2757464110799), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3061577616856,3078400756611)⟩,⟨powerIntervalFromScaled (5968831120147887/8000000000000000:ℚ) (6510827513134,6514935093917), powerIntervalFromScaled (199282751831345163/250000000000000000:ℚ) (7173474597899,7176977792913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356), powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537)⟩,⟨powerIntervalFromScaled (5699157370607087/8000000000000000:ℚ) (6084412428260,6088857128989), powerIntervalFromScaled (190307959354020163/250000000000000000:ℚ) (6705150735319,6709090913336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3593396749819,3610463984142), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3939393164063,3956419551255)⟩,⟨powerIntervalFromScaled (5266416084432687/8000000000000000:ℚ) (5419656698258,5424538120580), powerIntervalFromScaled (177972604844270163/250000000000000000:ℚ) (6078103637013,6082553003279)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3061577616856,3078400756611), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4536548075956,4553179285496)⟩,⟨powerIntervalFromScaled (153781003724328061/250000000000000000:ℚ) (4906883993434,4912021066718), powerIntervalFromScaled (647119184441413/800000000000000:ℚ) (7329163701945,7332511533773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767)⟩,⟨powerIntervalFromScaled (148670194292553061/250000000000000000:ℚ) (4669814914773,4675044036174), powerIntervalFromScaled (620167814041173/800000000000000:ℚ) (6886306088756,6890082753634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3939393164063,3956419551255), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5495843947040,5511095502471)⟩,⟨powerIntervalFromScaled (129833098299953061/250000000000000000:ℚ) (3829080012465,3834486185164), powerIntervalFromScaled (576893940664853/800000000000000:ℚ) (6193872554601,6198234785541)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4536548075956,4553179285496), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (337017596202312769/500000000000000000:ℚ) (5610480377759,5615248084496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (326784891886762769/500000000000000000:ℚ) (5362672208505,5367585690843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5495843947040,5511095502471), powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001)⟩,⟨powerIntervalFromScaled (380411658936783307/1000000000000000000:ℚ) (2426738816477,2431794562744), powerIntervalFromScaled (289052802648112769/500000000000000000:ℚ) (4480359322215,4485649331570)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141)⟩,⟨powerIntervalFromScaled (396027004859/10000000000000:ℚ) (88207147649,88822567013), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016)⟩,⟨powerIntervalFromScaled (64545727499/625000000000:ℚ) (359233648913,360994185063), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001), powerIntervalFromScaled (927505853/856582400:ℚ) (11865257043272,11874699442669)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (112903050065721939/250000000000000000:ℚ) (3120265555240,3125611208284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (123427550420095163/250000000000000000:ℚ) (3555502477357,3560910326139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (357470351016718801/1000000000000000000:ℚ) (2215361940708,2220274677775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11865257043272,11874699442669), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17559689411049,17605733256078)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (144105854991695163/250000000000000000:ℚ) (4461271452609,4466566951897)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20179190350068,20245191725271)⟩,⟨powerIntervalFromScaled (13563731058921787/100000000000000000:ℚ) (535592636960,537901629406), powerIntervalFromScaled (322250733484313229/500000000000000000:ℚ) (5254009396693,5258981540523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (212734611073013229/500000000000000000:ℚ) (2859227313245,2864493545787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17559689411049,17605733256078), powerIntervalFromScaled (12057576089/8565824000:ℚ) (20857168920198,20928604314861)⟩,⟨powerIntervalFromScaled (21776135498131787/100000000000000000:ℚ) (1071679462276,1075202943225), powerIntervalFromScaled (356421362963813229/500000000000000000:ℚ) (6090019866887,6094460412685)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20179190350068,20245191725271), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22029039268575,22110109084834)⟩,⟨powerIntervalFromScaled (96587572314630457/250000000000000000:ℚ) (2482444191040,2487533015899), powerIntervalFromScaled (674728242772180397/1000000000000000000:ℚ) (5618934298739,5623696744661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531)⟩,⟨powerIntervalFromScaled (42246583897005457/250000000000000000:ℚ) (739116321196,741951422997), powerIntervalFromScaled (422551396241880397/1000000000000000000:ℚ) (2830544749901,2835800174672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (20857168920198,20928604314861), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22620112121419,22706153321868)⟩,⟨powerIntervalFromScaled (113537036567880457/250000000000000000:ℚ) (3145969761175,3151321452763), powerIntervalFromScaled (734332666475580397/1000000000000000000:ℚ) (6360883309739,6365114253392)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22029039268575,22110109084834), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23965921495326,24063549390898)⟩,⟨powerIntervalFromScaled (467678726919294543/1000000000000000000:ℚ) (3284239945182,3289618884356), powerIntervalFromScaled (38833533065081021/50000000000000000:ℚ) (6905327732324,6909086818831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611)⟩,⟨powerIntervalFromScaled (217521022545294543/1000000000000000000:ℚ) (1069947026768,1073467364304), powerIntervalFromScaled (24461470008646021/50000000000000000:ℚ) (3508324688515,3513729762495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22620112121419,22706153321868), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24459773308762,24561743019527)⟩,⟨powerIntervalFromScaled (526786012203694543/1000000000000000000:ℚ) (3909865209190,3915265297045), powerIntervalFromScaled (41324501208226021/50000000000000000:ℚ) (7563860034395,7566964515809)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23965921495326,24063549390898), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24967161171297,25073640425148)⟩,⟨powerIntervalFromScaled (37852205966138789/62500000000000000:ℚ) (4796385157122,4801567278975), powerIntervalFromScaled (193471025207449853/250000000000000000:ℚ) (6869059598305,6872852134408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21934622395592,22014904931045)⟩,⟨powerIntervalFromScaled (20037713144320039/62500000000000000:ℚ) (1888799574206,1893431870449), powerIntervalFromScaled (117002637854874853/250000000000000000:ℚ) (3287654542155,3293034044425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24459773308762,24561743019527), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25408504813199,25518946011805)⟩,⟨powerIntervalFromScaled (40938779800113789/62500000000000000:ℚ) (5380120822653,5385024582279), powerIntervalFromScaled (204603664873874853/250000000000000000:ℚ) (7455828529171,7459046374076)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24967161171297,25073640425148), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25990350352892,26106069667007)⟩,⟨powerIntervalFromScaled (323701884931449/500000000000000:ℚ) (5288709916184,5293663682531), powerIntervalFromScaled (164257086878148707/200000000000000000:ℚ) (7494176965092,7497354830239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21934622395592,22014904931045), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487)⟩,⟨powerIntervalFromScaled (172074946146199/500000000000000:ℚ) (2095469881675,2100288487521), powerIntervalFromScaled (99288708007748707/200000000000000000:ℚ) (3584379514129,3589788606602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25408504813199,25518946011805), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26376572212587,26495828921196)⟩,⟨powerIntervalFromScaled (345769067026549/500000000000000:ℚ) (5825215681035,5829844036800), powerIntervalFromScaled (172052271961928707/200000000000000000:ℚ) (8020952762003,8023552894858)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25990350352892,26106069667007), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27035550634869,27160903987257)⟩,⟨powerIntervalFromScaled (688727870565146507/1000000000000000000:ℚ) (5790565613812,5795217253605), powerIntervalFromScaled (434137434494119913/500000000000000000:ℚ) (8130658319135,8133131629461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059)⟩,⟨powerIntervalFromScaled (366726276742446507/1000000000000000000:ℚ) (2299907740639,2304881086886), powerIntervalFromScaled (261963308534219913/500000000000000000:ℚ) (3878810696475,3884213416437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26376572212587,26495828921196), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27364026017684,27492446589179)⟩,⟨powerIntervalFromScaled (727350056534646507/1000000000000000000:ℚ) (6272463132595,6276764396501), powerIntervalFromScaled (450714564590219913/500000000000000000:ℚ) (8589532669569,8591452283065)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27035550634869,27160903987257), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27566423923047,27696743665832)⟩,⟨powerIntervalFromScaled (761756041548863649/1000000000000000000:ℚ) (6711916761476,6715850960400), powerIntervalFromScaled (34427829279385217/40000000000000000:ℚ) (8026887214030,8029480542589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24055295656094,24153705795497)⟩,⟨powerIntervalFromScaled (420479208653763649/1000000000000000000:ℚ) (2810230741277,2815478253350), powerIntervalFromScaled (20255677798045217/40000000000000000:ℚ) (3690105507340,3695516256095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27364026017684,27492446589179), powerIntervalFromScaled (6492540971/4030976000:ℚ) (27865038405385,27998172879280)⟩,⟨powerIntervalFromScaled (794603579830363649/1000000000000000000:ℚ) (7140175679297,7143711463106), powerIntervalFromScaled (35633546133177217/40000000000000000:ℚ) (8442086056522,8444187604047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27566423923047,27696743665832), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28102822650424,28238209224936)⟩,⟨powerIntervalFromScaled (156537219821537127/200000000000000000:ℚ) (6983827288726,6987513020254), powerIntervalFromScaled (883254747524243287/1000000000000000000:ℚ) (8336997903838,8339226815879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24055295656094,24153705795497), powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514)⟩,⟨powerIntervalFromScaled (86314654482477127/200000000000000000:ℚ) (2919526802746,2924814381997), powerIntervalFromScaled (518860204582043287/1000000000000000000:ℚ) (3823980310663,3829386783975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (27865038405385,27998172879280), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28370916004283,28508853068575)⟩,⟨powerIntervalFromScaled (162509509468297127/200000000000000000:ℚ) (7377648934466,7380947386094), powerIntervalFromScaled (910319131888143287/1000000000000000000:ℚ) (8713928297062,8715691526915)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28102822650424,28238209224936), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28644754251166,28785308738856)⟩,⟨powerIntervalFromScaled (160700297112142979/200000000000000000:ℚ) (7257623655324,7261043486744), powerIntervalFromScaled (905703857718072417/1000000000000000000:ℚ) (8649277023280,8651121857015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24932927732241,25039101194102)⟩,⟨powerIntervalFromScaled (88484024898362979/200000000000000000:ℚ) (3027658638339,3032979935981), powerIntervalFromScaled (531083103242672417/1000000000000000000:ℚ) (3956681401909,3962076837512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28370916004283,28508853068575), powerIntervalFromScaled (112228208213/68526592000:ℚ) (28881664925269,29024493794445)⟩,⟨powerIntervalFromScaled (166062164189322979/200000000000000000:ℚ) (7615145957335,7618195826579), powerIntervalFromScaled (929622363276972417/1000000000000000000:ℚ) (8985979615272,8987391802808)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28644754251166,28785308738856), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29192226103266,29338050221581)⟩,⟨powerIntervalFromScaled (412100585239334473/500000000000000000:ℚ) (7533189872934,7536326769954), powerIntervalFromScaled (928041919975861819/1000000000000000000:ℚ) (8963605901022,8965047419856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24932927732241,25039101194102), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313)⟩,⟨powerIntervalFromScaled (226509259293084473/500000000000000000:ℚ) (3134511650425,3139860688512), powerIntervalFromScaled (543059265549061819/1000000000000000000:ℚ) (4088089142392,4093467200832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (28881664925269,29024493794445), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29397291236098,29545101647972)⟩,⟨powerIntervalFromScaled (423946118944484473/500000000000000000:ℚ) (7852550421055,7855340934849), powerIntervalFromScaled (948747062614961819/1000000000000000000:ℚ) (9258118685616,9259167620633)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29192226103266,29338050221581), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29745245529455,29896441627779)⟩,⟨powerIntervalFromScaled (84478414407491849/100000000000000000:ℚ) (7810413222507,7813250548031), powerIntervalFromScaled (1855991825629871/1953125000000000:ℚ) (9279868954768,9280888346091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25827401959842,25941636891859)⟩,⟨powerIntervalFromScaled (46336723092611849/100000000000000000:ℚ) (3239975634507,3245346799833), powerIntervalFromScaled (135446128205687/244140625000000:ℚ) (4218087968683,4223442726885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29397291236098,29545101647972), powerIntervalFromScaled (114083219919/68526592000:ℚ) (29917800962051,30070683174637)⟩,⟨powerIntervalFromScaled (86529065735811849/100000000000000000:ℚ) (8089748956506,8092269814796), powerIntervalFromScaled (15120187022004593/15625000000000000:ℚ) (9530227044039,9530901026809)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29745245529455,29896441627779), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30303819798093,30460490853751)⟩,⟨powerIntervalFromScaled (865249416465592653/1000000000000000000:ℚ) (8089184060680,8091705573412), powerIntervalFromScaled (486190222282763199/500000000000000000:ℚ) (9597953518056,9598532391878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25827401959842,25941636891859), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706)⟩,⟨powerIntervalFromScaled (473465059504292653/1000000000000000000:ℚ) (3343944549036,3349332586685), powerIntervalFromScaled (283133001880513199/500000000000000000:ℚ) (4346566196155,4351892140719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (29917800962051,30070683174637), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30443200086571,30601244875007)⟩,⟨powerIntervalFromScaled (882504959725192653/1000000000000000000:ℚ) (8326631015605,8328872387109), powerIntervalFromScaled (493227923345563199/500000000000000000:ℚ) (9802188961633,9802476798826)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30303819798093,30460490853751), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30867956124048,31030205738358)⟩,⟨powerIntervalFromScaled (177119203393182583/200000000000000000:ℚ) (8369395643700,8371585496596), powerIntervalFromScaled (994378733505023361/1000000000000000000:ℚ) (9917749681996,9917870069460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706), powerIntervalFromScaled (649651937/411159552:ℚ) (26738759807497,26861357908649)⟩,⟨powerIntervalFromScaled (96662164667582583/200000000000000000:ℚ) (3446316309195,3451716315783), powerIntervalFromScaled (577493950534123361/1000000000000000000:ℚ) (4473415841603,4478707861852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30443200086571,30601244875007), powerIntervalFromScaled (927505853/548212736:ℚ) (30973494551895,31136793205404)⟩,⟨powerIntervalFromScaled (179906809162742583/200000000000000000:ℚ) (8563088745629,8565041263496), powerIntervalFromScaled (1005037480209623361/1000000000000000000:ℚ) (10073782328615,10073891328109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30867956124048,31030205738358), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31437661669537,31605594063934)⟩,⟨powerIntervalFromScaled (905822993424457883/1000000000000000000:ℚ) (8650943966905,8652786705483), powerIntervalFromScaled (1016261626184726617/1000000000000000000:ℚ) (10238794502135,10239150150375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26738759807497,26861357908649), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881)⟩,⟨powerIntervalFromScaled (492903361769357883/1000000000000000000:ℚ) (3546992601677,3552400018316), powerIntervalFromScaled (588469901079426617/1000000000000000000:ℚ) (4598532462706,4603785843515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (30973494551895,31136793205404), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31508690259665,31677334578563)⟩,⟨powerIntervalFromScaled (916376836209157883/1000000000000000000:ℚ) (8799016873486,8800671630867), powerIntervalFromScaled (1023435677647626617/1000000000000000000:ℚ) (10344707514818,10345223544126)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31437661669537,31605594063934), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32012943544959,32186663557167)⟩,⟨powerIntervalFromScaled (231482352896864691/250000000000000000:ℚ) (8933727617948,8935208178494), powerIntervalFromScaled (519014043589522269/500000000000000000:ℚ) (10561201291143,10562050106609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27667042174523,27798308653539)⟩,⟨powerIntervalFromScaled (125560383449839691/250000000000000000:ℚ) (3645878717845,3651289322871), powerIntervalFromScaled (299596298408122269/500000000000000000:ℚ) (4721815012376,4727025426810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31508690259665,31677334578563), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32048793071524,32222875364263)⟩,⟨powerIntervalFromScaled (233258067650064691/250000000000000000:ℚ) (9034312598892,9035661144433), powerIntervalFromScaled (520824633944322269/500000000000000000:ℚ) (10615144663001,10616077421624)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32012943544959,32186663557167), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (472957177247837231/500000000000000000:ℚ) (9217647642347,9218751350006), powerIntervalFromScaled (1059677100315216579/1000000000000000000:ℚ) (10884988393183,10886347091399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27667042174523,27798308653539), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (255662108726037231/500000000000000000:ℚ) (3742883403134,3748293304614), powerIntervalFromScaled (609660800243916579/1000000000000000000:ℚ) (4843165706379,4848329208145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32048793071524,32222875364263), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (474749653576087231/500000000000000000:ℚ) (9268875495612,9269909828866), powerIntervalFromScaled (1059677100315216579/1000000000000000000:ℚ) (10884988393183,10886347091399)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T7Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T7Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (1017471559/3212184000:ℚ) (834755378429,844407354696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (316738968457,321841982503)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (367153283706,372813509804)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (834755378429,844407354696), powerIntervalFromScaled (536919011/1284873600:ℚ) (1518673768114,1531983217502)⟩,⟨powerIntervalFromScaled (366956478311594543/1000000000000000000:ℚ) (2302023236336,2306998039808), powerIntervalFromScaled (635621796445880397/1000000000000000000:ℚ) (5148293893542,5153319939980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (316738968457,321841982503), powerIntervalFromScaled (649651937/2141456000:ℚ) (760428906556,769553648853)⟩,⟨powerIntervalFromScaled (443199435176494543/1000000000000000000:ℚ) (3035475502643,3040799015263), powerIntervalFromScaled (687423437443080397/1000000000000000000:ℚ) (5774504493139,5779166822443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (367153283706,372813509804), powerIntervalFromScaled (2782517559/8565824000:ℚ) (881463911519,891431237714)⟩,⟨powerIntervalFromScaled (431011676290394543/1000000000000000000:ℚ) (2913962347647,2919248034289), powerIntervalFromScaled (682382005918180397/1000000000000000000:ℚ) (5712564087580,5717267025366)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1518673768114,1531983217502), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (47304878371141787/100000000000000000:ℚ) (3339637938875,3345025373008), powerIntervalFromScaled (361747458815063229/500000000000000000:ℚ) (6223814503260,6228153678268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (760428906556,769553648853), powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457)⟩,⟨powerIntervalFromScaled (57432999843071787/100000000000000000:ℚ) (4437553422356,4442855576028), powerIntervalFromScaled (399659701892963229/500000000000000000:ℚ) (7202346474398,7205821229509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (881463911519,891431237714), powerIntervalFromScaled (927505853/2141456000:ℚ) (1640862566348,1654649957005)⟩,⟨powerIntervalFromScaled (55170741817591787/100000000000000000:ℚ) (4183823861582,4189185339997), powerIntervalFromScaled (393607951644813229/500000000000000000:ℚ) (7043125409382,7046754869185)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2964611736080,2981346246796)⟩,⟨powerIntervalFromScaled (575472591774781199/1000000000000000000:ℚ) (4450493792235,4455792338354), powerIntervalFromScaled (174014378672811877/250000000000000000:ℚ) (5881076291354,5885666473482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1825642499063,1840073236740)⟩,⟨powerIntervalFromScaled (689599892780381199/1000000000000000000:ℚ) (5801310474829,5805954926820), powerIntervalFromScaled (199257486326586877/250000000000000000:ℚ) (7172142159559,7175646662962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1640862566348,1654649957005), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2116224099825,2131493711136)⟩,⟨powerIntervalFromScaled (660457845340781199/1000000000000000000:ℚ) (5445680132073,5450546620070), powerIntervalFromScaled (193624759726386877/250000000000000000:ℚ) (6877058034314,6880843217687)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2964611736080,2981346246796), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3256177041356,3273135551644)⟩,⟨powerIntervalFromScaled (152425493194124551/250000000000000000:ℚ) (4843644918234,4848808225812), powerIntervalFromScaled (134019245111907413/200000000000000000:ℚ) (5562509169887,5567306373613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1825642499063,1840073236740), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2051799426791,2066899997727)⟩,⟨powerIntervalFromScaled (182581382042049551/250000000000000000:ℚ) (6310093219477,6314364778558), powerIntervalFromScaled (156798629852247413/200000000000000000:ℚ) (7000921095747,7004590681449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2116224099825,2131493711136), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2378377692901,2394244021780)⟩,⟨powerIntervalFromScaled (174397781440724551/250000000000000000:ℚ) (5900070508568,5904647532649), powerIntervalFromScaled (150986997837007413/200000000000000000:ℚ) (6624045399806,6628056466784)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3256177041356,3273135551644), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3562478628540,3579542215503)⟩,⟨powerIntervalFromScaled (303572579936737971/500000000000000000:ℚ) (4813914455132,4819089677969), powerIntervalFromScaled (33326149974176061/50000000000000000:ℚ) (5519105470940,5523928839650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2051799426791,2066899997727), powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927)⟩,⟨powerIntervalFromScaled (367155560565537971/500000000000000000:ℚ) (6360609879115,6364841043021), powerIntervalFromScaled (39348038047001061/50000000000000000:ℚ) (7039781199935,7043413852833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2378377692901,2394244021780), powerIntervalFromScaled (927505853/1713164800:ℚ) (2657038427729,2673392099813)⟩,⟨powerIntervalFromScaled (348880085721237971/500000000000000000:ℚ) (5902165377698,5906740945076), powerIntervalFromScaled (37715146716451061/50000000000000000:ℚ) (6615921659490,6619939746855)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3562478628540,3579542215503), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3883614984809,3900657806156)⟩,⟨powerIntervalFromScaled (600738874385106601/1000000000000000000:ℚ) (4739678346395,4744882139891), powerIntervalFromScaled (659117771125419341/1000000000000000000:ℚ) (5429499222910,5434375018340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369)⟩,⟨powerIntervalFromScaled (734491612163806601/1000000000000000000:ℚ) (6362900594860,6367129913017), powerIntervalFromScaled (786145946154019341/1000000000000000000:ℚ) (7029104612213,7032747443638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2657038427729,2673392099813), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2952342385042,2969064643627)⟩,⟨powerIntervalFromScaled (693898190638006601/1000000000000000000:ℚ) (5854365423664,5858973956962), powerIntervalFromScaled (749661791206519341/1000000000000000000:ℚ) (6556366547091,6560435652403)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3883614984809,3900657806156), powerIntervalFromScaled (574496653/856582400:ℚ) (4219681278829,4236570769921)⟩,⟨powerIntervalFromScaled (590502684831431053/1000000000000000000:ℚ) (4621824464112,4627070095355), powerIntervalFromScaled (25916133264683221/40000000000000000:ℚ) (5294690088738,5299640654123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900)⟩,⟨powerIntervalFromScaled (730884932533531053/1000000000000000000:ℚ) (6317175849936,6321441781146), powerIntervalFromScaled (31262784208907221/40000000000000000:ℚ) (6969236116674,6972935581588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2952342385042,2969064643627), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3264420041074,3281383072689)⟩,⟨powerIntervalFromScaled (686021454554631053/1000000000000000000:ℚ) (5757258068021,5761931802659), powerIntervalFromScaled (29641223663751221/40000000000000000:ℚ) (6446066856108,6450228346169)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4219681278829,4236570769921), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4570769596341,4587366654396)⟩,⟨powerIntervalFromScaled (72057317932420243/125000000000000000:ℚ) (4461669736713,4466965122673), powerIntervalFromScaled (316452703144387381/500000000000000000:ℚ) (5116090872226,5121132707798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356)⟩,⟨powerIntervalFromScaled (90438940457920243/125000000000000000:ℚ) (6224023799522,6228362812621), powerIntervalFromScaled (386627862153037381/500000000000000000:ℚ) (6860889422964,6864689455554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3264420041074,3281383072689), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3593396749819,3610463984142)⟩,⟨powerIntervalFromScaled (84268601310595243/125000000000000000:ℚ) (5611866029334,5616632875071), powerIntervalFromScaled (364215765032137381/500000000000000000:ℚ) (6286132006411,6290422518478)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4570769596341,4587366654396), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627)⟩,⟨powerIntervalFromScaled (4469049079335087/8000000000000000:ℚ) (4260974369540,4266320140509), powerIntervalFromScaled (153538283681220163/250000000000000000:ℚ) (4895541165382,4900683032730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356), powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537)⟩,⟨powerIntervalFromScaled (5699157370607087/8000000000000000:ℚ) (6084412428260,6088857128989), powerIntervalFromScaled (190307959354020163/250000000000000000:ℚ) (6705150735319,6709090913336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3593396749819,3610463984142), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3939393164063,3956419551255)⟩,⟨powerIntervalFromScaled (5266416084432687/8000000000000000:ℚ) (5419656698258,5424538120580), powerIntervalFromScaled (177972604844270163/250000000000000000:ℚ) (6078103637013,6082553003279)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5715045581075,5729867870137)⟩,⟨powerIntervalFromScaled (124363789108303061/250000000000000000:ℚ) (3595085773489,3600495240029), powerIntervalFromScaled (75457885032658599/125000000000000000:ℚ) (4773518638160,4778709618082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4039890163819,4056877750028)⟩,⟨powerIntervalFromScaled (166188542111028061/250000000000000000:ℚ) (5497659596648,5502495708718), powerIntervalFromScaled (94689127582796099/125000000000000000:ℚ) (6657213348300,6661195600536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3939393164063,3956419551255), powerIntervalFromScaled (12057576089/17131648000:ℚ) (4682906390331,4699383284522)⟩,⟨powerIntervalFromScaled (150125903748678061/250000000000000000:ℚ) (4736959137094,4742163944840), powerIntervalFromScaled (87927584867746099/125000000000000000:ℚ) (5972448339154,5976974403586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5715045581075,5729867870137), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6554573579744,6567404623523)⟩,⟨powerIntervalFromScaled (220053771260629441/500000000000000000:ℚ) (3004500026869,3009814587853), powerIntervalFromScaled (434841747303893/800000000000000:ℚ) (4093526802549,4098904006783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4039890163819,4056877750028), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767)⟩,⟨powerIntervalFromScaled (310543419298429441/500000000000000000:ℚ) (4976730298678,4981837005765), powerIntervalFromScaled (568854180684373/800000000000000:ℚ) (6067815224583,6072272178799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/17131648000:ℚ) (4682906390331,4699383284522), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5495843947040,5511095502471)⟩,⟨powerIntervalFromScaled (272869227313229441/500000000000000000:ℚ) (4117672410050,4123045693217), powerIntervalFromScaled (517412882563413/800000000000000:ℚ) (5281079630160,5286037466288)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6554573579744,6567404623523), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (236116321012912769/500000000000000000:ℚ) (3331199603721,3336585831652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (326784891886762769/500000000000000000:ℚ) (5362672208505,5367585690843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5495843947040,5511095502471), powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001)⟩,⟨powerIntervalFromScaled (380411658936783307/1000000000000000000:ℚ) (2426738816477,2431794562744), powerIntervalFromScaled (289052802648112769/500000000000000000:ℚ) (4480359322215,4485649331570)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016)⟩,⟨powerIntervalFromScaled (64545727499/625000000000:ℚ) (359233648913,360994185063), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001), powerIntervalFromScaled (927505853/856582400:ℚ) (11865257043272,11874699442669)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (112903050065721939/250000000000000000:ℚ) (3120265555240,3125611208284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (165319456754895163/250000000000000000:ℚ) (5455588648077,5460449401712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (357470351016718801/1000000000000000000:ℚ) (2215361940708,2220274677775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11865257043272,11874699442669), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17559689411049,17605733256078)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (144105854991695163/250000000000000000:ℚ) (4461271452609,4466566951897)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (1041916289/755808000:ℚ) (19941411155324,20005531837247)⟩,⟨powerIntervalFromScaled (192602484789229061/500000000000000000:ℚ) (2471669684211,2476752255712), powerIntervalFromScaled (310267739083113229/500000000000000000:ℚ) (4970258726713,4975368308209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (649651937/513949440:ℚ) (16549494467694,16588317358757)⟩,⟨powerIntervalFromScaled (30447643706229061/500000000000000000:ℚ) (165681405635,166682860904), powerIntervalFromScaled (139407015158613229/500000000000000000:ℚ) (1539293467421,1543532716782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17559689411049,17605733256078), powerIntervalFromScaled (927505853/685265920:ℚ) (19170510540584,19228626079955)⟩,⟨powerIntervalFromScaled (150486773816679061/500000000000000000:ℚ) (1721802616396,1726260196236), powerIntervalFromScaled (271422451218513229/500000000000000000:ℚ) (4085725099215,4091103525709)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19941411155324,20005531837247), powerIntervalFromScaled (122414859/85658240:ℚ) (21547144703038,21624216365636)⟩,⟨powerIntervalFromScaled (45593352940881787/100000000000000000:ℚ) (3164106412995,3169462179398), powerIntervalFromScaled (709304033723495433/1000000000000000000:ℚ) (6045777560610,6050250681862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16549494467694,16588317358757), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045)⟩,⟨powerIntervalFromScaled (11674186064581787/100000000000000000:ℚ) (429910965827,431903853468), powerIntervalFromScaled (352369324864395433/1000000000000000000:ℚ) (2169199689367,2174077341905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19170510540584,19228626079955), powerIntervalFromScaled (12057576089/8565824000:ℚ) (20857168920198,20928604314861)⟩,⟨powerIntervalFromScaled (37884346793481787/100000000000000000:ℚ) (2412096040747,2417142781559), powerIntervalFromScaled (639742828645995433/1000000000000000000:ℚ) (5197271349858,5202272816018)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21547144703038,21624216365636), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22374996473505,22458967158403)⟩,⟨powerIntervalFromScaled (571104348959816649/1000000000000000000:ℚ) (4401086159151,4406398180451), powerIntervalFromScaled (709614050129080397/1000000000000000000:ℚ) (6049649429504,6054119718848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18758250983301,18813214381895)⟩,⟨powerIntervalFromScaled (216944959992316649/1000000000000000000:ℚ) (1065798106449,1069310899185), powerIntervalFromScaled (345038772478280397/1000000000000000000:ℚ) (2103404202706,2108229343657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (20857168920198,20928604314861), powerIntervalFromScaled (49157810209/34263296000:ℚ) (21729077519573,21807652752708)⟩,⟨powerIntervalFromScaled (502106770675816649/1000000000000000000:ℚ) (3644445521629,3649856108859), powerIntervalFromScaled (644482609559580397/1000000000000000000:ℚ) (5253784170916,5258756432928)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22374996473505,22458967158403), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23219563677557,23310720726472)⟩,⟨powerIntervalFromScaled (151482725400555457/250000000000000000:ℚ) (4799815501431,4804996280598), powerIntervalFromScaled (749378309432107861/1000000000000000000:ℚ) (6552734454684,6556806645803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18758250983301,18813214381895), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531)⟩,⟨powerIntervalFromScaled (61064088145455457/250000000000000000:ℚ) (1268010983227,1271865469703), powerIntervalFromScaled (377140298738007861/1000000000000000000:ℚ) (2396224831516,2401261663713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (21729077519573,21807652752708), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22620112121419,22706153321868)⟩,⟨powerIntervalFromScaled (135334751552255457/250000000000000000:ℚ) (4069129990188,4074510943710), powerIntervalFromScaled (688921568971707861/1000000000000000000:ℚ) (5792951775529,5797601821621)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23219563677557,23310720726472), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24080889581623,24179524018068)⟩,⟨powerIntervalFromScaled (319927502066402347/500000000000000000:ℚ) (5198606584929,5203607371454), powerIntervalFromScaled (39413406200931021/50000000000000000:ℚ) (7056922434496,7060538696082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20313230899297,20380298255566)⟩,⟨powerIntervalFromScaled (135322429430302347/500000000000000000:ℚ) (1473668091737,1477821235518), powerIntervalFromScaled (20417277388421021/50000000000000000:ℚ) (2692219924250,2697417147884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22620112121419,22706153321868), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23530326429514,23624164288570)⟩,⟨powerIntervalFromScaled (289954924259502347/500000000000000000:ℚ) (4500860922651,4506144902390), powerIntervalFromScaled (36636607553441021/50000000000000000:ℚ) (6340581429566,6344828679789)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24080889581623,24179524018068), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24959016828229,25065423312329)⟩,⟨powerIntervalFromScaled (672863758224094543/1000000000000000000:ℚ) (5596200258271,5600976808914), powerIntervalFromScaled (826268845181763229/1000000000000000000:ℚ) (7560894555842,7564002179486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20313230899297,20380298255566), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611)⟩,⟨powerIntervalFromScaled (296097889991494543/1000000000000000000:ℚ) (1681091189088,1685502646621), powerIntervalFromScaled (438640191909963229/1000000000000000000:ℚ) (2989835018214,2995145177682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23530326429514,23624164288570), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24459773308762,24561743019527)⟩,⟨powerIntervalFromScaled (617807443013194543/1000000000000000000:ℚ) (4938277888431,4943401492464), powerIntervalFromScaled (775900815901563229/1000000000000000000:ℚ) (6895301843881,6899070205162)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24959016828229,25065423312329), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25404394114935,25514798244813)⟩,⟨powerIntervalFromScaled (146627529480826679/200000000000000000:ℚ) (6345723035022,6349966164496), powerIntervalFromScaled (204499970699074853/250000000000000000:ℚ) (7450293017608,7453516609619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21523028736948,21599901634321)⟩,⟨powerIntervalFromScaled (69759245792946679/200000000000000000:ℚ) (2137048948458,2141901313748), powerIntervalFromScaled (106627555436774853/250000000000000000:ℚ) (2869482654776,2874752648704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24459773308762,24561743019527), powerIntervalFromScaled (104808161389/68526592000:ℚ) (24931725260392,25037887985119)⟩,⟨powerIntervalFromScaled (136642659091486679/200000000000000000:ℚ) (5722762930966,5727459249887), powerIntervalFromScaled (192577214206724853/250000000000000000:ℚ) (6822615353702,6826450313889)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25404394114935,25514798244813), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25853987455261,25968464239853)⟩,⟨powerIntervalFromScaled (46842659838695039/62500000000000000:ℚ) (6554070051182,6558141107928), powerIntervalFromScaled (208944043058658821/250000000000000000:ℚ) (7688697405406,7691668068621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21523028736948,21599901634321), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21934622395592,22014904931045)⟩,⟨powerIntervalFromScaled (22584126226276289/62500000000000000:ℚ) (2250640832354,2255579426920), powerIntervalFromScaled (110105060338458821/250000000000000000:ℚ) (3007628147550,3012943633766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (24931725260392,25037887985119), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25408504813199,25518946011805)⟩,⟨powerIntervalFromScaled (43888479497801289/62500000000000000:ℚ) (5957464406208,5962001126759), powerIntervalFromScaled (197706087357458821/250000000000000000:ℚ) (7090476089182,7094060088249)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25853987455261,25968464239853), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26307802012478,26426426903153)⟩,⟨powerIntervalFromScaled (191398276166350863/250000000000000000:ℚ) (6761508539771,6765398609683), powerIntervalFromScaled (170664231601068707/200000000000000000:ℚ) (7926324038927,7929031796673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21934622395592,22014904931045), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22350389131302,22434152648995)⟩,⟨powerIntervalFromScaled (93414149674625863/250000000000000000:ℚ) (2363865318125,2368881467784), powerIntervalFromScaled (90818746517908707/200000000000000000:ℚ) (3145417524680,3150769089787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25408504813199,25518946011805), powerIntervalFromScaled (21332634619/13705318400:ℚ) (25890118351600,26004924030490)⟩,⟨powerIntervalFromScaled (180261210114800863/250000000000000000:ℚ) (6192959141349,6197322072301), powerIntervalFromScaled (162234174147808707/200000000000000000:ℚ) (7359342573473,7362659724511)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26307802012478,26426426903153), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26765842914314,26888691802279)⟩,⟨powerIntervalFromScaled (390733926990499/500000000000000:ℚ) (6967906837566,6971607551385), powerIntervalFromScaled (870633256742610457/1000000000000000000:ℚ) (8163034818939,8165470284564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22350389131302,22434152648995), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487)⟩,⟨powerIntervalFromScaled (192863282931699/500000000000000:ℚ) (2476574716133,2481660142986), powerIntervalFromScaled (467529148863410457/1000000000000000000:ℚ) (3282701099977,3288079783676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (25890118351600,26004924030490), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26376572212587,26495828921196)⟩,⟨powerIntervalFromScaled (369849743946599/500000000000000:ℚ) (6429109383104,6433284831765), powerIntervalFromScaled (831346968634310457/1000000000000000000:ℚ) (7629072947864,7632107899162)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26765842914314,26888691802279), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27228115253484,27355264467226)⟩,⟨powerIntervalFromScaled (797105398911478061/1000000000000000000:ℚ) (7173136959842,7176640486435), powerIntervalFromScaled (443855458492569913/500000000000000000:ℚ) (8398695224414,8400849594793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23194463675986,23285405046640)⟩,⟨powerIntervalFromScaled (397554548946578061/1000000000000000000:ℚ) (2588627875334,2593774695319), powerIntervalFromScaled (240362487463269913/500000000000000000:ℚ) (3419335029432,3424732320769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26376572212587,26495828921196), powerIntervalFromScaled (108518184801/68526592000:ℚ) (26867872686483,26991667513870)⟩,⟨powerIntervalFromScaled (758178328738778061/1000000000000000000:ℚ) (6665781476277,6669756245441), powerIntervalFromScaled (425675610824769913/500000000000000000:ℚ) (7899529253810,7902267185853)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27228115253484,27355264467226), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27694624088204,27826150390968)⟩,⟨powerIntervalFromScaled (812504360624346507/1000000000000000000:ℚ) (7377074439643,7380373479114), powerIntervalFromScaled (226138154488595571/250000000000000000:ℚ) (8633174162522,8635039211410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23194463675986,23285405046640), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059)⟩,⟨powerIntervalFromScaled (409139202874546507/1000000000000000000:ℚ) (2699889702456,2705090422029), powerIntervalFromScaled (123419931415870571/250000000000000000:ℚ) (3555180924073,3560588757071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (26867872686483,26991667513870), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27364026017684,27492446589179)⟩,⟨powerIntervalFromScaled (776480103924246507/1000000000000000000:ℚ) (6902845625468,6906607010120), powerIntervalFromScaled (217795559443870571/250000000000000000:ℚ) (8170577217945,8173003840204)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27694624088204,27826150390968), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28165374442698,28301355029998)⟩,⟨powerIntervalFromScaled (827663386882363649/1000000000000000000:ℚ) (7579598180545,7582685957221), powerIntervalFromScaled (36846274736049217/40000000000000000:ℚ) (8866343830797,8867911902036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24055295656094,24153705795497)⟩,⟨powerIntervalFromScaled (420479208653763649/1000000000000000000:ℚ) (2810230741277,2815478253350), powerIntervalFromScaled (20255677798045217/40000000000000000:ℚ) (3690105507340,3695516256095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27364026017684,27492446589179), powerIntervalFromScaled (6492540971/4030976000:ℚ) (27865038405385,27998172879280)⟩,⟨powerIntervalFromScaled (794603579830363649/1000000000000000000:ℚ) (7140175679297,7143711463106), powerIntervalFromScaled (35633546133177217/40000000000000000:ℚ) (8442086056522,8444187604047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28165374442698,28301355029998), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28640371307689,28780883804851)⟩,⟨powerIntervalFromScaled (168516230214557127/200000000000000000:ℚ) (7780590321544,7783460576814), powerIntervalFromScaled (937522205515743287/1000000000000000000:ℚ) (9098079590223,9099343590831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24055295656094,24153705795497), powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514)⟩,⟨powerIntervalFromScaled (86314654482477127/200000000000000000:ℚ) (2919526802746,2924814381997), powerIntervalFromScaled (518860204582043287/1000000000000000000:ℚ) (3823980310663,3829386783975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (27865038405385,27998172879280), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28370916004283,28508853068575)⟩,⟨powerIntervalFromScaled (162509509468297127/200000000000000000:ℚ) (7377648934466,7380947386094), powerIntervalFromScaled (910319131888143287/1000000000000000000:ℚ) (8713928297062,8715691526915)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28640371307689,28780883804851), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29119619640881,29264742100623)⟩,⟨powerIntervalFromScaled (171451270257442979/200000000000000000:ℚ) (7979936112776,7982583097825), powerIntervalFromScaled (953647193894772417/1000000000000000000:ℚ) (9328259848163,9329213241297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24932927732241,25039101194102)⟩,⟨powerIntervalFromScaled (88484024898362979/200000000000000000:ℚ) (3027658638339,3032979935981), powerIntervalFromScaled (531083103242672417/1000000000000000000:ℚ) (3956681401909,3962076837512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28370916004283,28508853068575), powerIntervalFromScaled (112228208213/68526592000:ℚ) (28881664925269,29024493794445)⟩,⟨powerIntervalFromScaled (166062164189322979/200000000000000000:ℚ) (7615145957335,7618195826579), powerIntervalFromScaled (929622363276972417/1000000000000000000:ℚ) (8985979615272,8987391802808)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29119619640881,29264742100623), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29603124367435,29752935267473)⟩,⟨powerIntervalFromScaled (435843854725084473/500000000000000000:ℚ) (8177523801041,8179942269478), powerIntervalFromScaled (969530424565061819/1000000000000000000:ℚ) (9556765950200,9557402748016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24932927732241,25039101194102), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313)⟩,⟨powerIntervalFromScaled (226509259293084473/500000000000000000:ℚ) (3134511650425,3139860688512), powerIntervalFromScaled (543059265549061819/1000000000000000000:ℚ) (4088089142392,4093467200832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (28881664925269,29024493794445), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29397291236098,29545101647972)⟩,⟨powerIntervalFromScaled (423946118944484473/500000000000000000:ℚ) (7852550421055,7855340934849), powerIntervalFromScaled (948747062614961819/1000000000000000000:ℚ) (9258118685616,9259167620633)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29603124367435,29752935267473), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30090890380425,30245468621114)⟩,⟨powerIntervalFromScaled (88587397049181849/100000000000000000:ℚ) (8373244524153,8375429724538), powerIntervalFromScaled (30786578564249811/31250000000000000:ℚ) (9783482080023,9783796836436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25827401959842,25941636891859)⟩,⟨powerIntervalFromScaled (46336723092611849/100000000000000000:ℚ) (3239975634507,3245346799833), powerIntervalFromScaled (135446128205687/244140625000000:ℚ) (4218087968683,4223442726885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29397291236098,29545101647972), powerIntervalFromScaled (114083219919/68526592000:ℚ) (29917800962051,30070683174637)⟩,⟨powerIntervalFromScaled (86529065735811849/100000000000000000:ℚ) (8089748956506,8092269814796), powerIntervalFromScaled (15120187022004593/15625000000000000:ℚ) (9530227044039,9530901026809)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30090890380425,30245468621114), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30582922541293,30742347443299)⟩,⟨powerIntervalFromScaled (899813901562592653/1000000000000000000:ℚ) (8566992213286,8568939881572), powerIntervalFromScaled (500283051760163199/500000000000000000:ℚ) (10008282970002,10008295166655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25827401959842,25941636891859), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706)⟩,⟨powerIntervalFromScaled (473465059504292653/1000000000000000000:ℚ) (3343944549036,3349332586685), powerIntervalFromScaled (283133001880513199/500000000000000000:ℚ) (4346566196155,4351892140719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (29917800962051,30070683174637), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30443200086571,30601244875007)⟩,⟨powerIntervalFromScaled (882504959725192653/1000000000000000000:ℚ) (8326631015605,8328872387109), powerIntervalFromScaled (493227923345563199/500000000000000000:ℚ) (9802188961633,9802476798826)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30582922541293,30742347443299), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31079225680290,31243576982288)⟩,⟨powerIntervalFromScaled (182701258257182583/200000000000000000:ℚ) (8758663502573,8760369854461), powerIntervalFromScaled (1015715857898023361/1000000000000000000:ℚ) (10230751263945,10231094798310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706), powerIntervalFromScaled (649651937/411159552:ℚ) (26738759807497,26861357908649)⟩,⟨powerIntervalFromScaled (96662164667582583/200000000000000000:ℚ) (3446316309195,3451716315783), powerIntervalFromScaled (577493950534123361/1000000000000000000:ℚ) (4473415841603,4478707861852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30443200086571,30601244875007), powerIntervalFromScaled (927505853/548212736:ℚ) (30973494551895,31136793205404)⟩,⟨powerIntervalFromScaled (179906809162742583/200000000000000000:ℚ) (8563088745629,8565041263496), powerIntervalFromScaled (1005037480209623361/1000000000000000000:ℚ) (10073782328615,10073891328109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31079225680290,31243576982288), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31579804596907,31749162453314)⟩,⟨powerIntervalFromScaled (926949949048657883/1000000000000000000:ℚ) (8948157645321,8949619368548), powerIntervalFromScaled (1030618465122726617/1000000000000000000:ℚ) (10451094405167,10451773142380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26738759807497,26861357908649), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881)⟩,⟨powerIntervalFromScaled (492903361769357883/1000000000000000000:ℚ) (3546992601677,3552400018316), powerIntervalFromScaled (588469901079426617/1000000000000000000:ℚ) (4598532462706,4603785843515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (30973494551895,31136793205404), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31508690259665,31677334578563)⟩,⟨powerIntervalFromScaled (916376836209157883/1000000000000000000:ℚ) (8799016873486,8800671630867), powerIntervalFromScaled (1023435677647626617/1000000000000000000:ℚ) (10344707514818,10345223544126)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31579804596907,31749162453314), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32084664060301,32259109039032)⟩,⟨powerIntervalFromScaled (235035926081114691/250000000000000000:ℚ) (9135376436242,9136590682791), powerIntervalFromScaled (522636317682772269/500000000000000000:ℚ) (10669207577686,10670224870948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27667042174523,27798308653539)⟩,⟨powerIntervalFromScaled (125560383449839691/250000000000000000:ℚ) (3645878717845,3651289322871), powerIntervalFromScaled (299596298408122269/500000000000000000:ℚ) (4721815012376,4727025426810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31508690259665,31677334578563), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32048793071524,32222875364263)⟩,⟨powerIntervalFromScaled (233258067650064691/250000000000000000:ℚ) (9034312598892,9035661144433), powerIntervalFromScaled (520824633944322269/500000000000000000:ℚ) (10615144663001,10616077421624)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32084664060301,32259109039032), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (476543203014937231/500000000000000000:ℚ) (9320224139201,9321188517444), powerIntervalFromScaled (1059677100315216579/1000000000000000000:ℚ) (10884988393183,10886347091399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27667042174523,27798308653539), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (255662108726037231/500000000000000000:ℚ) (3742883403134,3748293304614), powerIntervalFromScaled (609660800243916579/1000000000000000000:ℚ) (4843165706379,4848329208145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32048793071524,32222875364263), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (474749653576087231/500000000000000000:ℚ) (9268875495612,9269909828866), powerIntervalFromScaled (1059677100315216579/1000000000000000000:ℚ) (10884988393183,10886347091399)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T7Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T7Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T7Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T7Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T7Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T7Pack4Fast.wy smallRowParametersB5T7Pack4Fast.wz smallRowParametersB5T7Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T8Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(6113037273129/8000000000000:ℚ),(4385853273129/8000000000000:ℚ),(3941/40000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (12240313/401523000:ℚ) (5316396053,5505243163)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (140986125754924853/250000000000000000:ℚ) (4320483518888,4325815769846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (747574441/6424368000:ℚ) (95979816361,98066725524)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132843300531299853/250000000000000000:ℚ) (3959848357021,3965243448410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5316396053,5505243163), powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442)⟩,⟨powerIntervalFromScaled (450314439917594543/1000000000000000000:ℚ) (3107137451286,3112479900287), powerIntervalFromScaled (437415327418113229/500000000000000000:ℚ) (8220758615149,8223126140593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (95979816361,98066725524), powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951)⟩,⟨powerIntervalFromScaled (417270284966694543/1000000000000000000:ℚ) (2778864937735,2784099807614), powerIntervalFromScaled (432882156402713229/500000000000000000:ℚ) (8096237734828,8098751071593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216), powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942)⟩,⟨powerIntervalFromScaled (330280093767594543/1000000000000000000:ℚ) (1972907714285,1977619652596), powerIntervalFromScaled (416601838623763229/500000000000000000:ℚ) (7654049398162,7657057502395)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442), powerIntervalFromScaled (2071358941/6424368000:ℚ) (867357021765,877230350802)⟩,⟨powerIntervalFromScaled (785884181374181199/1000000000000000000:ℚ) (7025675777893,7029321873149), powerIntervalFromScaled (839214760590341439/1000000000000000000:ℚ) (7735088016853,7738008191117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951), powerIntervalFromScaled (19329518693/51394944000:ℚ) (1209621197611,1221508187914)⟩,⟨powerIntervalFromScaled (751456397662981199/1000000000000000000:ℚ) (6579374648268,6583424137441), powerIntervalFromScaled (806393881142941439/1000000000000000000:ℚ) (7295932647562,7299314052033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942), powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805)⟩,⟨powerIntervalFromScaled (657298344073881199/1000000000000000000:ℚ) (5407554784457,5412443089353), powerIntervalFromScaled (719782754383241439/1000000000000000000:ℚ) (6177083907353,6181458972962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (2071358941/6424368000:ℚ) (867357021765,877230350802), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1066896923244,1078007781410)⟩,⟨powerIntervalFromScaled (798725707272739571/1000000000000000000:ℚ) (7194510099360,7197992590432), powerIntervalFromScaled (212962398340961877/250000000000000000:ℚ) (7906305310657,7909035624596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19329518693/51394944000:ℚ) (1209621197611,1221508187914), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1419066663407,1431952825502)⟩,⟨powerIntervalFromScaled (763331202863539571/1000000000000000000:ℚ) (6732260768821,6736176929588), powerIntervalFromScaled (204405793944811877/250000000000000000:ℚ) (7445266706134,7448495511357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805), powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814)⟩,⟨powerIntervalFromScaled (661932914032339571/1000000000000000000:ℚ) (5463508713401,5468364864439), powerIntervalFromScaled (180952830041061877/250000000000000000:ℚ) (6227802707275,6232138795294)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1066896923244,1078007781410), powerIntervalFromScaled (4767889193/12848736000:ℚ) (1175022047075,1186728460625)⟩,⟨powerIntervalFromScaled (204585670469599551/250000000000000000:ℚ) (7454867839354,7458086682104), powerIntervalFromScaled (423091039388273193/500000000000000000:ℚ) (7829356463608,7832172785590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1419066663407,1431952825502), powerIntervalFromScaled (43108678441/102789888000:ℚ) (1530547890643,1543905733429)⟩,⟨powerIntervalFromScaled (195656238649499551/250000000000000000:ℚ) (6983027956099,6986714441128), powerIntervalFromScaled (405482552380123193/500000000000000000:ℚ) (7356607640323,7359927579278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2578118759500,2594348821408)⟩,⟨powerIntervalFromScaled (169395161450024551/250000000000000000:ℚ) (5653770796487,5658511367104), powerIntervalFromScaled (354937473741723193/500000000000000000:ℚ) (6052908448569,6057376351425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (4767889193/12848736000:ℚ) (1175022047075,1186728460625), powerIntervalFromScaled (497627963/1284873600:ℚ) (1288771253940,1301054223557)⟩,⟨powerIntervalFromScaled (82125105720548957/100000000000000000:ℚ) (7493717377808,7496895723801), powerIntervalFromScaled (169811038892007413/200000000000000000:ℚ) (7868335404743,7871108296867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43108678441/102789888000:ℚ) (1530547890643,1543905733429), powerIntervalFromScaled (437175413/1007744000:ℚ) (1646568857388,1660377509259)⟩,⟨powerIntervalFromScaled (78531872863528957/100000000000000000:ℚ) (7018270774232,7021923909759), powerIntervalFromScaled (162700522020647413/200000000000000000:ℚ) (7390357363843,7393642794954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2578118759500,2594348821408), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580)⟩,⟨powerIntervalFromScaled (67661173460318957/100000000000000000:ℚ) (5641929785348,5646677826901), powerIntervalFromScaled (141749104643507413/200000000000000000:ℚ) (6038804175822,6043282388263)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1288771253940,1301054223557), powerIntervalFromScaled (5184670067/12848736000:ℚ) (1408183180519,1421021162108)⟩,⟨powerIntervalFromScaled (411498632606487971/500000000000000000:ℚ) (7517073678321,7520227535281), powerIntervalFromScaled (425384336161314879/500000000000000000:ℚ) (7891611023617,7894357847063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1646568857388,1660377509259), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1767154205262,1781391144453)⟩,⟨powerIntervalFromScaled (393480133489237971/500000000000000000:ℚ) (7039774725956,7043407385034), powerIntervalFromScaled (407494455988914879/500000000000000000:ℚ) (7410148468600,7413413558715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2888595605356,2905250380958)⟩,⟨powerIntervalFromScaled (337287171663987971/500000000000000000:ℚ) (5617056663741,5621820279717), powerIntervalFromScaled (353273507707964879/500000000000000000:ℚ) (6011379143932,6015877264228)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (5184670067/12848736000:ℚ) (1408183180519,1421021162108), powerIntervalFromScaled (674132563/1606092000:ℚ) (1533295126766,1546664104888)⟩,⟨powerIntervalFromScaled (205895299935955433/250000000000000000:ℚ) (7524889206127,7528034844714), powerIntervalFromScaled (42566119278361061/50000000000000000:ℚ) (7899137243601,7901875616108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1767154205262,1781391144453), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1892327896524,1906968989160)⟩,⟨powerIntervalFromScaled (196887677829155433/250000000000000000:ℚ) (7047514580046,7051139845475), powerIntervalFromScaled (40771264154646061/50000000000000000:ℚ) (7415962232195,7419221332255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2888595605356,2905250380958), powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541)⟩,⟨powerIntervalFromScaled (167867502994630433/250000000000000000:ℚ) (5579225148880,5584012142840), powerIntervalFromScaled (35164057154176061/50000000000000000:ℚ) (5970712637182,5975239938823)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1533295126766,1546664104888), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1664143153238,1678016709683)⟩,⟨powerIntervalFromScaled (823002984032406601/1000000000000000000:ℚ) (7517150207948,7520303984491), powerIntervalFromScaled (850716468874362821/1000000000000000000:ℚ) (7890901577741,7893649197256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1892327896524,1906968989160), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2022113253804,2037132789929)⟩,⟨powerIntervalFromScaled (787091376007806601/1000000000000000000:ℚ) (7041493138673,7045124157281), powerIntervalFromScaled (814813191898562821/1000000000000000000:ℚ) (7407807762343,7411075262251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3218105855212,3235042225213)⟩,⟨powerIntervalFromScaled (667300432479406601/1000000000000000000:ℚ) (5528539699227,5533357423225), powerIntervalFromScaled (698949797162462821/1000000000000000000:ℚ) (5916914281588,5921479562177)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1664143153238,1678016709683), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1800762167913,1815111545892)⟩,⟨powerIntervalFromScaled (821262970925266599/1000000000000000000:ℚ) (7493876650862,7497054830219), powerIntervalFromScaled (848951318655619341/1000000000000000000:ℚ) (7866925073658,7869699542108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2022113253804,2037132789929), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2156532996363,2171903724102)⟩,⟨powerIntervalFromScaled (785583753104266599/1000000000000000000:ℚ) (7021741148488,7025390986001), powerIntervalFromScaled (813154308599019341/1000000000000000000:ℚ) (7385721926826,7389012110929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3218105855212,3235042225213), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876)⟩,⟨powerIntervalFromScaled (662067455326866599/1000000000000000000:ℚ) (5465135782086,5469990985495), powerIntervalFromScaled (693555048458219341/1000000000000000000:ℚ) (5850124306023,5854735736651)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1800762167913,1815111545892), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1943186003948,1957980168349)⟩,⟨powerIntervalFromScaled (818361744988631053/1000000000000000000:ℚ) (7455122272068,7458340850563), powerIntervalFromScaled (211506898903878721/250000000000000000:ℚ) (7827262365402,7830081012551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2156532996363,2171903724102), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2295609273266,2311302431276)⟩,⟨powerIntervalFromScaled (783029518695931053/1000000000000000000:ℚ) (6988317299019,6991998795485), powerIntervalFromScaled (202612628192628721/250000000000000000:ℚ) (7349769367209,7353096270382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3566802472822,3583866644342)⟩,⟨powerIntervalFromScaled (655773097389331053/1000000000000000000:ℚ) (5389180262559,5394078941285), powerIntervalFromScaled (171774789241578721/250000000000000000:ℚ) (5770513916700,5775178891771)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1943186003948,1957980168349), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2091447489636,2106653183696)⟩,⟨powerIntervalFromScaled (407150063280755499/500000000000000000:ℚ) (7400974740447,7404249268842), powerIntervalFromScaled (33677849188127221/40000000000000000:ℚ) (7772001833339,7774881540720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2295609273266,2311302431276), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2439363693833,2455349042172)⟩,⟨powerIntervalFromScaled (389715270356955499/500000000000000000:ℚ) (6941308308803,6945033934532), powerIntervalFromScaled (32268156110855221/40000000000000000:ℚ) (7300042597240,7303419861537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3566802472822,3583866644342), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082)⟩,⟨powerIntervalFromScaled (324209775511455499/500000000000000000:ℚ) (5300871920824,5305819166879), powerIntervalFromScaled (27183383312631221/40000000000000000:ℚ) (5678285791528,5683010779033)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2091447489636,2106653183696), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2405610071844,2421530432517)⟩,⟨powerIntervalFromScaled (99130270705907743/125000000000000000:ℚ) (7119628603917,7123184382932), powerIntervalFromScaled (422864392604037381/500000000000000000:ℚ) (7823212342303,7826035484032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2439363693833,2455349042172), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2740990870336,2757464110799)⟩,⟨powerIntervalFromScaled (94931099727382743/125000000000000000:ℚ) (6682152847564,6686113273650), powerIntervalFromScaled (405468582394187381/500000000000000000:ℚ) (7356236301800,7359556619173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4126141443505,4143086491934)⟩,⟨powerIntervalFromScaled (77610819963195243/125000000000000000:ℚ) (4974379223694,4979486976464), powerIntervalFromScaled (340017178347687381/500000000000000000:ℚ) (5683792687660,5688514153264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2405610071844,2421530432517), powerIntervalFromScaled (882523/1606092:ℚ) (2743494701221,2759971322826)⟩,⟨powerIntervalFromScaled (6223574667175887/8000000000000000:ℚ) (6921957822620,6925701477806), powerIntervalFromScaled (207667271793645163/250000000000000000:ℚ) (7619960544712,7623005261019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2740990870336,2757464110799), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3061577616856,3078400756611)⟩,⟨powerIntervalFromScaled (5968831120147887/8000000000000000:ℚ) (6510827513134,6514935093917), powerIntervalFromScaled (199282751831345163/250000000000000000:ℚ) (7173474597899,7176977792913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4126141443505,4143086491934), powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716)⟩,⟨powerIntervalFromScaled (4799489260063887/8000000000000000:ℚ) (4730402306411,4735609550385), powerIntervalFromScaled (164653987502120163/250000000000000000:ℚ) (5423443850360,5428323110703)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2743494701221,2759971322826), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4336735389061,4353541866291)⟩,⟨powerIntervalFromScaled (158771939204453061/250000000000000000:ℚ) (5141957746467,5146986922958), powerIntervalFromScaled (672565817692213/800000000000000:ℚ) (7755251309877,7758149412043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3061577616856,3078400756611), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4536548075956,4553179285496)⟩,⟨powerIntervalFromScaled (153781003724328061/250000000000000000:ℚ) (4906883993434,4912021066718), powerIntervalFromScaled (647119184441413/800000000000000:ℚ) (7329163701945,7332511533773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6310638945743,6324102783559)⟩,⟨powerIntervalFromScaled (109507916272753061/250000000000000000:ℚ) (2983759959980,2989068265148), powerIntervalFromScaled (530170665711093/800000000000000:ℚ) (5472948803304,5477799446385)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4336735389061,4353541866291), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (347008230547062769/500000000000000000:ℚ) (5855827431336,5860434964813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4536548075956,4553179285496), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (337017596202312769/500000000000000000:ℚ) (5610480377759,5615248084496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6310638945743,6324102783559), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (248313052712962769/500000000000000000:ℚ) (3586310912217,3591720075642)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (429021187/401523000:ℚ) (11530599083563,11538239654277)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141)⟩,⟨powerIntervalFromScaled (396027004859/10000000000000:ℚ) (88207147649,88822567013), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11530599083563,11538239654277), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (165319456754895163/250000000000000000:ℚ) (5455588648077,5460449401712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (123427550420095163/250000000000000000:ℚ) (3555502477357,3560910326139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694), powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (209359997684720163/250000000000000000:ℚ) (7711133216405,7714079512894)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22485821832821,22570727118522)⟩,⟨powerIntervalFromScaled (30199277692641787/100000000000000000:ℚ) (1730352116312,1734819200865), powerIntervalFromScaled (438527503146863229/500000000000000000:ℚ) (8251400820187,8253732038115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20179190350068,20245191725271)⟩,⟨powerIntervalFromScaled (13563731058921787/100000000000000000:ℚ) (535592636960,537901629406), powerIntervalFromScaled (322250733484313229/500000000000000000:ℚ) (5254009396693,5258981540523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945)⟩,⟨powerIntervalFromScaled (47680522998631787/100000000000000000:ℚ) (3378564217379,3383956811229), powerIntervalFromScaled (511561522418013229/500000000000000000:ℚ) (10340084824090,10340593819908)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22485821832821,22570727118522), powerIntervalFromScaled (978180511/642436800:ℚ) (24692523773120,24796556044410)⟩,⟨powerIntervalFromScaled (154253359383455457/250000000000000000:ℚ) (4928982059356,4934109682315), powerIntervalFromScaled (943372938729780397/1000000000000000000:ℚ) (9181386245569,9182538807134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20179190350068,20245191725271), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22029039268575,22110109084834)⟩,⟨powerIntervalFromScaled (96587572314630457/250000000000000000:ℚ) (2482444191040,2487533015899), powerIntervalFromScaled (674728242772180397/1000000000000000000:ℚ) (5618934298739,5623696744661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102)⟩,⟨powerIntervalFromScaled (190459266401330457/250000000000000000:ℚ) (6712962751333,6716896025029), powerIntervalFromScaled (1070966318098980397/1000000000000000000:ℚ) (11055055083324,11056687308486)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24692523773120,24796556044410), powerIntervalFromScaled (79676453/50190375:ℚ) (27010059188801,27135175289079)⟩,⟨powerIntervalFromScaled (734027177373794543/1000000000000000000:ℚ) (6357006715247,6361240779959), powerIntervalFromScaled (54191662555986021/50000000000000000:ℚ) (11249903566060,11251853913732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22029039268575,22110109084834), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23965921495326,24063549390898)⟩,⟨powerIntervalFromScaled (467678726919294543/1000000000000000000:ℚ) (3284239945182,3289618884356), powerIntervalFromScaled (38833533065081021/50000000000000000:ℚ) (6905327732324,6909086818831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394)⟩,⟨powerIntervalFromScaled (860482204648394543/1000000000000000000:ℚ) (8023969800256,8026566474654), powerIntervalFromScaled (59531700652561021/50000000000000000:ℚ) (12908055507338,12912906277126)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27010059188801,27135175289079), powerIntervalFromScaled (10406976421/6424368000:ℚ) (28210607908411,28347018454336)⟩,⟨powerIntervalFromScaled (56878066550357539/62500000000000000:ℚ) (8710140958828,8711908988587), powerIntervalFromScaled (275305475937149853/250000000000000000:ℚ) (11514931044786,11517322064063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23965921495326,24063549390898), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24967161171297,25073640425148)⟩,⟨powerIntervalFromScaled (37852205966138789/62500000000000000:ℚ) (4796385157122,4801567278975), powerIntervalFromScaled (193471025207449853/250000000000000000:ℚ) (6869059598305,6872852134408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605)⟩,⟨powerIntervalFromScaled (63490981291707539/62500000000000000:ℚ) (10232812000527,10233158637667), powerIntervalFromScaled (299187453018874853/250000000000000000:ℚ) (13005170142564,13010200940297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406976421/6424368000:ℚ) (28210607908411,28347018454336), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29439124107261,29587340545516)⟩,⟨powerIntervalFromScaled (485874221787149/500000000000000:ℚ) (9588815192570,9589406940477), powerIntervalFromScaled (233882504448328707/200000000000000000:ℚ) (12572865982510,12577103717300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24967161171297,25073640425148), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25990350352892,26106069667007)⟩,⟨powerIntervalFromScaled (323701884931449/500000000000000:ℚ) (5288709916184,5293663682531), powerIntervalFromScaled (164257086878148707/200000000000000000:ℚ) (7494176965092,7497354830239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031)⟩,⟨powerIntervalFromScaled (533184612678299/500000000000000:ℚ) (10985701385617,10987221596560), powerIntervalFromScaled (250615888758628707/200000000000000000:ℚ) (13910382470014,13917141732273)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29439124107261,29587340545516), powerIntervalFromScaled (2164751459/1284873600:ℚ) (30695691087389,30856232051961)⟩,⟨powerIntervalFromScaled (1033605246002046507/1000000000000000000:ℚ) (10495433991882,10496181014248), powerIntervalFromScaled (618903837729319913/500000000000000000:ℚ) (13663065744631,13669343894584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25990350352892,26106069667007), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27035550634869,27160903987257)⟩,⟨powerIntervalFromScaled (688727870565146507/1000000000000000000:ℚ) (5790565613812,5795217253605), powerIntervalFromScaled (434137434494119913/500000000000000000:ℚ) (8130658319135,8133131629461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760)⟩,⟨powerIntervalFromScaled (1116462262072746507/1000000000000000000:ℚ) (11748815128850,11751602513972), powerIntervalFromScaled (654511362669269913/500000000000000000:ℚ) (14828233015004,14836833611542)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (30695691087389,30856232051961), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31980390772074,32153781982769)⟩,⟨powerIntervalFromScaled (219122563108377127/200000000000000000:ℚ) (11429227403430,11431474925898), powerIntervalFromScaled (52255982547133217/40000000000000000:ℚ) (14784782089720,14793293586115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27035550634869,27160903987257), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28102822650424,28238209224936)⟩,⟨powerIntervalFromScaled (145919754057977127/200000000000000000:ℚ) (6300895490653,6305174340839), powerIntervalFromScaled (36593691515801217/40000000000000000:ℚ) (8777437268337,8779119650571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760), powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299)⟩,⟨powerIntervalFromScaled (233225124057017127/200000000000000000:ℚ) (12521200102915,12525344508294), powerIntervalFromScaled (54582766509253217/40000000000000000:ℚ) (15757724153190,15768274865586)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31980390772074,32153781982769), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33293303754552,33480077918822)⟩,⟨powerIntervalFromScaled (578882411284734473/500000000000000000:ℚ) (12390082995936,12393991965111), powerIntervalFromScaled (1375180775714672417/1000000000000000000:ℚ) (15937318504264,15948255489014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28102822650424,28238209224936), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29192226103266,29338050221581)⟩,⟨powerIntervalFromScaled (385004005202234473/500000000000000000:ℚ) (6818711770043,6822550274818), powerIntervalFromScaled (960978005990572417/1000000000000000000:ℚ) (9433507331536,9434315912771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621)⟩,⟨powerIntervalFromScaled (607675244961234473/500000000000000000:ℚ) (13301947103981,13307534651128), powerIntervalFromScaled (1419708705594572417/1000000000000000000:ℚ) (16697900123219,16710505670708)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33293303754552,33480077918822), powerIntervalFromScaled (907578671/513949440:ℚ) (33960365065569,34154032629491)⟩,⟨powerIntervalFromScaled (125489190920351849/100000000000000000:ℚ) (13939827287816,13946644264180), powerIntervalFromScaled (1343776284075873/976562500000000:ℚ) (15951666539701,15962634513493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29192226103266,29338050221581), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29745245529455,29896441627779)⟩,⟨powerIntervalFromScaled (84478414407491849/100000000000000000:ℚ) (7810413222507,7813250548031), powerIntervalFromScaled (1855991825629871/1953125000000000:ℚ) (9279868954768,9280888346091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158)⟩,⟨powerIntervalFromScaled (129896508394891849/100000000000000000:ℚ) (14661854391927,14670114835689), powerIntervalFromScaled (44172175564387311/31250000000000000:ℚ) (16591342583722,16603711232561)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (907578671/513949440:ℚ) (33960365065569,34154032629491), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34634509344144,34835206062052)⟩,⟨powerIntervalFromScaled (1286761370076992653/1000000000000000000:ℚ) (14460774028466,14468627092864), powerIntervalFromScaled (704925982697813199/500000000000000000:ℚ) (16528571703393,16540801272153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29745245529455,29896441627779), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30303819798093,30460490853751)⟩,⟨powerIntervalFromScaled (865249416465592653/1000000000000000000:ℚ) (8089184060680,8091705573412), powerIntervalFromScaled (486190222282763199/500000000000000000:ℚ) (9597953518056,9598532391878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894)⟩,⟨powerIntervalFromScaled (1323858044703992653/1000000000000000000:ℚ) (15074727945560,15083837541139), powerIntervalFromScaled (720069710689913199/500000000000000000:ℚ) (17050612053976,17064008871146)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34634509344144,34835206062052), powerIntervalFromScaled (23106247649/12848736000:ℚ) (35315746310499,35523608783944)⟩,⟨powerIntervalFromScaled (263732994314202583/200000000000000000:ℚ) (14988296649351,14997227087040), powerIntervalFromScaled (1443719038063623361/1000000000000000000:ℚ) (17112649653841,17126186764874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30303819798093,30460490853751), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30867956124048,31030205738358)⟩,⟨powerIntervalFromScaled (177119203393182583/200000000000000000:ℚ) (8369395643700,8371585496596), powerIntervalFromScaled (994378733505023361/1000000000000000000:ℚ) (9917749681996,9917870069460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894), powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345)⟩,⟨powerIntervalFromScaled (269727583703502583/200000000000000000:ℚ) (15489311358139,15499290406024), powerIntervalFromScaled (1466660911003723361/1000000000000000000:ℚ) (17511938214028,17526386177545)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (35315746310499,35523608783944), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36004085609951,36219251282127)⟩,⟨powerIntervalFromScaled (1350602012069557883/1000000000000000000:ℚ) (15522323871580,15532372861749), powerIntervalFromScaled (1477627348004026617/1000000000000000000:ℚ) (17703828686834,17718719186214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30867956124048,31030205738358), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31437661669537,31605594063934)⟩,⟨powerIntervalFromScaled (905822993424457883/1000000000000000000:ℚ) (8650943966905,8652786705483), powerIntervalFromScaled (1016261626184726617/1000000000000000000:ℚ) (10238794502135,10239150150375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974)⟩,⟨powerIntervalFromScaled (1373303713635657883/1000000000000000000:ℚ) (15905503634400,15916371973040), powerIntervalFromScaled (1493072989688726617/1000000000000000000:ℚ) (17975215782999,17990737383439)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36004085609951,36219251282127), powerIntervalFromScaled (23523028523/12848736000:ℚ) (36699536814154,36922143964407)⟩,⟨powerIntervalFromScaled (345642951407214691/250000000000000000:ℚ) (16062786572206,16073995187567), powerIntervalFromScaled (755788063951522269/500000000000000000:ℚ) (18302039164494,18318328796512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31437661669537,31605594063934), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32012943544959,32186663557167)⟩,⟨powerIntervalFromScaled (231482352896864691/250000000000000000:ℚ) (8933727617948,8935208178494), powerIntervalFromScaled (519014043589522269/500000000000000000:ℚ) (10561201291143,10562050106609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925)⟩,⟨powerIntervalFromScaled (349463614202314691/250000000000000000:ℚ) (16323205694576,16334982702705), powerIntervalFromScaled (759687290377422269/500000000000000000:ℚ) (18440341370255,18456958612828)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (36699536814154,36922143964407), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (707286840707587231/500000000000000000:ℚ) (16609617661853,16622026868290), powerIntervalFromScaled (1545564627393016579/1000000000000000000:ℚ) (18907213402262,18924947808933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32012943544959,32186663557167), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (472957177247837231/500000000000000000:ℚ) (9217647642347,9218751350006), powerIntervalFromScaled (1059677100315216579/1000000000000000000:ℚ) (10884988393183,10886347091399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (711144596337887231/500000000000000000:ℚ) (16742320298054,16755024897054), powerIntervalFromScaled (1545564627393016579/1000000000000000000:ℚ) (18907213402262,18924947808933)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T8Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T8Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (461763727/1070728000:ℚ) (1625697787187,1639428225970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (1017471559/3212184000:ℚ) (834755378429,844407354696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1625697787187,1639428225970), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2562400244070,2578604359384)⟩,⟨powerIntervalFromScaled (262294364123394543/1000000000000000000:ℚ) (1407531886952,1411593901663), powerIntervalFromScaled (556527555570080397/1000000000000000000:ℚ) (4237487018766,4242837790696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (834755378429,844407354696), powerIntervalFromScaled (536919011/1284873600:ℚ) (1518673768114,1531983217502)⟩,⟨powerIntervalFromScaled (366956478311594543/1000000000000000000:ℚ) (2302023236336,2306998039808), powerIntervalFromScaled (635621796445880397/1000000000000000000:ℚ) (5148293893542,5153319939980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216), powerIntervalFromScaled (296642737/856582400:ℚ) (1012146731767,1022936867860)⟩,⟨powerIntervalFromScaled (417861113275794543/1000000000000000000:ℚ) (2784631623926,2789868856986), powerIntervalFromScaled (676938717094780397/1000000000000000000:ℚ) (5645924939547,5650670464485)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2562400244070,2578604359384), powerIntervalFromScaled (499341369/856582400:ℚ) (3117147446973,3134014934702)⟩,⟨powerIntervalFromScaled (40377092040621787/100000000000000000:ℚ) (2648146651377,2653323160516), powerIntervalFromScaled (546022372752895433/1000000000000000000:ℚ) (4120811364301,4126184122418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1518673768114,1531983217502), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1943611621698,1958407040807)⟩,⟨powerIntervalFromScaled (52133170979571787/100000000000000000:ℚ) (3850696796154,3856101583934), powerIntervalFromScaled (650395020348495433/1000000000000000000:ℚ) (5324549702961,5329484137392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1012146731767,1022936867860), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1412045017502,1424900139821)⟩,⟨powerIntervalFromScaled (57468239989431787/100000000000000000:ℚ) (4441543247391,4446844294673), powerIntervalFromScaled (701047723983195433/1000000000000000000:ℚ) (5942952700378,5947499688453)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3117147446973,3134014934702), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036)⟩,⟨powerIntervalFromScaled (212806578712429061/500000000000000000:ℚ) (2860644587983,2865911343560), powerIntervalFromScaled (281823774872113229/500000000000000000:ℚ) (4317150766807,4322483806932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1943611621698,1958407040807), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (278130488181729061/500000000000000000:ℚ) (4234513493127,4239864884564), powerIntervalFromScaled (340500566135863229/500000000000000000:ℚ) (5695635331378,5700349196558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1412045017502,1424900139821), powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942)⟩,⟨powerIntervalFromScaled (305254950117129061/500000000000000000:ℚ) (4853051523996,4858211005722), powerIntervalFromScaled (367078896345663229/500000000000000000:ℚ) (6358664105215,6362896835981)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4059674942352,4076653517633)⟩,⟨powerIntervalFromScaled (465941864691081199/1000000000000000000:ℚ) (3266385382051,3271761291742), powerIntervalFromScaled (535131298280341439/1000000000000000000:ℚ) (4000947400090,4006337687941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2687680642452,2704079361428)⟩,⟨powerIntervalFromScaled (603199280311581199/1000000000000000000:ℚ) (4768146227744,4773339265521), powerIntervalFromScaled (665668096533841439/1000000000000000000:ℚ) (5508737044046,5513566589096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942), powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805)⟩,⟨powerIntervalFromScaled (657298344073881199/1000000000000000000:ℚ) (5407554784457,5412443089353), powerIntervalFromScaled (719782754383241439/1000000000000000000:ℚ) (6177083907353,6181458972962)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (29/64:ℚ) (1808968196782,1823344584204)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4059674942352,4076653517633), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4229800940129,4246683841784)⟩,⟨powerIntervalFromScaled (481858101235339571/1000000000000000000:ℚ) (3431150017513,3436548536216), powerIntervalFromScaled (258863485590945321/500000000000000000:ℚ) (3811750041548,3817157195046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2687680642452,2704079361428), powerIntervalFromScaled (9540977249/17131648000:ℚ) (2824323440074,2840903574589)⟩,⟨powerIntervalFromScaled (622436127954839571/1000000000000000000:ℚ) (4992578801607,4997678417257), powerIntervalFromScaled (327463200585945321/500000000000000000:ℚ) (5378988756321,5383893149281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805), powerIntervalFromScaled (2076499159/4111595520:ℚ) (2286515610834,2302188907505)⟩,⟨powerIntervalFromScaled (676307594663239571/1000000000000000000:ℚ) (5638214533184,5642964911310), powerIntervalFromScaled (354460245020495321/500000000000000000:ℚ) (6040988481178,6045465100154)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1808968196782,1823344584204), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4229800940129,4246683841784), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4403683155063,4420435557260)⟩,⟨powerIntervalFromScaled (120007424714474781/250000000000000000:ℚ) (3412091867283,3417488376528), powerIntervalFromScaled (128901300381861877/250000000000000000:ℚ) (3788884603098,3794292873412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9540977249/17131648000:ℚ) (2824323440074,2840903574589), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2964611736080,2981346246796)⟩,⟨powerIntervalFromScaled (155984657476074781/250000000000000000:ℚ) (5010245724037,5015337347491), powerIntervalFromScaled (164038237883236877/250000000000000000:ℚ) (5393754477517,5398650582338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/4111595520:ℚ) (2286515610834,2302188907505), powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814)⟩,⟨powerIntervalFromScaled (169369920800624781/250000000000000000:ℚ) (5652536570276,5657277921314), powerIntervalFromScaled (177483433614236877/250000000000000000:ℚ) (6053642867419,6058110232126)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4403683155063,4420435557260), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4581332813646,4597919090347)⟩,⟨powerIntervalFromScaled (119305904726549551/250000000000000000:ℚ) (3382908639716,3388301768390), powerIntervalFromScaled (256251727797323193/500000000000000000:ℚ) (3755537067694,3760946602900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2964611736080,2981346246796), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3108558645573,3125419580898)⟩,⟨powerIntervalFromScaled (156118392462774551/250000000000000000:ℚ) (5016540508230,5021629261908), powerIntervalFromScaled (328205298746473193/500000000000000000:ℚ) (5396857759009,5401752114373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2578118759500,2594348821408)⟩,⟨powerIntervalFromScaled (169395161450024551/250000000000000000:ℚ) (5653770796487,5658511367104), powerIntervalFromScaled (354937473741723193/500000000000000000:ℚ) (6052908448569,6057376351425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4581332813646,4597919090347), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4762760969430,4779144704825)⟩,⟨powerIntervalFromScaled (47344200907868957/100000000000000000:ℚ) (3343706033178,3349094037616), powerIntervalFromScaled (101684823560587413/200000000000000000:ℚ) (3711821994118,3717232527679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3108558645573,3125419580898), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3256177041356,3273135551644)⟩,⟨powerIntervalFromScaled (62404292439678957/100000000000000000:ℚ) (5011472788848,5016563853797), powerIntervalFromScaled (131140306922047413/200000000000000000:ℚ) (5388318639359,5393217802282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2578118759500,2594348821408), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580)⟩,⟨powerIntervalFromScaled (67661173460318957/100000000000000000:ℚ) (5641929785348,5646677826901), powerIntervalFromScaled (141749104643507413/200000000000000000:ℚ) (6038804175822,6043282388263)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4762760969430,4779144704825), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4947978508755,4964122507372)⟩,⟨powerIntervalFromScaled (234343565343287971/500000000000000000:ℚ) (3294620282122,3300000916943), powerIntervalFromScaled (251684850386814879/500000000000000000:ℚ) (3657883707459,3663294429069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3256177041356,3273135551644), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3407479563536,3424505914763)⟩,⟨powerIntervalFromScaled (311324394973737971/500000000000000000:ℚ) (4995078148931,5000176639492), powerIntervalFromScaled (327014046790514879/500000000000000000:ℚ) (5368182712745,5373093133518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2888595605356,2905250380958)⟩,⟨powerIntervalFromScaled (337287171663987971/500000000000000000:ℚ) (5617056663741,5621820279717), powerIntervalFromScaled (353273507707964879/500000000000000000:ℚ) (6011379143932,6015877264228)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4947978508755,4964122507372), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5136996156198,5152862452714)⟩,⟨powerIntervalFromScaled (115740341240305433/250000000000000000:ℚ) (3235818609221,3241188999001), powerIntervalFromScaled (24867142637181061/50000000000000000:ℚ) (3593896727546,3599306154857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3407479563536,3424505914763), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3562478628540,3579542215503)⟩,⟨powerIntervalFromScaled (155073347170580433/250000000000000000:ℚ) (4967418055363,4972528894662), powerIntervalFromScaled (32569637363276061/50000000000000000:ℚ) (5336521085978,5341448983997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2888595605356,2905250380958), powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541)⟩,⟨powerIntervalFromScaled (167867502994630433/250000000000000000:ℚ) (5579225148880,5584012142840), powerIntervalFromScaled (35164057154176061/50000000000000000:ℚ) (5970712637182,5975239938823)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5136996156198,5152862452714), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5329824479740,5345374348505)⟩,⟨powerIntervalFromScaled (456267220150206601/1000000000000000000:ℚ) (3167499849314,3172856361132), powerIntervalFromScaled (490346365931162821/1000000000000000000:ℚ) (3520066351789,3525472203039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3562478628540,3579542215503), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3721186437611,3738255796660)⟩,⟨powerIntervalFromScaled (616979075334706601/1000000000000000000:ℚ) (4928579889020,4933707685271), powerIntervalFromScaled (647798118696962821/1000000000000000000:ℚ) (5293430423635,5298381664097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3218105855212,3235042225213)⟩,⟨powerIntervalFromScaled (667300432479406601/1000000000000000000:ℚ) (5528539699227,5533357423225), powerIntervalFromScaled (698949797162462821/1000000000000000000:ℚ) (5916914281588,5921479562177)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5329824479740,5345374348505), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5526473895694,5541667859981)⟩,⟨powerIntervalFromScaled (448607339516366599/1000000000000000000:ℚ) (3089895260531,3095233377473), powerIntervalFromScaled (482383186005419341/1000000000000000000:ℚ) (3436629405856,3442028473459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3721186437611,3738255796660), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3883614984809,3900657806156)⟩,⟨powerIntervalFromScaled (612708344898866599/1000000000000000000:ℚ) (4878677070418,4883825994001), powerIntervalFromScaled (643246990218319341/1000000000000000000:ℚ) (5239033082389,5244013053839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3218105855212,3235042225213), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876)⟩,⟨powerIntervalFromScaled (662067455326866599/1000000000000000000:ℚ) (5465135782086,5469990985495), powerIntervalFromScaled (693555048458219341/1000000000000000000:ℚ) (5850124306023,5854735736651)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5526473895694,5541667859981), powerIntervalFromScaled (2647017413/3426329600:ℚ) (5726954673394,5741752514381)⟩,⟨powerIntervalFromScaled (439984510385431053/1000000000000000000:ℚ) (3003269543292,3008583739015), powerIntervalFromScaled (118364105709353721/250000000000000000:ℚ) (3343855179901,3349243205109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3883614984809,3900657806156), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4049776064566,4066759204177)⟩,⟨powerIntervalFromScaled (607483841405831053/1000000000000000000:ℚ) (4817849283300,4823022944604), powerIntervalFromScaled (159435578481478721/250000000000000000:ℚ) (5173477337081,5178490829804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3566802472822,3583866644342)⟩,⟨powerIntervalFromScaled (655773097389331053/1000000000000000000:ℚ) (5389180262559,5394078941285), powerIntervalFromScaled (171774789241578721/250000000000000000:ℚ) (5770513916700,5775178891771)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (2647017413/3426329600:ℚ) (5726954673394,5741752514381), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5931276939658,5945637705167)⟩,⟨powerIntervalFromScaled (215200837207205499/500000000000000000:ℚ) (2907922094174,2913205708692), powerIntervalFromScaled (18542774510343221/40000000000000000:ℚ) (3242046573409,3247418122168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4049776064566,4066759204177), powerIntervalFromScaled (574496653/856582400:ℚ) (4219681278829,4236570769921)⟩,⟨powerIntervalFromScaled (300654183969505499/500000000000000000:ℚ) (4746262800254,4751464128292), powerIntervalFromScaled (25251488945655221/40000000000000000:ℚ) (5096937702618,5101988787887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3566802472822,3583866644342), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082)⟩,⟨powerIntervalFromScaled (324209775511455499/500000000000000000:ℚ) (5300871920824,5305819166879), powerIntervalFromScaled (27183383312631221/40000000000000000:ℚ) (5678285791528,5683010779033)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5931276939658,5945637705167), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6351485757977,6364846624817)⟩,⟨powerIntervalFromScaled (49838818302157743/125000000000000000:ℚ) (2599663458905,2604815934258), powerIntervalFromScaled (230872920102937381/500000000000000000:ℚ) (3223378908309,3228746930367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4219681278829,4236570769921), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4570769596341,4587366654396)⟩,⟨powerIntervalFromScaled (72057317932420243/125000000000000000:ℚ) (4461669736713,4466965122673), powerIntervalFromScaled (316452703144387381/500000000000000000:ℚ) (5116090872226,5121132707798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4126141443505,4143086491934)⟩,⟨powerIntervalFromScaled (77610819963195243/125000000000000000:ℚ) (4974379223694,4979486976464), powerIntervalFromScaled (340017178347687381/500000000000000000:ℚ) (5683792687660,5688514153264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6351485757977,6364846624817), powerIntervalFromScaled (536919011/642436800:ℚ) (6787178672169,6799367239437)⟩,⟨powerIntervalFromScaled (2992057933887087/8000000000000000:ℚ) (2367116057399,2372134314052), powerIntervalFromScaled (109020379640320163/250000000000000000:ℚ) (2964317667615,2969619915971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4570769596341,4587366654396), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627)⟩,⟨powerIntervalFromScaled (4469049079335087/8000000000000000:ℚ) (4260974369540,4266320140509), powerIntervalFromScaled (153538283681220163/250000000000000000:ℚ) (4895541165382,4900683032730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4126141443505,4143086491934), powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716)⟩,⟨powerIntervalFromScaled (4799489260063887/8000000000000000:ℚ) (4730402306411,4735609550385), powerIntervalFromScaled (164653987502120163/250000000000000000:ℚ) (5423443850360,5428323110703)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6787178672169,6799367239437), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (224486066391662769/500000000000000000:ℚ) (3093577214889,3098916268763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (316996542456612769/500000000000000000:ℚ) (5128977687861,5134013240663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (337673294950862769/500000000000000000:ℚ) (5626480389804,5631238124066)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15887003065191,15921246205310)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (464434620531/1000000000000:ℚ) (3250916306238,3256289475242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15887003065191,15921246205310), powerIntervalFromScaled (574496653/428291200:ℚ) (18803078370230,18858382478406)⟩,⟨powerIntervalFromScaled (324124961519806601/1000000000000000000:ℚ) (1919273587431,1923935363484), powerIntervalFromScaled (175422085549895163/250000000000000000:ℚ) (5950910964266,5955452328035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15520671269009,15552437200819)⟩,⟨powerIntervalFromScaled (25427577736606601/1000000000000000000:ℚ) (46087842887,46453695002), powerIntervalFromScaled (92773453610220163/250000000000000000:ℚ) (2340149391700,2345149970160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16712153148514,16752119673603)⟩,⟨powerIntervalFromScaled (96988885948106601/1000000000000000000:ℚ) (327664856829,329315196652), powerIntervalFromScaled (122765515429820163/250000000000000000:ℚ) (3527596365997,3533002685406)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18803078370230,18858382478406), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20360007987592,20427448324340)⟩,⟨powerIntervalFromScaled (140485841240974551/250000000000000000:ℚ) (4298040237002,4303377729259), powerIntervalFromScaled (38975276802656061/50000000000000000:ℚ) (6942286851998,6946011563881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15520671269009,15552437200819), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16928551334946,16970050813211)⟩,⟨powerIntervalFromScaled (58425663710449551/250000000000000000:ℚ) (1188553759628,1192280104247), powerIntervalFromScaled (21688289247011061/50000000000000000:ℚ) (2941283072694,2946577902403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16712153148514,16752119673603), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18388169166340,18440339058787)⟩,⟨powerIntervalFromScaled (88212710698074551/250000000000000000:ℚ) (2173544030850,2178425046321), powerIntervalFromScaled (29039730474891061/50000000000000000:ℚ) (4510925306370,4516206275877)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20360007987592,20427448324340), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314)⟩,⟨powerIntervalFromScaled (654228015213581199/1000000000000000000:ℚ) (5370587040330,5375496122686), powerIntervalFromScaled (222402537217936877/250000000000000000:ℚ) (8425034649761,8427156994360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16928551334946,16970050813211), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (311082349948981199/1000000000000000000:ℚ) (1807188484348,1811738236569), powerIntervalFromScaled (132158257050236877/250000000000000000:ℚ) (3929966505157,3935364695840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18388169166340,18440339058787), powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799)⟩,⟨powerIntervalFromScaled (457044133088381199/1000000000000000000:ℚ) (3175405064065,3180763291654), powerIntervalFromScaled (176198797980061877/250000000000000000:ℚ) (5989554614227,5994068445708)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314), powerIntervalFromScaled (443741869/302323200:ℚ) (22820055942563,22907795320333)⟩,⟨powerIntervalFromScaled (781190050831220279/1000000000000000000:ℚ) (6964278024728,6967982146051), powerIntervalFromScaled (455380913237413229/500000000000000000:ℚ) (8720137641145,8721892996321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19163439538564,19221500660172)⟩,⟨powerIntervalFromScaled (423054429330920279/1000000000000000000:ℚ) (2835483070998,2840740386893), powerIntervalFromScaled (271066180229363229/500000000000000000:ℚ) (4077870151388,4083249786369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799), powerIntervalFromScaled (14535494113/10278988800:ℚ) (21063509088488,21136618972974)⟩,⟨powerIntervalFromScaled (597866882390820279/1000000000000000000:ℚ) (4706516788928,4711732794647), powerIntervalFromScaled (366822095869463229/500000000000000000:ℚ) (6352147765543,6356385737309)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22820055942563,22907795320333), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23673490458949,23768569823378)⟩,⟨powerIntervalFromScaled (413505100392379061/500000000000000000:ℚ) (7570835807483,7573932890618), powerIntervalFromScaled (240384036135196557/250000000000000000:ℚ) (9441535796332,9442333260068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19163439538564,19221500660172), powerIntervalFromScaled (1041916289/755808000:ℚ) (19941411155324,20005531837247)⟩,⟨powerIntervalFromScaled (230674280192429061/500000000000000000:ℚ) (3219316439415,3224683672966), powerIntervalFromScaled (146308086481921557/250000000000000000:ℚ) (4561513204752,4566778545340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/10278988800:ℚ) (21063509088488,21136618972974), powerIntervalFromScaled (296642737/205579776:ℚ) (21998580684656,22079396318858)⟩,⟨powerIntervalFromScaled (325677757688629061/500000000000000000:ℚ) (5336074200034,5341002342764), powerIntervalFromScaled (198154698522196557/250000000000000000:ℚ) (7114060582387,7117621764890)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23673490458949,23768569823378), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24543706328317,24646418633818)⟩,⟨powerIntervalFromScaled (436003275297412349/500000000000000000:ℚ) (8181906526700,8184319846286), powerIntervalFromScaled (1011524260541695433/1000000000000000000:ℚ) (10169044494438,10169295403207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19941411155324,20005531837247), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20735964455613,20806420709306)⟩,⟨powerIntervalFromScaled (249399310116162349/500000000000000000:ℚ) (3609319739669,3614729630988), powerIntervalFromScaled (627524468090495433/1000000000000000000:ℚ) (5052489176254,5057561319108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21998580684656,22079396318858), powerIntervalFromScaled (296642737/201548800:ℚ) (22955408784649,23044302419764)⟩,⟨powerIntervalFromScaled (352257786582762349/500000000000000000:ℚ) (5986073406706,5990589733473), powerIntervalFromScaled (851312639136295433/1000000000000000000:ℚ) (7899004747788,7901743269161)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24543706328317,24646418633818), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24985120518840,25091760283614)⟩,⟨powerIntervalFromScaled (937911576595896311/1000000000000000000:ℚ) (9103616225254,9104872854143), powerIntervalFromScaled (1015745107391319423/1000000000000000000:ℚ) (10231182276446,10231526459720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20735964455613,20806420709306), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21139473409089,21213202150436)⟩,⟨powerIntervalFromScaled (557137389325496311/1000000000000000000:ℚ) (4244291827124,4249641169800), powerIntervalFromScaled (627889294073519423/1000000000000000000:ℚ) (5056793364833,5061863493607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22955408784649,23044302419764), powerIntervalFromScaled (30554201911/20557977600:ℚ) (23442001792415,23535075744985)⟩,⟨powerIntervalFromScaled (779081822229096311/1000000000000000000:ℚ) (6936758786633,6940488658425), powerIntervalFromScaled (860076653528419423/1000000000000000000:ℚ) (8018429701796,8021032725578)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24985120518840,25091760283614), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25430745870735,25541387684934)⟩,⟨powerIntervalFromScaled (96030446576041787/100000000000000000:ℚ) (9423821775134,9424643755196), powerIntervalFromScaled (1039600607504436969/1000000000000000000:ℚ) (10584615853353,10585501055266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21139473409089,21213202150436), powerIntervalFromScaled (122414859/85658240:ℚ) (21547144703038,21624216365636)⟩,⟨powerIntervalFromScaled (57573975478531787/100000000000000000:ℚ) (4453521255347,4458818949475), powerIntervalFromScaled (647883475574636969/1000000000000000000:ℚ) (5294452354341,5299403047166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30554201911/20557977600:ℚ) (23442001792415,23535075744985), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945)⟩,⟨powerIntervalFromScaled (80599259311791787/100000000000000000:ℚ) (7290613872563,7294000629877), powerIntervalFromScaled (888602589405536969/1000000000000000000:ℚ) (8411058088882,8413197442485)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25430745870735,25541387684934), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25880587581219,25995306479898)⟩,⟨powerIntervalFromScaled (245621024329510821/250000000000000000:ℚ) (9744420311946,9744791108912), powerIntervalFromScaled (1063247982278580397/1000000000000000000:ℚ) (10938691780469,10940136432276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21547144703038,21624216365636), powerIntervalFromScaled (74098567337/51394944000:ℚ) (21958983888142,22039469376089)⟩,⟨powerIntervalFromScaled (148530995137085821/250000000000000000:ℚ) (4663410346458,4668641713242), powerIntervalFromScaled (667664271897680397/1000000000000000000:ℚ) (5532956684269,5537771757355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945), powerIntervalFromScaled (2076499159/1370531840:ℚ) (24431585671764,24533306296215)⟩,⟨powerIntervalFromScaled (208203830399535821/250000000000000000:ℚ) (7648823093511,7651836825386), powerIntervalFromScaled (917047963910280397/1000000000000000000:ℚ) (8808459901088,8810102545654)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25880587581219,25995306479898), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26334650811453,26453522271948)⟩,⟨powerIntervalFromScaled (1004448636777916649/1000000000000000000:ℚ) (10065148874990,10065245078918), powerIntervalFromScaled (271671301281594163/250000000000000000:ℚ) (11293237339300,11295259115924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (21958983888142,22039469376089), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22374996473505,22458967158403)⟩,⟨powerIntervalFromScaled (612288267470216649/1000000000000000000:ℚ) (4873777246671,4878928204383), powerIntervalFromScaled (171807423442969163/250000000000000000:ℚ) (5772120189623,5776784100216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1370531840:ℚ) (24431585671764,24533306296215), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24934592326351,25040780652187)⟩,⟨powerIntervalFromScaled (859548445832416649/1000000000000000000:ℚ) (8011215854466,8013827137455), powerIntervalFromScaled (236352760787569163/250000000000000000:ℚ) (9210462698939,9211576103319)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (85/128:ℚ) (4130202498755,4147145337302)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26334650811453,26453522271948), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26563267099617,26684243282521)⟩,⟨powerIntervalFromScaled (519052824301545381/500000000000000000:ℚ) (10562355782890,10563206390654), powerIntervalFromScaled (1086730565037007861/1000000000000000000:ℚ) (11293926982438,11295949897815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22374996473505,22458967158403), powerIntervalFromScaled (30029218097/20557977600:ℚ) (22584569501676,22670309694687)⟩,⟨powerIntervalFromScaled (321070107404145381/500000000000000000:ℚ) (5225831344490,5230818163903), powerIntervalFromScaled (685337206253607861/1000000000000000000:ℚ) (5748846769367,5753526039016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24934592326351,25040780652187), powerIntervalFromScaled (21061634327/13705318400:ℚ) (25188152753438,25296611313689)⟩,⟨powerIntervalFromScaled (449049900046445381/500000000000000000:ℚ) (8543092549625,8545069869333), powerIntervalFromScaled (947967368153807861/1000000000000000000:ℚ) (9246973538122,9248037582699)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4130202498755,4147145337302), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26563267099617,26684243282521), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26792940687092,26916040626423)⟩,⟨powerIntervalFromScaled (524528961590129051/500000000000000000:ℚ) (10725779181521,10726885364460), powerIntervalFromScaled (219631051412039481/200000000000000000:ℚ) (11468049340685,11470361747206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30029218097/20557977600:ℚ) (22584569501676,22670309694687), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22795187927327,22882715645331)⟩,⟨powerIntervalFromScaled (325594081693079051/500000000000000000:ℚ) (5334065658618,5338994900527), powerIntervalFromScaled (138964551790199481/200000000000000000:ℚ) (5865797620455,5870398321353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21061634327/13705318400:ℚ) (25188152753438,25296611313689), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25443085873180,25553839034277)⟩,⟨powerIntervalFromScaled (455773244281179051/500000000000000000:ℚ) (8731146955605,8732888332841), powerIntervalFromScaled (192387019569119481/200000000000000000:ℚ) (9447275812177,9448065321223)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (87/128:ℚ) (4342982218355,4359783851005)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26792940687092,26916040626423), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27023672209125,27148914993458)⟩,⟨powerIntervalFromScaled (211991120723043431/200000000000000000:ℚ) (10889173865920,10890539249078), powerIntervalFromScaled (554763064213711727/500000000000000000:ℚ) (11642186186940,11644792007134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22795187927327,22882715645331), powerIntervalFromScaled (151445394359/102789888000:ℚ) (23006852427699,23096185745193)⟩,⟨powerIntervalFromScaled (132036065527743431/200000000000000000:ℚ) (5442327951803,5447196373817), powerIntervalFromScaled (352126601800461727/500000000000000000:ℚ) (5982807533107,5987326198107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25443085873180,25553839034277), powerIntervalFromScaled (12755637691/8223191040:ℚ) (25699392650343,25812464861324)⟩,⟨powerIntervalFromScaled (184994024444803431/200000000000000000:ℚ) (8920170359320,8921668586680), powerIntervalFromScaled (487940557607011727/500000000000000000:ℚ) (9648620961816,9649128223937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4342982218355,4359783851005), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27023672209125,27148914993458), powerIntervalFromScaled (819326371/513949440:ℚ) (27255462298805,27382867071123)⟩,⟨powerIntervalFromScaled (267699618791055457/250000000000000000:ℚ) (11052520504871,11054148625081), powerIntervalFromScaled (224168589066125001/200000000000000000:ℚ) (11816317527743,11819220592525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (23006852427699,23096185745193), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23219563677557,23310720726472)⟩,⟨powerIntervalFromScaled (167279124255405457/250000000000000000:ℚ) (5550597745735,5555402179697), powerIntervalFromScaled (142725662173105001/200000000000000000:ℚ) (6099855481377,6104288720992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/8223191040:ℚ) (25699392650343,25812464861324), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102)⟩,⟨powerIntervalFromScaled (234592629821505457/250000000000000000:ℚ) (9110143501747,9111391433585), powerIntervalFromScaled (197961044405705001/200000000000000000:ℚ) (9850989421658,9851206788572)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27255462298805,27382867071123), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27488311587085,27617897544617)⟩,⟨powerIntervalFromScaled (108158632557395649/100000000000000000:ℚ) (11215799999427,11217694305699), powerIntervalFromScaled (56605273833676021/50000000000000000:ℚ) (11990423600399,11993627649433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23219563677557,23310720726472), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23433322349213,23526321318738)⟩,⟨powerIntervalFromScaled (67799646344915649/100000000000000000:ℚ) (5658854897703,5663592249388), powerIntervalFromScaled (36147392704281021/50000000000000000:ℚ) (6216920767411,6221265269523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102), powerIntervalFromScaled (64371473929/41115955200:ℚ) (26216131016899,26333915003812)⟩,⟨powerIntervalFromScaled (95174750028005649/100000000000000000:ℚ) (9301047423086,9302037975499), powerIntervalFromScaled (50185361129651021/50000000000000000:ℚ) (10054281804846,10054361918304)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27488311587085,27617897544617), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27722220702793,27854007096861)⟩,⟨powerIntervalFromScaled (273079736256499561/250000000000000000:ℚ) (11378993477877,11381157331796), powerIntervalFromScaled (1143313494010795093/1000000000000000000:ℚ) (12164484868063,12167993550132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23433322349213,23526321318738), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23648129112538,23742988248947)⟩,⟨powerIntervalFromScaled (171705005309699561/250000000000000000:ℚ) (5767079590351,5771746839148), powerIntervalFromScaled (732211609219395093/1000000000000000000:ℚ) (6333983011700,6338235541263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64371473929/41115955200:ℚ) (26216131016899,26333915003812), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26476564516830,26596741393625)⟩,⟨powerIntervalFromScaled (241275222001849561/250000000000000000:ℚ) (9492863452612,9493589603411), powerIntervalFromScaled (1017586923687195093/1000000000000000000:ℚ) (10258334344776,10258719460645)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27722220702793,27854007096861), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27957190272652,28091196408516)⟩,⟨powerIntervalFromScaled (220599225216802669/200000000000000000:ℚ) (11542082290935,11544518967057), powerIntervalFromScaled (1154466771490472187/1000000000000000000:ℚ) (12338482015042,12342298888419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23648129112538,23742988248947), powerIntervalFromScaled (154044002107/102789888000:ℚ) (23863984634989,23960722241460)⟩,⟨powerIntervalFromScaled (139117393411702669/200000000000000000:ℚ) (5875252321975,5879846520563), powerIntervalFromScaled (741419354784872187/1000000000000000000:ℚ) (6451022143859,6455179542582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26476564516830,26596741393625), powerIntervalFromScaled (21654919801/13705318400:ℚ) (26738375495323,26860970038709)⟩,⟨powerIntervalFromScaled (195686101497542669/200000000000000000:ℚ) (9685573199052,9686027987731), powerIntervalFromScaled (1031444134509772187/1000000000000000000:ℚ) (10463345753450,10464043330669)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27957190272652,28091196408516), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28193220921293,28329466157996)⟩,⟨powerIntervalFromScaled (556808831821152347/500000000000000000:ℚ) (11705048007101,11707760693358), powerIntervalFromScaled (1165565085797136599/1000000000000000000:ℚ) (12512395942260,12516524475088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (23863984634989,23960722241460), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24080889581623,24179524018068)⟩,⟨powerIntervalFromScaled (352148549938002347/500000000000000000:ℚ) (5983353897337,5987872171344), powerIntervalFromScaled (750570871804336599/1000000000000000000:ℚ) (6568018393868,6572077579896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21654919801/13705318400:ℚ) (26738375495323,26860970038709), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27001564898343,27126601966269)⟩,⟨powerIntervalFromScaled (495868092954702347/500000000000000000:ℚ) (9879158541443,9879335069135), powerIntervalFromScaled (1045278666624436599/1000000000000000000:ℚ) (10669297640283,10670315074708)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (185/256:ℚ) (4957841155533,4973971478671)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28193220921293,28329466157996), powerIntervalFromScaled (333577415833/205579776000:ℚ) (28311634344785,28449006408316)⟩,⟨powerIntervalFromScaled (1130722302451050001/1000000000000000000:ℚ) (11968997902227,11972164709552), powerIntervalFromScaled (1164627154780463229/1000000000000000000:ℚ) (12497668502274,12501770504209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24080889581623,24179524018068), powerIntervalFromScaled (12401478401/8223191040:ℚ) (24189735796187,24289325550268)⟩,⟨powerIntervalFromScaled (719489168484050001/1000000000000000000:ℚ) (6173392872468,6177770750837), powerIntervalFromScaled (748659068975663229/1000000000000000000:ℚ) (6543522099201,6547602103827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27001564898343,27126601966269), powerIntervalFromScaled (43606482339/27410636800:ℚ) (27133676803663,27259944480903)⟩,⟨powerIntervalFromScaled (1011556700156050001/1000000000000000000:ℚ) (10169521601760,10169773224584), powerIntervalFromScaled (1045720962039163229/1000000000000000000:ℚ) (10675902932652,10676930723149)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4957841155533,4973971478671), powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754)⟩ ![
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (28311634344785,28449006408316), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28430313271268,28568817021489)⟩,⟨powerIntervalFromScaled (568012348612444587/500000000000000000:ℚ) (12051199072749,12054509067292), powerIntervalFromScaled (1170100912880599123/1000000000000000000:ℚ) (12583695123361,12587952459675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12401478401/8223191040:ℚ) (24189735796187,24289325550268), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24298844615117,24399394298008)⟩,⟨powerIntervalFromScaled (361917421182544587/500000000000000000:ℚ) (6228099233292,6232435091641), powerIntervalFromScaled (753158640532499123/1000000000000000000:ℚ) (6601222215476,6605252968584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43606482339/27410636800:ℚ) (27133676803663,27259944480903), powerIntervalFromScaled (3856355581/2418585600:ℚ) (27266133668193,27393638199576)⟩,⟨powerIntervalFromScaled (509114471556344587/500000000000000000:ℚ) (10267804350641,10268203767774), powerIntervalFromScaled (1052583030689299123/1000000000000000000:ℚ) (10778547415325,10779736908345)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754), powerIntervalFromScaled (187/256:ℚ) (5074339787457,5090301759609)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28430313271268,28568817021489), powerIntervalFromScaled (19698630571/12092928000:ℚ) (28549257778241,28688898081692)⟩,⟨powerIntervalFromScaled (1141313087997452679/1000000000000000000:ℚ) (12133360260069,12136814198306), powerIntervalFromScaled (73472549053789799/62500000000000000:ℚ) (12669689313469,12674102792317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24298844615117,24399394298008), powerIntervalFromScaled (103778754633/68526592000:ℚ) (24408216120878,24509730350797)⟩,⟨powerIntervalFromScaled (728166222382352679/1000000000000000000:ℚ) (6282777876417,6287071030863), powerIntervalFromScaled (47352750735696049/62500000000000000:ℚ) (6658900032393,6662880812825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2418585600:ℚ) (27266133668193,27393638199576), powerIntervalFromScaled (131412732491/82231910400:ℚ) (27398935609154,27527683249590)⟩,⟨powerIntervalFromScaled (1024895127689952679/1000000000000000000:ℚ) (10366296067532,10366844984429), powerIntervalFromScaled (66214956353152299/62500000000000000:ℚ) (10881415051028,10882768043860)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5074339787457,5090301759609), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (28549257778241,28688898081692), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28668467943071,28809249672965)⟩,⟨powerIntervalFromScaled (573293724944014107/500000000000000000:ℚ) (12215479232325,12219077860003), powerIntervalFromScaled (1181006743804761567/1000000000000000000:ℚ) (12755648769822,12760219188293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103778754633/68526592000:ℚ) (24408216120878,24509730350797), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24517850395788,24620333797987)⟩,⟨powerIntervalFromScaled (366241642075864107/500000000000000000:ℚ) (6337426506370,6341676282080), powerIntervalFromScaled (762115156306961567/1000000000000000000:ℚ) (6716553190426,6720483286384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131412732491/82231910400:ℚ) (27398935609154,27527683249590), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27532082743540,27662079758002)⟩,⟨powerIntervalFromScaled (515777616489664107/500000000000000000:ℚ) (10464994588086,10465694702482), powerIntervalFromScaled (1066289752308461567/1000000000000000000:ℚ) (10984503636398,10986021918497)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (189/256:ℚ) (5192292764599,5208071687755)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28668467943071,28809249672965), powerIntervalFromScaled (112058674527/68526592000:ℚ) (28787943843001,28929871879213)⟩,⟨powerIntervalFromScaled (230369551630131281/200000000000000000:ℚ) (12297553770251,12301297822413), powerIntervalFromScaled (74152422683937589/62500000000000000:ℚ) (12841571202233,12846299346375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24517850395788,24620333797987), powerIntervalFromScaled (312635567773/205579776000:ℚ) (24627747522023,24731204728772)⟩,⟨powerIntervalFromScaled (147357200684471281/200000000000000000:ℚ) (6392042844836,6396248576000), powerIntervalFromScaled (47910752993681339/62500000000000000:ℚ) (6774179347068,6778058056099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27532082743540,27662079758002), powerIntervalFromScaled (26401203593/16446382080:ℚ) (27665575188124,27796827851630)⟩,⟨powerIntervalFromScaled (207641847639511281/200000000000000000:ℚ) (10563897762865,10564750764777), powerIntervalFromScaled (67070897511543839/62500000000000000:ℚ) (11087810982831,11089496335815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5192292764599,5208071687755), powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841)⟩ ![
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (28787943843001,28929871879213), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28907685555145,29050764784202)⟩,⟨powerIntervalFromScaled (1157093988173239271/1000000000000000000:ℚ) (12379581667062,12383471868072), powerIntervalFromScaled (1191856815649135369/1000000000000000000:ℚ) (12927454332979,12932340977822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (312635567773/205579776000:ℚ) (24627747522023,24731204728772), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24737907581610,24842343232194)⟩,⟨powerIntervalFromScaled (741074356075439271/1000000000000000000:ℚ) (6446624630429,6450785660242), powerIntervalFromScaled (771014660448335369/1000000000000000000:ℚ) (6831776176625,6835602805594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26401203593/16446382080:ℚ) (27665575188124,27796827851630), powerIntervalFromScaled (66151330351/41115955200:ℚ) (27799413059451,27931927657052)⟩,⟨powerIntervalFromScaled (1044857122685539271/1000000000000000000:ℚ) (10663003457115,10664011028848), powerIntervalFromScaled (1079973102934135369/1000000000000000000:ℚ) (11191334916251,11193189113911)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841), powerIntervalFromScaled (191/256:ℚ) (5311702564611,5327283562311)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28907685555145,29050764784202), powerIntervalFromScaled (67495065491/41115955200:ℚ) (29027693156492,29171928471563)⟩,⟨powerIntervalFromScaled (1162326115476250841/1000000000000000000:ℚ) (12461560728334,12465597791907), powerIntervalFromScaled (239452175087835281/200000000000000000:ℚ) (13013295896681,13018341806264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24737907581610,24842343232194), powerIntervalFromScaled (313934871647/205579776000:ℚ) (24848330656432,24953749397136)⟩,⟨powerIntervalFromScaled (745348318122750841/1000000000000000000:ℚ) (6501169618473,6505285299107), powerIntervalFromScaled (155088593599295281/200000000000000000:ℚ) (6889341369979,6893115235046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66151330351/41115955200:ℚ) (27799413059451,27931927657052), powerIntervalFromScaled (44199767813/27410636800:ℚ) (27933596473848,28067379300606)⟩,⟨powerIntervalFromScaled (1051498865906850841/1000000000000000000:ℚ) (10762309550542,10763473366694), powerIntervalFromScaled (217361191668695281/200000000000000000:ℚ) (11295073276887,11297098085187)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5311702564611,5327283562311), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (29027693156492,29171928471563), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29147966723904,29293363024793)⟩,⟨powerIntervalFromScaled (1167544115710994543/1000000000000000000:ℚ) (12543488771887,12547673401110), powerIntervalFromScaled (1202650915970682141/1000000000000000000:ℚ) (13099093640198,13104299567595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (313934871647/205579776000:ℚ) (24848330656432,24953749397136), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24959016828229,25065423312329)⟩,⟨powerIntervalFromScaled (749607865704994543/1000000000000000000:ℚ) (6555675580784,6559745273365), powerIntervalFromScaled (779856944724282141/1000000000000000000:ℚ) (6946872634400,6950593060999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44199767813/27410636800:ℚ) (27933596473848,28067379300606), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394)⟩,⟨powerIntervalFromScaled (1058134447446594543/1000000000000000000:ℚ) (10861813937098,10863135664563), powerIntervalFromScaled (1093632904330782141/1000000000000000000:ℚ) (11399023919081,11401221096161)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (193/256:ℚ) (5432571643218,5447939661890)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29147966723904,29293363024793), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29268506334116,29415068527251)⟩,⟨powerIntervalFromScaled (117274796465872659/100000000000000000:ℚ) (12625363627671,12629696515035), powerIntervalFromScaled (302006727760024853/250000000000000000:ℚ) (13184845322500,13190212009841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24959016828229,25065423312329), powerIntervalFromScaled (105078058507/68526592000:ℚ) (25069966178597,25177365066347)⟩,⟨powerIntervalFromScaled (75385297509122659/100000000000000000:ℚ) (6610140305466,6614163380049), powerIntervalFromScaled (196064141237424853/250000000000000000:ℚ) (7004367693318,7008034016133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394), powerIntervalFromScaled (133192588913/82231910400:ℚ) (28203000396041,28339338606281)⟩,⟨powerIntervalFromScaled (106476384701002659/100000000000000000:ℚ) (10961514524770,10962995822744), powerIntervalFromScaled (275113479735774853/250000000000000000:ℚ) (11503184711059,11505556007238)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5432571643218,5447939661890), powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598)⟩ ![
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29268506334116,29415068527251), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29389312063741,29537045062165)⟩,⟨powerIntervalFromScaled (588968819114313069/500000000000000000:ℚ) (12707183137648,12711664965069), powerIntervalFromScaled (606694417291224679/500000000000000000:ℚ) (13270548714574,13276076893073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105078058507/68526592000:ℚ) (25069966178597,25177365066347), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25181178788987,25289574747613)⟩,⟨powerIntervalFromScaled (379041811338363069/500000000000000000:ℚ) (6664561596697,6668537432245), powerIntervalFromScaled (394320901563624679/500000000000000000:ℚ) (7061824286140,7065435849081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (133192588913/82231910400:ℚ) (28203000396041,28339338606281), powerIntervalFromScaled (889928211/548212736:ℚ) (28338221135384,28475846519895)⟩,⟨powerIntervalFromScaled (535693522210563069/500000000000000000:ℚ) (11061409235368,11063051755356), powerIntervalFromScaled (553634490177724679/500000000000000000:ℚ) (11607553534739,11610100692522)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598), powerIntervalFromScaled (195/256:ℚ) (5554902434637,5570042244912)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29389312063741,29537045062165), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29510383989264,29659292712627)⟩,⟨powerIntervalFromScaled (73944569528601167/62500000000000000:ℚ) (12788945155695,12793576594544), powerIntervalFromScaled (304684165167368549/250000000000000000:ℚ) (13356201599301,13361891989282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25181178788987,25289574747613), powerIntervalFromScaled (3723923287/2418585600:ℚ) (25292654740711,25402052444396)⟩,⟨powerIntervalFromScaled (47643736561388667/62500000000000000:ℚ) (6718937274536,6722865258891), powerIntervalFromScaled (198253158461593549/250000000000000000:ℚ) (7119240168050,7122796324230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (28338221135384,28475846519895), powerIntervalFromScaled (133785874387/82231910400:ℚ) (28473787880891,28612706774631)⟩,⟨powerIntervalFromScaled (67375251226369917/62500000000000000:ℚ) (11161496004334,11163301390154), powerIntervalFromScaled (278519516717468549/250000000000000000:ℚ) (11712128285537,11714853039615)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5554902434637,5570042244912), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29510383989264,29659292712627), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29631722187049,29781811561595)⟩,⟨powerIntervalFromScaled (237654872701526679/200000000000000000:ℚ) (12870647547473,12875429258603), powerIntervalFromScaled (1224070363507920147/1000000000000000000:ℚ) (13441801771352,13447655082271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3723923287/2418585600:ℚ) (25292654740711,25402052444396), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25404394114935,25514798244813)⟩,⟨powerIntervalFromScaled (153300287730466679/200000000000000000:ℚ) (6773265174722,6777144704583), powerIntervalFromScaled (797369031829720147/1000000000000000000:ℚ) (7176613109808,7180113221520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (133785874387/82231910400:ℚ) (28473787880891,28612706774631), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28609700747788,28749919495648)⟩,⟨powerIntervalFromScaled (216922950534066679/200000000000000000:ℚ) (11261772780532,11263742668318), powerIntervalFromScaled (1120881156913220147/1000000000000000000:ℚ) (11816906872161,11819810949418)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (197/256:ℚ) (5678697351988,5693593549992)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29631722187049,29781811561595), powerIntervalFromScaled (341373239077/205579776000:ℚ) (29753326733331,29904601691897)⟩,⟨powerIntervalFromScaled (149177670958231519/125000000000000000:ℚ) (12952288190347,12957220824117), powerIntervalFromScaled (307347479359758821/250000000000000000:ℚ) (13527347037092,13533363967565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25404394114935,25514798244813), powerIntervalFromScaled (317832783269/205579776000:ℚ) (25516396992687,25627812236828)⟩,⟨powerIntervalFromScaled (96336070056806519/125000000000000000:ℚ) (6827543148486,6831373629383), powerIntervalFromScaled (200427742983033821/250000000000000000:ℚ) (7233940897573,7237384336266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28609700747788,28749919495648), powerIntervalFromScaled (44793053287/27410636800:ℚ) (28745959851084,28887484807874)⟩,⟨powerIntervalFromScaled (136402402967469019/125000000000000000:ℚ) (11362237526062,11364373544273), powerIntervalFromScaled (281919557259183821/250000000000000000:ℚ) (11921887216434,11924972335949)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5678697351988,5693593549992), powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546)⟩ ![
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (29753326733331,29904601691897), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29875197704228,30027663186225)⟩,⟨powerIntervalFromScaled (599277050671052563/500000000000000000:ℚ) (13033864973257,13038949169561), powerIntervalFromScaled (308673824234041307/250000000000000000:ℚ) (13612835214457,13619016452286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (317832783269/205579776000:ℚ) (25516396992687,25627812236828), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25628663454852,25741094508257)⟩,⟨powerIntervalFromScaled (387430563638852563/500000000000000000:ℚ) (6881769062365,6885549908633), powerIntervalFromScaled (201509607284841307/250000000000000000:ℚ) (7291221332720,7294607478972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44793053287/27410636800:ℚ) (28745959851084,28887484807874), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28882565305574,29025402836005)⟩,⟨powerIntervalFromScaled (548908706558702563/500000000000000000:ℚ) (11462888216069,11465191985495), powerIntervalFromScaled (283617315478541307/250000000000000000:ℚ) (12027067253101,12030335126156)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546), powerIntervalFromScaled (199/256:ℚ) (5803958787689,5818595796310)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29875197704228,30027663186225), powerIntervalFromScaled (342672542951/205579776000:ℚ) (29997335175730,30150996127141)⟩,⟨powerIntervalFromScaled (120367254106871761/100000000000000000:ℚ) (13115375796632,13120612184925), powerIntervalFromScaled (309996619151112749/250000000000000000:ℚ) (13698264132876,13704610355074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25628663454852,25741094508257), powerIntervalFromScaled (106377362381/68526592000:ℚ) (25741193582175,25854645146761)⟩,⟨powerIntervalFromScaled (77901911613111761/100000000000000000:ℚ) (6935940798011,6939671432766), powerIntervalFromScaled (202587844641612749/250000000000000000:ℚ) (7348452231654,7351780475149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28882565305574,29025402836005), powerIntervalFromScaled (26994489067/16446382080:ℚ) (29019517225836,29163673704504)⟩,⟨powerIntervalFromScaled (110440930120331761/100000000000000000:ℚ) (11563722838560,11566195972325), powerIntervalFromScaled (285313558585187749/250000000000000000:ℚ) (12132444929653,12135897259732)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5803958787689,5818595796310), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (29997335175730,30150996127141), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30119739223706,30274600597075)⟩,⟨powerIntervalFromScaled (75548541468663789/62500000000000000:ℚ) (13196818572279,13202207771604), powerIntervalFromScaled (1245263431178599159/1000000000000000000:ℚ) (13783631633150,13790143505965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106377362381/68526592000:ℚ) (25741193582175,25854645146761), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25853987455261,25968464239853)⟩,⟨powerIntervalFromScaled (48947656508945039/62500000000000000:ℚ) (6990056252024,6993736107138), powerIntervalFromScaled (814649795456399159/1000000000000000000:ℚ) (7405631425637,7408901165142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26994489067/16446382080:ℚ) (29019517225836,29163673704504), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605)⟩,⟨powerIntervalFromScaled (69437179281826289/62500000000000000:ℚ) (11664739394223,11667383497793), powerIntervalFromScaled (1148033125231599159/1000000000000000000:ℚ) (12238018206141,12241656688939)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (201/256:ℚ) (5930689113841,5945051183980)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30119739223706,30274600597075), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30242409923904,30398476678325)⟩,⟨powerIntervalFromScaled (60693322270217969/50000000000000000:ℚ) (13278191223288,13283733842305), powerIntervalFromScaled (250105227104508707/200000000000000000:ℚ) (13868935567370,13875613746315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25853987455261,25968464239853), powerIntervalFromScaled (320431391017/205579776000:ℚ) (25967045154576,26082551874899)⟩,⟨powerIntervalFromScaled (39364563427992969/50000000000000000:ℚ) (7044113335770,7047741851843), powerIntervalFromScaled (163786731035988707/200000000000000000:ℚ) (7462756760630,7465967403970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605), powerIntervalFromScaled (135565730809/82231910400:ℚ) (29294460920918,29441274459315)⟩,⟨powerIntervalFromScaled (55878704782857969/50000000000000000:ℚ) (11765935896247,11768752567436), powerIntervalFromScaled (230961182724308707/200000000000000000:ℚ) (12343785055022,12347611378449)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5930689113841,5945051183980), powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230)⟩ ![
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30242409923904,30398476678325), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30365347351948,30522624453058)⟩,⟨powerIntervalFromScaled (121894186367719113/100000000000000000:ℚ) (13359491683935,13365188320945), powerIntervalFromScaled (1255774564627064271/1000000000000000000:ℚ) (13954173798807,13961018928680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320431391017/205579776000:ℚ) (25967045154576,26082551874899), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26080366760448,26196908139111)⟩,⟨powerIntervalFromScaled (79140538674439113/100000000000000000:ℚ) (7098109975214,7101686601549), powerIntervalFromScaled (823202933232364271/1000000000000000000:ℚ) (7519826097101,7522977061131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135565730809/82231910400:ℚ) (29294460920918,29441274459315), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29432452923828,29580604593409)⟩,⟨powerIntervalFromScaled (112414696337859113/100000000000000000:ℚ) (11867310370155,11870301199131), powerIntervalFromScaled (1161572578662164271/1000000000000000000:ℚ) (12449743460963,12453759305147)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230), powerIntervalFromScaled (203/256:ℚ) (6058890682602,6072961894399)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30365347351948,30522624453058), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30488551583342,30647044003313)⟩,⟨powerIntervalFromScaled (1224002895325319169/1000000000000000000:ℚ) (13440717899582,13446569142555), powerIntervalFromScaled (630504346804987537/500000000000000000:ℚ) (14039344201834,14046356916750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26080366760448,26196908139111), powerIntervalFromScaled (321730694891/205579776000:ℚ) (26193952353065,26311533119556)⟩,⟨powerIntervalFromScaled (795504836175319169/1000000000000000000:ℚ) (7152044110751,7155568305328), powerIntervalFromScaled (413728802617137537/500000000000000000:ℚ) (7576837309889,7579928020473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29432452923828,29580604593409), powerIntervalFromScaled (2669784633/1612390400:ℚ) (29570791848688,29720288063437)⟩,⟨powerIntervalFromScaled (1130713452513319169/1000000000000000000:ℚ) (11968860853631,11972027422923), powerIntervalFromScaled (584166549811187537/500000000000000000:ℚ) (12555891420699,12560098457992)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6058890682602,6072961894399), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30488551583342,30647044003313), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30612022693470,30771735410998)⟩,⟨powerIntervalFromScaled (307262379368375863/250000000000000000:ℚ) (13521867826587,13527874253192), powerIntervalFromScaled (633114248856727531/500000000000000000:ℚ) (14124444661813,14131625585227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321730694891/205579776000:ℚ) (26193952353065,26311533119556), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26307802012478,26426426903153)⟩,⟨powerIntervalFromScaled (199897398611450863/250000000000000000:ℚ) (7205913697045,7209384926496), powerIntervalFromScaled (415848823464477531/500000000000000000:ℚ) (7633788288024,7636818180006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1612390400:ℚ) (29570791848688,29720288063437), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29709477809015,29860324992723)⟩,⟨powerIntervalFromScaled (284318386002025863/250000000000000000:ℚ) (12070585396355,12073929280858), powerIntervalFromScaled (587543727942977531/500000000000000000:ℚ) (12662226942854,12666626837839)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (205/256:ℚ) (6188565826552,6202330090589)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30612022693470,30771735410998), powerIntervalFromScaled (346570454573/205579776000:ℚ) (30735760757593,30896698757891)⟩,⟨powerIntervalFromScaled (1234081707361369059/1000000000000000000:ℚ) (13602939432212,13609101609841), powerIntervalFromScaled (1271433952303810457/1000000000000000000:ℚ) (14209473075022,14216822819754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26307802012478,26426426903153), powerIntervalFromScaled (21535333251/13705318400:ℚ) (26421915818600,26541589576673)⟩,⟨powerIntervalFromScaled (803659639262169059/1000000000000000000:ℚ) (7259716702865,7263134442447), powerIntervalFromScaled (835923034182010457/1000000000000000000:ℚ) (7690676934581,7693645451762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29709477809015,29860324992723), powerIntervalFromScaled (136752301757/82231910400:ℚ) (29848510918115,30000715504364)⟩,⟨powerIntervalFromScaled (1143827218915869059/1000000000000000000:ℚ) (12172482059843,12176004826826), powerIntervalFromScaled (1181835626951110457/1000000000000000000:ℚ) (12768748047793,12773342457286)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6188565826552,6202330090589), powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853)⟩ ![
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (30735760757593,30896698757891), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30859765850856,31021934125641)⟩,⟨powerIntervalFromScaled (1239099442342204043/1000000000000000000:ℚ) (13683930694521,13690249180317), powerIntervalFromScaled (159578129108707189/125000000000000000:ℚ) (14294427348548,14301946516812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21535333251/13705318400:ℚ) (26421915818600,26541589576673), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26536293851209,26657021226739)⟩,⟨powerIntervalFromScaled (807714948442904043/1000000000000000000:ℚ) (7313451110933,7316814844498), powerIntervalFromScaled (105016717872432189/125000000000000000:ℚ) (7747501166520,7750407761632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136752301757/82231910400:ℚ) (29848510918115,30000715504364), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29987891289082,30141459721233)⟩,⟨powerIntervalFromScaled (1150374458394404043/1000000000000000000:ℚ) (12274548917283,12278252126397), powerIntervalFromScaled (148572199053607189/125000000000000000:ℚ) (12875452767457,12880243340516)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853), powerIntervalFromScaled (207/256:ℚ) (6319716859045,6333157917537)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30859765850856,31021934125641), powerIntervalFromScaled (115956586149/68526592000:ℚ) (30984038048279,31147441595769)⟩,⟨powerIntervalFromScaled (1244102699882870047/1000000000000000000:ℚ) (13764839602311,13771314943198), powerIntervalFromScaled (1281801715021345897/1000000000000000000:ℚ) (14379305400215,14386994583645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26536293851209,26657021226739), powerIntervalFromScaled (324329302639/205579776000:ℚ) (26650936189945,26772721939830)⟩,⟨powerIntervalFromScaled (811755499918170047/1000000000000000000:ℚ) (7367114917773,7370424137747), powerIntervalFromScaled (844329749427445897/1000000000000000000:ℚ) (7804258914547,7807103049224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29987891289082,30141459721233), powerIntervalFromScaled (137345587231/82231910400:ℚ) (30127619034807,30282557765980)⟩,⟨powerIntervalFromScaled (1156915243705470047/1000000000000000000:ℚ) (12376784053387,12380669256667), powerIntervalFromScaled (1195313332042445897/1000000000000000000:ℚ) (12982339145220,12987327523147)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6319716859045,6333157917537), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (30984038048279,31147441595769), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31108577424767,31273221249669)⟩,⟨powerIntervalFromScaled (624545728780549/500000000000000:ℚ) (13845664155001,13852296887708), powerIntervalFromScaled (257392794897850879/200000000000000000:ℚ) (14464105158484,14471964938159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324329302639/205579776000:ℚ) (26650936189945,26772721939830), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26765842914314,26888691802279)⟩,⟨powerIntervalFromScaled (407890635863849/500000000000000:ℚ) (7420706133556,7423960340909), powerIntervalFromScaled (169702205950050879/200000000000000000:ℚ) (7860948122955,7863729267713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137345587231/82231910400:ℚ) (30127619034807,30282557765980), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031)⟩,⟨powerIntervalFromScaled (581724778106949/500000000000000:ℚ) (12479185564237,12483254306115), powerIntervalFromScaled (240408565125090879/200000000000000000:ℚ) (13089405235729,13094593052079)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (209/256:ℚ) (6452346074553,6465447502511)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31108577424767,31273221249669), powerIntervalFromScaled (349169062321/205579776000:ℚ) (31233384055105,31399273168607)⟩,⟨powerIntervalFromScaled (1254065693066037041/1000000000000000000:ℚ) (13926402362564,13933193013654), powerIntervalFromScaled (646055893561619913/500000000000000000:ℚ) (14548824562378,14556855508850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26765842914314,26888691802279), powerIntervalFromScaled (325628606513/205579776000:ℚ) (26881014103684,27004930900272)⟩,⟨powerIntervalFromScaled (819792242020737041/1000000000000000000:ℚ) (7474222781961,7477421486179), powerIntervalFromScaled (426338780144869913/500000000000000000:ℚ) (7917566749490,7920284383695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031), powerIntervalFromScaled (9195924847/5482127360:ℚ) (30408117101040,30565815828591)⟩,⟨powerIntervalFromScaled (1169977377386137041/1000000000000000000:ℚ) (12581751557130,12586005374437), powerIntervalFromScaled (604383026560819913/500000000000000000:ℚ) (13196649104772,13202037985354)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6452346074553,6465447502511), powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264)⟩ ![
    ⟨⟨powerIntervalFromScaled (349169062321/205579776000:ℚ) (31233384055105,31399273168607), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31358458013960,31525597433719)⟩,⟨powerIntervalFromScaled (157378173024507873/125000000000000000:ℚ) (14007052245428,14014001331329), powerIntervalFromScaled (1297245128890632743/1000000000000000000:ℚ) (14633461561385,14641664234704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325628606513/205579776000:ℚ) (26881014103684,27004930900272), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26996449837291,27121439319853)⟩,⟨powerIntervalFromScaled (102973548631745373/125000000000000000:ℚ) (7527662900020,7530805619080), powerIntervalFromScaled (856829317504032743/1000000000000000000:ℚ) (7974112765207,7976766377053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5482127360:ℚ) (30408117101040,30565815828591), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30548887646291,30707976090643)⟩,⟨powerIntervalFromScaled (147062336098695373/125000000000000000:ℚ) (12684480150438,12688920572415), powerIntervalFromScaled (1215482994583032743/1000000000000000000:ℚ) (13304068829117,13309660392006)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264), powerIntervalFromScaled (211/256:ℚ) (6586455749002,6599200955382)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31358458013960,31525597433719), powerIntervalFromScaled (70093673239/41115955200:ℚ) (31483799375879,31652194126019)⟩,⟨powerIntervalFromScaled (631985254429263621/500000000000000000:ℚ) (14087611834407,14094719861433), powerIntervalFromScaled (16279549698451691/12500000000000000:ℚ) (14718014115391,14726389065134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26996449837291,27121439319853), powerIntervalFromScaled (108975970129/68526592000:ℚ) (27112150194235,27238217146919)⟩,⟨powerIntervalFromScaled (413884845595813621/500000000000000000:ℚ) (7581024537994,7584110798337), powerIntervalFromScaled (10762078474576691/12500000000000000:ℚ) (8030584154329,8033173240810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30548887646291,30707976090643), powerIntervalFromScaled (138532158179/82231910400:ℚ) (30690006015783,30850490668952)⟩,⟨powerIntervalFromScaled (591506736045813621/500000000000000000:ℚ) (12787369473469,12791998021772), powerIntervalFromScaled (15277420377117941/12500000000000000:ℚ) (13411662496390,13417458351929)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6586455749002,6599200955382), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (70093673239/41115955200:ℚ) (31483799375879,31652194126019), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31609408215293,31779063326391)⟩,⟨powerIntervalFromScaled (1268901045067978061/1000000000000000000:ℚ) (14168079170600,14175346634986), powerIntervalFromScaled (653734152139946731/500000000000000000:ℚ) (14802480194586,14811027959880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108975970129/68526592000:ℚ) (27112150194235,27238217146919), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27228115253484,27355264467226)⟩,⟨powerIntervalFromScaled (831736126903578061/1000000000000000000:ℚ) (7634305759221,7637335095724), powerIntervalFromScaled (432544209181696731/500000000000000000:ℚ) (8086978914121,8089502981003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138532158179/82231910400:ℚ) (30690006015783,30850490668952), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30831472321376,30993359685061)⟩,⟨powerIntervalFromScaled (1189521709058378061/1000000000000000000:ℚ) (12890417666315,12895235855022), powerIntervalFromScaled (614448970073446731/500000000000000000:ℚ) (13519428204922,13525429955727)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (213/256:ℚ) (6722048140094,6734420368926)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31609408215293,31779063326391), powerIntervalFromScaled (117255890023/68526592000:ℚ) (31735284606517,31906205115594)⟩,⟨powerIntervalFromScaled (636908485472941953/500000000000000000:ℚ) (14248452305329,14255879693252), powerIntervalFromScaled (328139522604245571/250000000000000000:ℚ) (14886857779390,14895578888944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27228115253484,27355264467226), powerIntervalFromScaled (328227214261/205579776000:ℚ) (27344345093870,27472581366386)⟩,⟨powerIntervalFromScaled (417843837382491953/500000000000000000:ℚ) (7687504639995,7690476595941), powerIntervalFromScaled (217298928874045571/250000000000000000:ℚ) (8143295054754,8145753616552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30831472321376,30993359685061), powerIntervalFromScaled (139125443653/82231910400:ℚ) (30973286674724,31136583260297)⟩,⟨powerIntervalFromScaled (598011690777091953/500000000000000000:ℚ) (12993622879729,12998632215348), powerIntervalFromScaled (308898976221820571/250000000000000000:ℚ) (13627364063626,13633573304595)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6722048140094,6734420368926), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (117255890023/68526592000:ℚ) (31735284606517,31906205115594), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31861428623746,32033619574264)⟩,⟨powerIntervalFromScaled (1278718264719280233/1000000000000000000:ℚ) (14328729300048,14336317087661), powerIntervalFromScaled (658816655358069857/500000000000000000:ℚ) (14971144860376,14980039832502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (328227214261/205579776000:ℚ) (27344345093870,27472581366386), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27460839794095,27590167929868)⟩,⟨powerIntervalFromScaled (839624313454580233/1000000000000000000:ℚ) (7740619269421,7743533396475), powerIntervalFromScaled (436644073138269857/500000000000000000:ℚ) (8199530599172,8201923179118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (139125443653/82231910400:ℚ) (30973286674724,31136583260297), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31115449187281,31280161515767)⟩,⟨powerIntervalFromScaled (1202518471539980233/1000000000000000000:ℚ) (13096983274976,13102185256455), powerIntervalFromScaled (621143752433219857/500000000000000000:ℚ) (13735468191854,13741886510173)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (215/256:ℚ) (6859125487627,6871107819126)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31861428623746,32033619574264), powerIntervalFromScaled (353066973943/205579776000:ℚ) (31987840341063,32161306782909)⟩,⟨powerIntervalFromScaled (641802452359790053/500000000000000000:ℚ) (14408908226264,14416656879719), powerIntervalFromScaled (1322693941718590079/1000000000000000000:ℚ) (15055339438185,15064408780831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27460839794095,27590167929868), powerIntervalFromScaled (65905303627/41115955200:ℚ) (27577599432728,27708024243000)⟩,⟨powerIntervalFromScaled (421773010877240053/500000000000000000:ℚ) (7793647749297,7796503607477), powerIntervalFromScaled (877365687727690079/1000000000000000000:ℚ) (8255683582972,8258009712995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31115449187281,31280161515767), powerIntervalFromScaled (46572909709/27410636800:ℚ) (31257959970296,31424094572362)⟩,⟨powerIntervalFromScaled (604503480536540053/500000000000000000:ℚ) (13200497023716,13205893142446), powerIntervalFromScaled (1248972720663890079/1000000000000000000:ℚ) (13843738719276,13850367694424)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6859125487627,6871107819126), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (353066973943/205579776000:ℚ) (31987840341063,32161306782909), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32114519832430,32289266821913)⟩,⟨powerIntervalFromScaled (1288476869382246507/1000000000000000000:ℚ) (14488987165469,14496897140950), powerIntervalFromScaled (1327739960077090837/1000000000000000000:ℚ) (15139439523457,15148683734229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65905303627/41115955200:ℚ) (27577599432728,27708024243000), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27694624088204,27826150390968)⟩,⟨powerIntervalFromScaled (847452778548746507/1000000000000000000:ℚ) (7846588193983,7849385351633), powerIntervalFromScaled (881428316982590837/1000000000000000000:ℚ) (8311752054278,8314011274969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46572909709/27410636800:ℚ) (31257959970296,31424094572362), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760)⟩,⟨powerIntervalFromScaled (1215488832305546507/1000000000000000000:ℚ) (13304162307859,13309754047685), powerIntervalFromScaled (1255651532961790837/1000000000000000000:ℚ) (13952173785755,13959014989509)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (217/256:ℚ) (6997690013800,7009265365462)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32114519832430,32289266821913), powerIntervalFromScaled (354366277817/205579776000:ℚ) (32241467171697,32417499771537)⟩,⟨powerIntervalFromScaled (646667068622607861/500000000000000000:ℚ) (14568964209057,14577035952803), powerIntervalFromScaled (53310853702205217/40000000000000000:ℚ) (15223443136757,15232862702948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27694624088204,27826150390968), powerIntervalFromScaled (110275274003/68526592000:ℚ) (27811913838830,27944546458817)⟩,⟨powerIntervalFromScaled (425672281411307861/500000000000000000:ℚ) (7899438730280,7902176764039), powerIntervalFromScaled (35419040451325217/40000000000000000:ℚ) (8367734073620,8369925934211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760), powerIntervalFromScaled (140312014601/82231910400:ℚ) (31544026791704,31713025571419)⟩,⟨powerIntervalFromScaled (610982033742157861/500000000000000000:ℚ) (13407977319461,13413766156687), powerIntervalFromScaled (50492956901733217/40000000000000000:ℚ) (14060771541211,14067826537656)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6997690013800,7009265365462), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (354366277817/205579776000:ℚ) (32241467171697,32417499771537), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32368682432598,32546005711918)⟩,⟨powerIntervalFromScaled (51927067477928743/40000000000000000:ℚ) (14648837458249,14657071406586), powerIntervalFromScaled (6688940330127939/5000000000000000:ℚ) (15307348308494,15316943707113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110275274003/68526592000:ℚ) (27811913838830,27944546458817), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27929468762780,28063212531452)⟩,⟨powerIntervalFromScaled (34208854146460743/40000000000000000:ℚ) (7952197497306,7954875992083), powerIntervalFromScaled (4447543739894939/5000000000000000:ℚ) (8423627713811,8425751772145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140312014601/82231910400:ℚ) (31544026791704,31713025571419), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31687583051595,31858023754588)⟩,⟨powerIntervalFromScaled (49137305957956743/40000000000000000:ℚ) (13511940260571,13517927663972), powerIntervalFromScaled (6344949351462939/5000000000000000:ℚ) (14169530145511,14176800491045)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (219/256:ℚ) (7137743923516,7148895051191)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32368682432598,32546005711918), powerIntervalFromScaled (118555193897/68526592000:ℚ) (32496165688752,32674784723068)⟩,⟨powerIntervalFromScaled (1303004497232042121/1000000000000000000:ℚ) (14728605024026,14737001603393), powerIntervalFromScaled (83924381716865191/62500000000000000:ℚ) (15391153078853,15400924776650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27929468762780,28063212531452), powerIntervalFromScaled (332125125883/205579776000:ℚ) (28047288938098,28182148693637)⟩,⟨powerIntervalFromScaled (859083130250242121/1000000000000000000:ℚ) (8004862646381,8007481195325), powerIntervalFromScaled (55845406532921441/62500000000000000:ℚ) (8479431059838,8481486882343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31687583051595,31858023754588), powerIntervalFromScaled (5636212003/3289276416:ℚ) (31831488024947,32003377220298)⟩,⟨powerIntervalFromScaled (1234894559131742121/1000000000000000000:ℚ) (13616049343135,13622236773959), powerIntervalFromScaled (79728084824552691/62500000000000000:ℚ) (14278447768340,14285935011680)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7137743923516,7148895051191), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (118555193897/68526592000:ℚ) (32496165688752,32674784723068), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32623917013663,32803836884879)⟩,⟨powerIntervalFromScaled (1307817546937163649/1000000000000000000:ℚ) (14808265027050,14816824654028), powerIntervalFromScaled (336944360994231049/250000000000000000:ℚ) (15474855497726,15484803951220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332125125883/205579776000:ℚ) (28047288938098,28182148693637), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28165374442698,28301355029998)⟩,⟨powerIntervalFromScaled (862929871871763649/1000000000000000000:ℚ) (8057432340905,8059990545379), powerIntervalFromScaled (224382314622206049/250000000000000000:ℚ) (8535142208742,8537129370401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3289276416:ℚ) (31831488024947,32003377220298), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31975741822013,32149086088370)⟩,⟨powerIntervalFromScaled (1241349780556663649/1000000000000000000:ℚ) (13720302788862,13726691700843), powerIntervalFromScaled (320575591081506049/250000000000000000:ℚ) (14387522589088,14395228271277)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (221/256:ℚ) (7279289404673,7289998903626)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32623917013663,32803836884879), powerIntervalFromScaled (4199586889/2418585600:ℚ) (32751936480722,32933162277118)⟩,⟨powerIntervalFromScaled (656307907501649803/500000000000000000:ℚ) (14887815597597,14896538678937), powerIntervalFromScaled (1352750052742443287/1000000000000000000:ℚ) (15558453624638,15568579280144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28165374442698,28301355029998), powerIntervalFromScaled (333424429757/205579776000:ℚ) (28283725354366,28420831625021)⟩,⟨powerIntervalFromScaled (433380778953399803/500000000000000000:ℚ) (8109904756253,8112402225803), powerIntervalFromScaled (901516987532743287/1000000000000000000:ℚ) (8590759269511,8592677353837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31975741822013,32149086088370), powerIntervalFromScaled (47166195183/27410636800:ℚ) (32120344552849,32295150478413)⟩,⟨powerIntervalFromScaled (623899147919149803/500000000000000000:ℚ) (13824698829113,13831290668478), powerIntervalFromScaled (1288948872871943287/1000000000000000000:ℚ) (14496752796740,14504678451154)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7279289404673,7289998903626), powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600)⟩ ![
    ⟨⟨powerIntervalFromScaled (4199586889/2418585600:ℚ) (32751936480722,32933162277118), powerIntervalFromScaled (59602422917/34263296000:ℚ) (32880224163205,33062760979432)⟩,⟨powerIntervalFromScaled (3293498201170349/2500000000000000:ℚ) (14967254875483,14976141808135), powerIntervalFromScaled (1357707911067630463/1000000000000000000:ℚ) (15641945528679,15652248822336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333424429757/205579776000:ℚ) (28283725354366,28420831625021), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28402341750757,28540578563053)⟩,⟨powerIntervalFromScaled (2176445419581349/2500000000000000:ℚ) (8162278079655,8164714431983), powerIntervalFromScaled (905489669429730463/1000000000000000000:ℚ) (8646280362961,8648128961968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47166195183/27410636800:ℚ) (32120344552849,32295150478413), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32265296327316,32441570509825)⟩,⟨powerIntervalFromScaled (3135600219202099/2500000000000000:ℚ) (13929235704780,13936031910255), powerIntervalFromScaled (1295588864106930463/1000000000000000000:ℚ) (14606136589753,14614283742108)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (32880224163205,33062760979432), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33137604466986,33322778632256)⟩,⟨powerIntervalFromScaled (262813224624697127/200000000000000000:ℚ) (14911886811882,14920659476599), powerIntervalFromScaled (1375665552449457311/1000000000000000000:ℚ) (15945538394070,15956493129897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28402341750757,28540578563053), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28640371307689,28780883804851)⟩,⟨powerIntervalFromScaled (173255576375737127/200000000000000000:ℚ) (8103275170379,8105780341009), powerIntervalFromScaled (921476069708957311/1000000000000000000:ℚ) (8870845594807,8872407843016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32265296327316,32441570509825), powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299)⟩,⟨powerIntervalFromScaled (250514667906917127/200000000000000000:ℚ) (13902163958262,13908907128007), powerIntervalFromScaled (1316935486553757311/1000000000000000000:ℚ) (14959546768856,14968417775485)⟩⟩])

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33137604466986,33322778632256), powerIntervalFromScaled (1440852581/822319104:ℚ) (33396058508963,33583890478093)⟩,⟨powerIntervalFromScaled (1323475423728253433/1000000000000000000:ℚ) (15068354399735,15077450758986), powerIntervalFromScaled (1385562031641772417/1000000000000000000:ℚ) (16113636206003,16124955319986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28640371307689,28780883804851), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28879463732180,29022271427424)⟩,⟨powerIntervalFromScaled (873752107798553433/1000000000000000000:ℚ) (8205913809200,8208298863794), powerIntervalFromScaled (929400126574872417/1000000000000000000:ℚ) (8982832427919,8984248746274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32848596051860,33030809429788)⟩,⟨powerIntervalFromScaled (1265339721590053433/1000000000000000000:ℚ) (14109943111620,14117095317877), powerIntervalFromScaled (1330253926811272417/1000000000000000000:ℚ) (15181394151078,15190725855376)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33396058508963,33583890478093), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33655586871296,33846097149757)⟩,⟨powerIntervalFromScaled (266565014282922979/200000000000000000:ℚ) (15224340983578,15233762427702), powerIntervalFromScaled (348849795440084033/250000000000000000:ℚ) (16281278065033,16292963145096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28879463732180,29022271427424), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29119619640881,29264742100623)⟩,⟨powerIntervalFromScaled (176233118747262979/200000000000000000:ℚ) (8308122560390,8310386129186), powerIntervalFromScaled (234315919211734033/250000000000000000:ℚ) (9094404050513,9095672942165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32848596051860,33030809429788), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33142343017974,33327565826966)⟩,⟨powerIntervalFromScaled (255615765140862979/200000000000000000:ℚ) (14318248003886,14325814811325), powerIntervalFromScaled (335886512370309033/250000000000000000:ℚ) (15403830806682,15413629233178)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33655586871296,33846097149757), powerIntervalFromScaled (181405876499/102789888000:ℚ) (33916190134367,34109399278147)⟩,⟨powerIntervalFromScaled (335528725877086089/250000000000000000:ℚ) (15379832183407,15389580026160), powerIntervalFromScaled (1405176825632461819/1000000000000000000:ℚ) (16448448915994,16460501469514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29119619640881,29264742100623), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29360839648424,29508296492130)⟩,⟨powerIntervalFromScaled (222129545116711089/250000000000000000:ℚ) (8409887528025,8412028304615), powerIntervalFromScaled (945066547030761819/1000000000000000000:ℚ) (9205545923214,9206665958480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33142343017974,33327565826966), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33437489212765,33625748109209)⟩,⟨powerIntervalFromScaled (322697629544036089/250000000000000000:ℚ) (14527065030516,14535051944494), powerIntervalFromScaled (1356811708738661819/1000000000000000000:ℚ) (15626842729478,15637113841477)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (33916190134367,34109399278147), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34177868876784,34373797492261)⟩,⟨powerIntervalFromScaled (675672379399384473/500000000000000000:ℚ) (15534813764202,15544889243218), powerIntervalFromScaled (1414894787674632123/1000000000000000000:ℚ) (16615133848895,16627555303149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29360839648424,29508296492130), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29603124367435,29752935267473)⟩,⟨powerIntervalFromScaled (447904855102234473/500000000000000000:ℚ) (8511194994148,8513211735012), powerIntervalFromScaled (952808565195832123/1000000000000000000:ℚ) (9316243683418,9317213499324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33437489212765,33625748109209), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621)⟩,⟨powerIntervalFromScaled (651737333319284473/500000000000000000:ℚ) (14736380727144,14744793193842), powerIntervalFromScaled (1370050760210632123/1000000000000000000:ℚ) (15850416052109,15861165751810)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34177868876784,34373797492261), powerIntervalFromScaled (60901726791/34263296000:ℚ) (34440623675398,34639292419206)⟩,⟨powerIntervalFromScaled (136051447751210403/100000000000000000:ℚ) (15689271633960,15699675911212), powerIntervalFromScaled (44517277933287311/31250000000000000:ℚ) (16781318097003,16794109799616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29603124367435,29752935267473), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29846474408549,29998659090045)⟩,⟨powerIntervalFromScaled (90304002657720403/100000000000000000:ℚ) (8612031415742,8613922939778), powerIntervalFromScaled (15007649389829593/15625000000000000:ℚ) (9426483142367,9427301442195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34031982748447,34226394090060)⟩,⟨powerIntervalFromScaled (131613114003430403/100000000000000000:ℚ) (14946181766453,14955025173010), powerIntervalFromScaled (43226970654706061/31250000000000000:ℚ) (16074537043014,16085771171627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (34440623675398,34639292419206), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34704455105313,34905884684213)⟩,⟨powerIntervalFromScaled (136962390128811849/100000000000000000:ℚ) (15843191841829,15853926004090), powerIntervalFromScaled (358537742929444749/250000000000000000:ℚ) (16946987034984,16960150254376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29846474408549,29998659090045), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30090890380425,30245468621114)⟩,⟨powerIntervalFromScaled (91020897460321849/100000000000000000:ℚ) (8712383421843,8714148609895), powerIntervalFromScaled (242027341351969749/250000000000000000:ℚ) (9536250282328,9536915835150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34031982748447,34226394090060), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158)⟩,⟨powerIntervalFromScaled (132875980859301849/100000000000000000:ℚ) (15156454955170,15165734629824), powerIntervalFromScaled (349112117353069749/250000000000000000:ℚ) (16299192103484,16310916441355)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34704455105313,34905884684213), powerIntervalFromScaled (10823793191/6046464000:ℚ) (34969363739897,35173574910649)⟩,⟨powerIntervalFromScaled (13786728731557617/10000000000000000:ℚ) (15996560576265,16007625635573), powerIntervalFromScaled (721844425127663199/500000000000000000:ℚ) (17112126177102,17125662102937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30090890380425,30245468621114), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30336372889758,30493364519843)⟩,⟨powerIntervalFromScaled (9173164006669617/10000000000000000:ℚ) (8812237810752,8813875605134), powerIntervalFromScaled (487833905587363199/500000000000000000:ℚ) (9645531253881,9646042894094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34632083548954,34832754862349)⟩,⟨powerIntervalFromScaled (13413605438083617/10000000000000000:ℚ) (15367187231160,15376908443388), powerIntervalFromScaled (704803422712663199/500000000000000000:ℚ) (16524367764841,16536588031575)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (10823793191/6046464000:ℚ) (34969363739897,35173574910649), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35235350150794,35442363720028)⟩,⟨powerIntervalFromScaled (1387661237509792653/1000000000000000000:ℚ) (16149364163258,16160761057384), powerIntervalFromScaled (145316635998456927/100000000000000000:ℚ) (17276721175461,17290630919104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30336372889758,30493364519843), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30582922541293,30742347443299)⟩,⟨powerIntervalFromScaled (924362152495892653/1000000000000000000:ℚ) (8911581547340,8913090951358), powerIntervalFromScaled (98316473231166927/100000000000000000:ℚ) (9754312373295,9754669000159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34632083548954,34832754862349), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894)⟩,⟨powerIntervalFromScaled (1353933218415492653/1000000000000000000:ℚ) (15578365660616,15588533621276), powerIntervalFromScaled (142273805017116927/100000000000000000:ℚ) (16750050685707,16762772540291)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35235350150794,35442363720028), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35770558579548,35983239564480)⟩,⟨powerIntervalFromScaled (275749810447202583/200000000000000000:ℚ) (15997853699739,16008921558246), powerIntervalFromScaled (1489682116117223361/1000000000000000000:ℚ) (17915524689318,17930906958465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30582922541293,30742347443299), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31079225680290,31243576982288)⟩,⟨powerIntervalFromScaled (182701258257182583/200000000000000000:ℚ) (8758663502573,8760369854461), powerIntervalFromScaled (1015715857898023361/1000000000000000000:ℚ) (10230751263945,10231094798310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894), powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345)⟩,⟨powerIntervalFromScaled (269727583703502583/200000000000000000:ℚ) (15489311358139,15499290406024), powerIntervalFromScaled (1466660911003723361/1000000000000000000:ℚ) (17511938214028,17526386177545)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35770558579548,35983239564480), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36310084930667,36528517153082)⟩,⟨powerIntervalFromScaled (1396083238974457883/1000000000000000000:ℚ) (16292955973424,16304666641800), powerIntervalFromScaled (1508553935099526617/1000000000000000000:ℚ) (18248530533799,18264693827508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31079225680290,31243576982288), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31579804596907,31749162453314)⟩,⟨powerIntervalFromScaled (926949949048657883/1000000000000000000:ℚ) (8948157645321,8949619368548), powerIntervalFromScaled (1030618465122726617/1000000000000000000:ℚ) (10451094405167,10451773142380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974)⟩,⟨powerIntervalFromScaled (1373303713635657883/1000000000000000000:ℚ) (15905503634400,15916371973040), powerIntervalFromScaled (1493072989688726617/1000000000000000000:ℚ) (17975215782999,17990737383439)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36310084930667,36528517153082), powerIntervalFromScaled (31425341301/17131648000:ℚ) (36853933716363,37078201392464)⟩,⟨powerIntervalFromScaled (353292934425114691/250000000000000000:ℚ) (16585540887167,16597896666599), powerIntervalFromScaled (763590935354372269/500000000000000000:ℚ) (18579129888136,18596077431685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31579804596907,31749162453314), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32084664060301,32259109039032)⟩,⟨powerIntervalFromScaled (235035926081114691/250000000000000000:ℚ) (9135376436242,9136590682791), powerIntervalFromScaled (522636317682772269/500000000000000000:ℚ) (10669207577686,10670224870948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925)⟩,⟨powerIntervalFromScaled (349463614202314691/250000000000000000:ℚ) (16323205694576,16334982702705), powerIntervalFromScaled (759687290377422269/500000000000000000:ℚ) (18440341370255,18456958612828)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (36853933716363,37078201392464), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (715006685818037231/500000000000000000:ℚ) (16875506271185,16888508898755), powerIntervalFromScaled (1545564627393016579/1000000000000000000:ℚ) (18907213402262,18924947808933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32084664060301,32259109039032), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (476543203014937231/500000000000000000:ℚ) (9320224139201,9321188517444), powerIntervalFromScaled (1059677100315216579/1000000000000000000:ℚ) (10884988393183,10886347091399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (711144596337887231/500000000000000000:ℚ) (16742320298054,16755024897054), powerIntervalFromScaled (1545564627393016579/1000000000000000000:ℚ) (18907213402262,18924947808933)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T8Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T8Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T8Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T8Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T8Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T8Pack4Fast.wy smallRowParametersB5T8Pack4Fast.wz smallRowParametersB5T8Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5750663273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4876231273129/8000000000000:ℚ)):ℝ)*|v|^p+(((79067/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5992953273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5589273273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-53189/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6113037273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4385853273129/8000000000000:ℚ)):ℝ)*|v|^p+(((3941/40000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB5T6Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB5T7Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB5T8Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
