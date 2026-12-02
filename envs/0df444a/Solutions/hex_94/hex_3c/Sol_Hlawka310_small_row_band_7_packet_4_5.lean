-- Prove2me | solution 1 for Hlawka310.small_row_band_7_packet_4_5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:30:26.067457+00:00
-- url     : https://prove2.me/submissions/b64ccd3b-5d44-44ad-972b-62ca6d2788df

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

def smallRowParametersB7T4Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(5453333273129/8000000000000:ℚ),(4517037273129/8000000000000:ℚ),(39337/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (559686231/4282912000:ℚ) (118393518739,120827523327)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534446875427958421/1000000000000000000:ℚ) (4004192340590,4009499025557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (409405642432,415451269785)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19589068013,20157456410), powerIntervalFromScaled (2414697937/12848736000:ℚ) (261411833607,265818510000)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527391294123858421/1000000000000000000:ℚ) (3927205502527,3932520632067)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (118393518739,120827523327), powerIntervalFromScaled (6508454567/25697472000:ℚ) (500980356825,507907730526)⟩,⟨powerIntervalFromScaled (29553095620922453/62500000000000000:ℚ) (3348310377939,3353615830357), powerIntervalFromScaled (711080787657855381/1000000000000000000:ℚ) (6076854348675,6081235964663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (409405642432,415451269785), powerIntervalFromScaled (296642737/856582400:ℚ) (990906708361,1001470412124)⟩,⟨powerIntervalFromScaled (26468328860934953/62500000000000000:ℚ) (2850272407165,2855454053979), powerIntervalFromScaled (681979575288555381/1000000000000000000:ℚ) (5717001575833,5721629106557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/12848736000:ℚ) (261411833607,265818510000), powerIntervalFromScaled (1595946611/5139494400:ℚ) (781220365736,790410274212)⟩,⟨powerIntervalFromScaled (27787454722884953/62500000000000000:ℚ) (3060147559592,3065395575936), powerIntervalFromScaled (696778956171055381/1000000000000000000:ℚ) (5899138410935,5903645442611)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (500980356825,507907730526), powerIntervalFromScaled (1077816421/3426329600:ℚ) (803563374898,812910957361)⟩,⟨powerIntervalFromScaled (639722132996418643/1000000000000000000:ℚ) (5206986852052,5211906251067), powerIntervalFromScaled (47242980325645873/62500000000000000:ℚ) (6644262701130,6648194612454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (990906708361,1001470412124), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1386681654459,1399305871155)⟩,⟨powerIntervalFromScaled (581082641617018643/1000000000000000000:ℚ) (4524720676252,4529916021762), powerIntervalFromScaled (44180940628545873/62500000000000000:ℚ) (6024669870974,6029089103390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/5139494400:ℚ) (781220365736,790410274212), powerIntervalFromScaled (19109803291/51394944000:ℚ) (1156996609691,1168500030762)⟩,⟨powerIntervalFromScaled (604163225656318643/1000000000000000000:ℚ) (4789649439596,4794754167081), powerIntervalFromScaled (45491480269952123/62500000000000000:ℚ) (6287509388816,6291732625925)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (803563374898,812910957361), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1184597014881,1196245480246)⟩,⟨powerIntervalFromScaled (171126216663530219/250000000000000000:ℚ) (5747952819310,5752560457732), powerIntervalFromScaled (31939193081545299/40000000000000000:ℚ) (7198206367970,7201631535756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1386681654459,1399305871155), powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182)⟩,⟨powerIntervalFromScaled (154291656065130219/250000000000000000:ℚ) (4940986766672,4946030137992), powerIntervalFromScaled (29606719963301299/40000000000000000:ℚ) (6443381637311,6447481094108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/51394944000:ℚ) (1156996609691,1168500030762), powerIntervalFromScaled (927505853/2141456000:ℚ) (1613631478564,1627190059294)⟩,⟨powerIntervalFromScaled (160352602187330219/250000000000000000:ℚ) (5227073242358,5231982468888), powerIntervalFromScaled (30525460142373299/40000000000000000:ℚ) (6737547998245,6741399102521)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1184597014881,1196245480246), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1405348560675,1418055735204)⟩,⟨powerIntervalFromScaled (367649837849120029/500000000000000000:ℚ) (6381565332747,6385714538530), powerIntervalFromScaled (793037252108637229/1000000000000000000:ℚ) (7126644637270,7130138840274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182), powerIntervalFromScaled (296642737/604646400:ℚ) (2117367783169,2132499697833)⟩,⟨powerIntervalFromScaled (331927639717670029/500000000000000000:ℚ) (5496415994201,5501178197989), powerIntervalFromScaled (725973331651937229/1000000000000000000:ℚ) (6263669135267,6267910815024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1613631478564,1627190059294), powerIntervalFromScaled (381364945/822319104:ℚ) (1872987379904,1887434317766)⟩,⟨powerIntervalFromScaled (344180908721020029/500000000000000000:ℚ) (5795327161626,5799903886319), powerIntervalFromScaled (750133805740337229/1000000000000000000:ℚ) (6570508566221,6574503026863)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1405348560675,1418055735204), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1646647415108,1660329146624)⟩,⟨powerIntervalFromScaled (743819753742751899/1000000000000000000:ℚ) (6489873576097,6493935051337), powerIntervalFromScaled (25035978460702361/31250000000000000:ℚ) (7233414815104,7236805639360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2117367783169,2132499697833), powerIntervalFromScaled (889928211/1713164800:ℚ) (2398345315515,2414104996907)⟩,⟨powerIntervalFromScaled (668442168714451899/1000000000000000000:ℚ) (5551982613887,5556712079376), powerIntervalFromScaled (22810918390408611/31250000000000000:ℚ) (6313846451513,6318049162526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381364945/822319104:ℚ) (1872987379904,1887434317766), powerIntervalFromScaled (25410477653/51394944000:ℚ) (2153384094207,2168605608059)⟩,⟨powerIntervalFromScaled (692992107599251899/1000000000000000000:ℚ) (5852362063581,5856900828063), powerIntervalFromScaled (2946825893826467/3906250000000000:ℚ) (6625007156272,6628955512529)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1646647415108,1660329146624), powerIntervalFromScaled (31007339963/68526592000:ℚ) (1775087321280,1789219687532)⟩,⟨powerIntervalFromScaled (761220170944736277/1000000000000000000:ℚ) (6712846767409,6716719451608), powerIntervalFromScaled (395599330190291929/500000000000000000:ℚ) (7102520922344,7106038163761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2398345315515,2414104996907), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2545962602841,2561990231711)⟩,⟨powerIntervalFromScaled (683943116526836277/1000000000000000000:ℚ) (5741063168356,5745675255642), powerIntervalFromScaled (358014435169941929/500000000000000000:ℚ) (6138725936279,6143062113866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25410477653/51394944000:ℚ) (2153384094207,2168605608059), powerIntervalFromScaled (104792247793/205579776000:ℚ) (2301549465339,2317110928799)⟩,⟨powerIntervalFromScaled (708431046818036277/1000000000000000000:ℚ) (6043802975231,6048208491417), powerIntervalFromScaled (370262496235341929/500000000000000000:ℚ) (6447922010064,6452017778922)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (31007339963/68526592000:ℚ) (1775087321280,1789219687532), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1908764372973,1923320327159)⟩,⟨powerIntervalFromScaled (381021004264485021/500000000000000000:ℚ) (6723436621465,6727300070035), powerIntervalFromScaled (791925595816625311/1000000000000000000:ℚ) (7112055781055,7115563930712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2545962602841,2561990231711), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2698363802037,2714626804079)⟩,⟨powerIntervalFromScaled (341455680418485021/500000000000000000:ℚ) (5728415871285,5733036094199), powerIntervalFromScaled (714838067660525311/1000000000000000000:ℚ) (6123817896540,6128165105373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104792247793/205579776000:ℚ) (2301549465339,2317110928799), powerIntervalFromScaled (1058260637/2015488000:ℚ) (2455065525990,2470932966866)⟩,⟨powerIntervalFromScaled (353640372279135021/500000000000000000:ℚ) (6029472465036,6033888262795), powerIntervalFromScaled (739279381410725311/1000000000000000000:ℚ) (6432084254518,6436192867586)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1908764372973,1923320327159), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2047710066131,2062660653176)⟩,⟨powerIntervalFromScaled (190434069235281503/250000000000000000:ℚ) (6719496477499,6723363365168), powerIntervalFromScaled (791526613325329533/1000000000000000000:ℚ) (7106822022096,7110335164581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2698363802037,2714626804079), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2855571934690,2872036305714)⟩,⟨powerIntervalFromScaled (170199677921831503/250000000000000000:ℚ) (5702546417601,5707183155693), powerIntervalFromScaled (712566670418929533/1000000000000000000:ℚ) (6095413278478,6099781360033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1058260637/2015488000:ℚ) (2455065525990,2470932966866), powerIntervalFromScaled (22218584431/41115955200:ℚ) (2613960883201,2630098564541)⟩,⟨powerIntervalFromScaled (176248121451156503/250000000000000000:ℚ) (6000997179721,6005433261090), powerIntervalFromScaled (736896498023629533/1000000000000000000:ℚ) (6401820514481,6405953514109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2047710066131,2062660653176), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2191955061472,2207269459189)⟩,⟨powerIntervalFromScaled (760303957797055743/1000000000000000000:ℚ) (6701047039081,6704929985614), powerIntervalFromScaled (395001400310614671/500000000000000000:ℚ) (7086844193605,7090376342996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2855571934690,2872036305714), powerIntervalFromScaled (296642737/513949440:ℚ) (3017609530745,3034239861657)⟩,⟨powerIntervalFromScaled (677606917550255743/1000000000000000000:ℚ) (5663532936274,5668194259540), powerIntervalFromScaled (354608306882664671/500000000000000000:ℚ) (6053595763624,6057994225606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22218584431/41115955200:ℚ) (2613960883201,2630098564541), powerIntervalFromScaled (14280407417/25697472000:ℚ) (2778263467209,2794633921401)⟩,⟨powerIntervalFromScaled (701567511575855743/1000000000000000000:ℚ) (5958456059079,5962922079204), powerIntervalFromScaled (366688859457114671/500000000000000000:ℚ) (6357212794813,6361381361951)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2191955061472,2207269459189), powerIntervalFromScaled (105623368613/205579776000:ℚ) (2341529232124,2357174790273)⟩,⟨powerIntervalFromScaled (23679569778435009/31250000000000000:ℚ) (6668141288464,6672052694572), powerIntervalFromScaled (393677735176779009/500000000000000000:ℚ) (7052178791346,7055743728060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3017609530745,3034239861657), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3184498651223,3201258151952)⟩,⟨powerIntervalFromScaled (10520904636594067/15625000000000000:ℚ) (5611484728086,5616178245050), powerIntervalFromScaled (352395011713129009/500000000000000000:ℚ) (5998479769119,6002917634312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/25697472000:ℚ) (2778263467209,2794633921401), powerIntervalFromScaled (39131198839/68526592000:ℚ) (2948000565999,2964564627306)⟩,⟨powerIntervalFromScaled (5445369134426721/7812500000000000:ℚ) (5901962110810,5906467209696), powerIntervalFromScaled (364362314889929009/500000000000000000:ℚ) (6298376699592,6302591486429)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (105623368613/205579776000:ℚ) (2341529232124,2357174790273), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2496461707172,2512403984577)⟩,⟨powerIntervalFromScaled (47129030591988279/62500000000000000:ℚ) (6620864589106,6624816472696), powerIntervalFromScaled (195896541566842929/250000000000000000:ℚ) (7002914364275,7006525472296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3184498651223,3201258151952), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3356260909348,3373111431815)⟩,⟨powerIntervalFromScaled (41749609046750779/62500000000000000:ℚ) (5546542531733,5551275238013), powerIntervalFromScaled (174822306089367929/250000000000000000:ℚ) (5930210706569,5934696362234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39131198839/68526592000:ℚ) (2948000565999,2964564627306), powerIntervalFromScaled (60271966849/102789888000:ℚ) (3123198857196,3139915692836)⟩,⟨powerIntervalFromScaled (43207082415369529/62500000000000000:ℚ) (5831662750225,5836215384702), powerIntervalFromScaled (180734758219967929/250000000000000000:ℚ) (6225461756092,6229732718962)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2496461707172,2512403984577), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2822514602919,2838940006572)⟩,⟨powerIntervalFromScaled (366332348596170643/500000000000000000:ℚ) (6348185783053,6352361492830), powerIntervalFromScaled (788720937122079289/1000000000000000000:ℚ) (7070052166948,7073600229306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3356260909348,3373111431815), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3714489169283,3731401968377)⟩,⟨powerIntervalFromScaled (321709250505920643/500000000000000000:ℚ) (5250996414832,5255893380165), powerIntervalFromScaled (702741016904479289/1000000000000000000:ℚ) (5973021249471,5977477068479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/102789888000:ℚ) (3123198857196,3139915692836), powerIntervalFromScaled (2114076801/3426329600:ℚ) (3490082850362,3506976215526)⟩,⟨powerIntervalFromScaled (332930538148470643/500000000000000000:ℚ) (5520692978461,5525440978382), powerIntervalFromScaled (726047222119679289/1000000000000000000:ℚ) (6264600471009,6268841432752)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2822514602919,2838940006572), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3540127852834,3557031141543)⟩,⟨powerIntervalFromScaled (681618967910178597/1000000000000000000:ℚ) (5712586093412,5717216442238), powerIntervalFromScaled (395261266577985033/500000000000000000:ℚ) (7093656113103,7097181790770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3714489169283,3731401968377), powerIntervalFromScaled (296642737/428291200:ℚ) (4490328966938,4506851137293)⟩,⟨powerIntervalFromScaled (586636968335178597/1000000000000000000:ℚ) (4588040346460,4593216026433), powerIntervalFromScaled (350662538259785033/500000000000000000:ℚ) (5955448427500,5959916547690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2114076801/3426329600:ℚ) (3490082850362,3506976215526), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4290497692678,4307183925112)⟩,⟨powerIntervalFromScaled (606603689553278597/1000000000000000000:ℚ) (4817938927844,4823032705178), powerIntervalFromScaled (361882854205835033/500000000000000000:ℚ) (6235863805107,6240126829082)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3540127852834,3557031141543), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (84933450400098149/250000000000000000:ℚ) (2065730542747,2070450228915), powerIntervalFromScaled (386838607358412769/500000000000000000:ℚ) (6873926420199,6877656035079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4490328966938,4506851137293), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (339328551653212769/500000000000000000:ℚ) (5676360089136,5681013371854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4290497692678,4307183925112), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (349320115366212769/500000000000000000:ℚ) (5922172477993,5926663686136)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12576506419477,12589799644435)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113037441471776851/250000000000000000:ℚ) (3136362352307,3141629235221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (296642737/256974720:ℚ) (13654789203742,13674404837994)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14024861822245,14046739977334)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12576506419477,12589799644435), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (380824135911035033/500000000000000000:ℚ) (6718362438491,6722230315371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13654789203742,13674404837994), powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (426101261988535033/500000000000000000:ℚ) (7916530645290,7919207500893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14024861822245,14046739977334), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21202424943239,21275982051782)⟩,⟨powerIntervalFromScaled (12105715721570029/500000000000000000:ℚ) (43584236018,43928406710), powerIntervalFromScaled (472496099313035033/500000000000000000:ℚ) (9206717634715,9207818836278)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742), powerIntervalFromScaled (24291105191/17131648000:ℚ) (21334204165061,21408829735273)⟩,⟨powerIntervalFromScaled (121770735675780219/250000000000000000:ℚ) (3496561196850,3501882007312), powerIntervalFromScaled (30573565522229299/40000000000000000:ℚ) (6753064379932,6756901861530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292), powerIntervalFromScaled (296642737/205579776:ℚ) (22160508843423,22241919349042)⟩,⟨powerIntervalFromScaled (144234464793505219/250000000000000000:ℚ) (4477651146064,4482860280578), powerIntervalFromScaled (33905923977305299/40000000000000000:ℚ) (7854801610904,7857546600333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21202424943239,21275982051782), powerIntervalFromScaled (75815872549/51394944000:ℚ) (23247820117644,23338376084761)⟩,⟨powerIntervalFromScaled (167247977250655219/250000000000000000:ℚ) (5558654116030,5563379596618), powerIntervalFromScaled (38291750920181299/40000000000000000:ℚ) (9382321673639,9383187335422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (24291105191/17131648000:ℚ) (21334204165061,21408829735273), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23386298452949,23478036374961)⟩,⟨powerIntervalFromScaled (599053645238618643/1000000000000000000:ℚ) (4730590480674,4735717287734), powerIntervalFromScaled (56150584899308373/62500000000000000:ℚ) (8551333364705,8553270124219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22160508843423,22241919349042), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24129152853269,24227295772042)⟩,⟨powerIntervalFromScaled (681684113074818643/1000000000000000000:ℚ) (5713383688313,5718013528454), powerIntervalFromScaled (60833456131064623/62500000000000000:ℚ) (9612878982166,9613428196589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75815872549/51394944000:ℚ) (23247820117644,23338376084761), powerIntervalFromScaled (2632206991/1713164800:ℚ) (25395124356585,25504425942486)⟩,⟨powerIntervalFromScaled (790415240496918643/1000000000000000000:ℚ) (7092249703471,7095776718085), powerIntervalFromScaled (68815519696339623/62500000000000000:ℚ) (11507569690653,11509911598451)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23386298452949,23478036374961), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25540349242228,25650949928122)⟩,⟨powerIntervalFromScaled (71082298769999933/100000000000000000:ℚ) (6073636200996,6078020155546), powerIntervalFromScaled (1032635132343955381/1000000000000000000:ℚ) (10479596363609,10480307800430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24129152853269,24227295772042), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26188418816258,26304863262182)⟩,⟨powerIntervalFromScaled (78510842773199933/100000000000000000:ℚ) (7022797053593,7026389587383), powerIntervalFromScaled (1098026465749955381/1000000000000000000:ℚ) (11461528443556,11463794381142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2632206991/1713164800:ℚ) (25395124356585,25504425942486), powerIntervalFromScaled (82116546911/51394944000:ℚ) (27645045592551,27774894201866)⟩,⟨powerIntervalFromScaled (91170557806359933/100000000000000000:ℚ) (8736841019392,8738548406461), powerIntervalFromScaled (1245029559718355381/1000000000000000000:ℚ) (13767023646425,13773403111804)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25540349242228,25650949928122), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26655829978195,26776535554290)⟩,⟨powerIntervalFromScaled (437791644642644659/500000000000000000:ℚ) (8235812184967,8238125643843), powerIntervalFromScaled (262929274155078077/250000000000000000:ℚ) (10763272019702,10764419353788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26188418816258,26304863262182), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27252218047606,27378415823624)⟩,⟨powerIntervalFromScaled (470195123344144659/500000000000000000:ℚ) (9141294674233,9142482395710), powerIntervalFromScaled (277976280888428077/250000000000000000:ℚ) (11673463193456,11676081043095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82116546911/51394944000:ℚ) (27645045592551,27774894201866), powerIntervalFromScaled (55794477001/34263296000:ℚ) (28808702458305,28949516773324)⟩,⟨powerIntervalFromScaled (543026462158794659/500000000000000000:ℚ) (11279670083889,11281638581522), powerIntervalFromScaled (317253804630928077/250000000000000000:ℚ) (14155612940683,14162743747142)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26655829978195,26776535554290), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27797062890512,27928331295648)⟩,⟨powerIntervalFromScaled (58365206300428703/62500000000000000:ℚ) (9048475057619,9049784368080), powerIntervalFromScaled (8929578713226859/8000000000000000:ℚ) (11739254455617,11741982690734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27252218047606,27378415823624), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28338890134306,28475250352166)⟩,⟨powerIntervalFromScaled (62092631734247453/62500000000000000:ℚ) (9904927871669,9905064790909), powerIntervalFromScaled (9367113958441259/8000000000000000:ℚ) (12587662513589,12591861145588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55794477001/34263296000:ℚ) (28808702458305,28949516773324), powerIntervalFromScaled (21316721023/12848736000:ℚ) (29998268680814,30150518876008)⟩,⟨powerIntervalFromScaled (71820659301116203/62500000000000000:ℚ) (12247903103127,12251502598815), powerIntervalFromScaled (10707328777514859/8000000000000000:ℚ) (15298909891687,15308339574939)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27797062890512,27928331295648), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28964132699166,29106428459632)⟩,⟨powerIntervalFromScaled (992016046527092673/1000000000000000000:ℚ) (9883582920307,9883750398920), powerIntervalFromScaled (1180638394446058421/1000000000000000000:ℚ) (12740839660795,12745312783404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28338890134306,28475250352166), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29448505249825,29595442484883)⟩,⟨powerIntervalFromScaled (1046198770906492673/1000000000000000000:ℚ) (10680990958523,10682010729063), powerIntervalFromScaled (1229539796971158421/1000000000000000000:ℚ) (13517890248291,13523796362419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21316721023/12848736000:ℚ) (29998268680814,30150518876008), powerIntervalFromScaled (34736821073/20557977600:ℚ) (31213826523031,31377989200721)⟩,⟨powerIntervalFromScaled (1212136625557292673/1000000000000000000:ℚ) (13239695107743,13245080537847), powerIntervalFromScaled (1407794468554958421/1000000000000000000:ℚ) (16469352580577,16481264293990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28964132699166,29106428459632), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30157122789071,30310916932004)⟩,⟨powerIntervalFromScaled (210018290589955993/200000000000000000:ℚ) (10739012213330,10740121841271), powerIntervalFromScaled (1245028718426072461/1000000000000000000:ℚ) (13767010076487,13773389515904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29448505249825,29595442484883), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30581132535050,30739066759187)⟩,⟨powerIntervalFromScaled (219705741603135993/200000000000000000:ℚ) (11469176642352,11471455181258), powerIntervalFromScaled (1287843701144372461/1000000000000000000:ℚ) (14463023847271,14470760030866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34736821073/20557977600:ℚ) (31213826523031,31377989200721), powerIntervalFromScaled (29472407091/17131648000:ℚ) (32455456995972,32632015104644)⟩,⟨powerIntervalFromScaled (255012167067255993/200000000000000000:ℚ) (14254092696942,14261416392003), powerIntervalFromScaled (1477138535690072461/1000000000000000000:ℚ) (17665965904693,17680540072203)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30157122789071,30310916932004), powerIntervalFromScaled (345048994369/205579776000:ℚ) (30763363643474,30923085621313)⟩,⟨powerIntervalFromScaled (1139063660318780573/1000000000000000000:ℚ) (12091702259637,12095030877200), powerIntervalFromScaled (249495471923601847/200000000000000000:ℚ) (13806524152329,13812979272602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30581132535050,30739066759187), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31156097073620,31319688950304)⟩,⟨powerIntervalFromScaled (1181464634916680573/1000000000000000000:ℚ) (12753848182091,12758344739348), powerIntervalFromScaled (257427538503421847/200000000000000000:ℚ) (14451459477677,14459172714812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29472407091/17131648000:ℚ) (32455456995972,32632015104644), powerIntervalFromScaled (356819222273/205579776000:ℚ) (33086074452774,33269013344068)⟩,⟨powerIntervalFromScaled (1368897081008880573/1000000000000000000:ℚ) (15809793924328,15820291552727), powerIntervalFromScaled (296414026378701847/200000000000000000:ℚ) (17752066573307,17766836952550)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (345048994369/205579776000:ℚ) (30763363643474,30923085621313), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31376115255601,31541885225064)⟩,⟨powerIntervalFromScaled (1168684004630088219/1000000000000000000:ℚ) (12553095004201,12557232064936), powerIntervalFromScaled (1278951042678834173/1000000000000000000:ℚ) (14317575439567,14325024000004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31156097073620,31319688950304), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31736840131213,31906196647700)⟩,⟨powerIntervalFromScaled (1207957347644688219/1000000000000000000:ℚ) (13173159442895,13178421592492), powerIntervalFromScaled (1315382184942434173/1000000000000000000:ℚ) (14916363027018,14925009217070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (356819222273/205579776000:ℚ) (33086074452774,33269013344068), powerIntervalFromScaled (179984779727/102789888000:ℚ) (33723239899967,33912682655046)⟩,⟨powerIntervalFromScaled (1400955085560088219/1000000000000000000:ℚ) (16352768243947,16364427166327), powerIntervalFromScaled (1516030785677034173/1000000000000000000:ℚ) (18348544009138,18364690178770)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31376115255601,31541885225064), powerIntervalFromScaled (351349668731/205579776000:ℚ) (31995387692963,32167326600194)⟩,⟨powerIntervalFromScaled (47931053223813123/40000000000000000:ℚ) (13019439659710,13024418859721), powerIntervalFromScaled (1310404323768980667/1000000000000000000:ℚ) (14834091980870,14842571520871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31736840131213,31906196647700), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32323370074425,32498598874523)⟩,⟨powerIntervalFromScaled (49373952726261123/40000000000000000:ℚ) (13595084113506,13601136188193), powerIntervalFromScaled (1343531551201880667/1000000000000000000:ℚ) (15384279723315,15393886160509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179984779727/102789888000:ℚ) (33723239899967,33912682655046), powerIntervalFromScaled (24207993109/13705318400:ℚ) (34366963129851,34563033601250)⟩,⟨powerIntervalFromScaled (57319551801277123/40000000000000000:ℚ) (16901054460934,16913912608678), powerIntervalFromScaled (1549975023874580667/1000000000000000000:ℚ) (18950889893787,18968453973627)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (31995387692963,32167326600194), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32621190947752,32799420523388)⟩,⟨powerIntervalFromScaled (1227839523224533433/1000000000000000000:ℚ) (13490630741077,13496485464803), powerIntervalFromScaled (670917986621664189/500000000000000000:ℚ) (15355966329440,15365514068744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32323370074425,32498598874523), powerIntervalFromScaled (296642737/171316480:ℚ) (32915695211207,33096904591435)⟩,⟨powerIntervalFromScaled (1260637761370733433/1000000000000000000:ℚ) (14019504257016,14026370111524), powerIntervalFromScaled (685792190024014189/500000000000000000:ℚ) (15855087589473,15865681067652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24207993109/13705318400:ℚ) (34366963129851,34563033601250), powerIntervalFromScaled (45783779227/25697472000:ℚ) (35017253863853,35220076670814)⟩,⟨powerIntervalFromScaled (1464997066913333433/1000000000000000000:ℚ) (17454550184502,17468645156158), powerIntervalFromScaled (791950793992964189/500000000000000000:ℚ) (19558999335641,19578023105711)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32621190947752,32799420523388), powerIntervalFromScaled (119216781031/68526592000:ℚ) (33253534938068,33438177692382)⟩,⟨powerIntervalFromScaled (628686245890059271/500000000000000000:ℚ) (13966565491033,13973328811085), powerIntervalFromScaled (5364237454456373/3906250000000000:ℚ) (15883093659873,15893746498128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32915695211207,33096904591435), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33513823791763,33701122697558)⟩,⟨powerIntervalFromScaled (643411459062809271/500000000000000000:ℚ) (14446304433884,14454007446516), powerIntervalFromScaled (341684396693953/244140625000000:ℚ) (16328667086589,16340273900459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45783779227/25697472000:ℚ) (35017253863853,35220076670814), powerIntervalFromScaled (369420570997/205579776000:ℚ) (35674121753643,35883822277516)⟩,⟨powerIntervalFromScaled (748489391695109271/500000000000000000:ℚ) (18013155341848,18028524403218), powerIntervalFromScaled (25278269482097367/15625000000000000:ℚ) (20172769701371,20193294601640)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (33253534938068,33438177692382), powerIntervalFromScaled (718451023367/411159552000:ℚ) (33572162788492,33760058315823)⟩,⟨powerIntervalFromScaled (651913163996850697/500000000000000000:ℚ) (14725594637102,14733855416122), powerIntervalFromScaled (686137275513633289/500000000000000000:ℚ) (15866726800710,15877344939983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33513823791763,33701122697558), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33815066936070,34005451660953)⟩,⟨powerIntervalFromScaled (664927606681600697/500000000000000000:ℚ) (15156375313939,15165511430124), powerIntervalFromScaled (698406942770133289/500000000000000000:ℚ) (16282303933826,16293810652429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (369420570997/205579776000:ℚ) (35674121753643,35883822277516), powerIntervalFromScaled (29679659167/16446382080:ℚ) (36005025129303,36218211766557)⟩,⟨powerIntervalFromScaled (772942504775600697/500000000000000000:ℚ) (18877988251034,18895379224777), powerIntervalFromScaled (809044948050333289/500000000000000000:ℚ) (20177874633855,20198412134442)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (718451023367/411159552000:ℚ) (33572162788492,33760058315823), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33892429509122,34083608727237)⟩,⟨powerIntervalFromScaled (164842119238852359/125000000000000000:ℚ) (14971889243899,14980648281735), powerIntervalFromScaled (1387790477417275457/1000000000000000000:ℚ) (16129098616693,16140275940740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33815066936070,34005451660953), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34117764009425,34311262031411)⟩,⟨powerIntervalFromScaled (167878421083577359/125000000000000000:ℚ) (15375858981798,15385447953626), powerIntervalFromScaled (1410555807834675457/1000000000000000000:ℚ) (16516496201502,16528510477727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29679659167/16446382080:ℚ) (36005025129303,36218211766557), powerIntervalFromScaled (62095151363/34263296000:ℚ) (36337576382234,36554280761947)⟩,⟨powerIntervalFromScaled (195252898498989859/125000000000000000:ℚ) (19166152657645,19184230253757), powerIntervalFromScaled (1634857680888275457/1000000000000000000:ℚ) (20483611750290,20504907294856)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33892429509122,34083608727237), powerIntervalFromScaled (241583899243/137053184000:ℚ) (34214336319413,34408830242199)⟩,⟨powerIntervalFromScaled (1333639617785232367/1000000000000000000:ℚ) (15219332075514,15228597619780), powerIntervalFromScaled (43853119993856089/31250000000000000:ℚ) (16392707655132,16404453043055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34117764009425,34311262031411), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34421916027250,34618554904426)⟩,⟨powerIntervalFromScaled (1356173067815532367/1000000000000000000:ℚ) (15595888535178,15605936055700), powerIntervalFromScaled (5563563695414433/3906250000000000:ℚ) (16751301218199,16763829221725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62095151363/34263296000:ℚ) (36337576382234,36554280761947), powerIntervalFromScaled (748292153537/411159552000:ℚ) (36671776699760,36892030545009)⟩,⟨powerIntervalFromScaled (1578154305096432367/1000000000000000000:ℚ) (19455559025489,19474332537668), powerIntervalFromScaled (51613120940137339/31250000000000000:ℚ) (20790687952369,20812751534298)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (241583899243/137053184000:ℚ) (34214336319413,34408830242199), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34537884434408,34735724171581)⟩,⟨powerIntervalFromScaled (1348534190608339121/1000000000000000000:ℚ) (15467911170259,15477691429247), powerIntervalFromScaled (141880249839616107/100000000000000000:ℚ) (16657541731064,16669864022197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34421916027250,34618554904426), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34727524001517,34927331371815)⟩,⟨powerIntervalFromScaled (1369292161392039121/1000000000000000000:ℚ) (15816450337176,15826962039978), powerIntervalFromScaled (143796321841956107/100000000000000000:ℚ) (16986704941544,16999752780728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748292153537/411159552000:ℚ) (36671776699760,36892030545009), powerIntervalFromScaled (22101249727/12092928000:ℚ) (37007627265045,37231462392633)⟩,⟨powerIntervalFromScaled (1594278228643039121/1000000000000000000:ℚ) (19746195589034,19765674269127), powerIntervalFromScaled (166837632050136107/100000000000000000:ℚ) (21099091225483,21121932795928)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34537884434408,34735724171581), powerIntervalFromScaled (731052372091/411159552000:ℚ) (34863075064774,35064291821593)⟩,⟨powerIntervalFromScaled (1363420544704531053/1000000000000000000:ℚ) (15717614703366,15727917846051), powerIntervalFromScaled (22410911169495881/15625000000000000:ℚ) (16923588794020,16936496787919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34727524001517,34927331371815), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35034588940778,35237592521751)⟩,⟨powerIntervalFromScaled (1382384501415431053/1000000000000000000:ℚ) (16037530881510,16048512340827), powerIntervalFromScaled (5670423378373189/3906250000000000:ℚ) (17222693458449,17236267180421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22101249727/12092928000:ℚ) (37007627265045,37231462392633), powerIntervalFromScaled (251530942633/137053184000:ℚ) (37345129257126,37572577577306)⟩,⟨powerIntervalFromScaled (1610394827768231053/1000000000000000000:ℚ) (20038050702219,20058243760242), powerIntervalFromScaled (52660215325594887/31250000000000000:ℚ) (21408809673000,21432439140883)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (731052372091/411159552000:ℚ) (34863075064774,35064291821593), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35189909416840,35394534493816)⟩,⟨powerIntervalFromScaled (275659710741410717/200000000000000000:ℚ) (15968430983424,15979265139478), powerIntervalFromScaled (9061169701413921/6250000000000000:ℚ) (17190836924596,17204339381035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35034588940778,35237592521751), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35343111850187,35549339438783)⟩,⟨powerIntervalFromScaled (279089988261490717/200000000000000000:ℚ) (16259116789731,16270573520566), powerIntervalFromScaled (1144740349002287/781250000000000:ℚ) (17459252982403,17473358573162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (251530942633/137053184000:ℚ) (37345129257126,37572577577306), powerIntervalFromScaled (18943579127/10278988800:ℚ) (37684283850945,37915377367148)⟩,⟨powerIntervalFromScaled (325300794588450717/200000000000000000:ℚ) (20331112835675,20352029439833), powerIntervalFromScaled (10636696497246421/6250000000000000:ℚ) (21719831513571,21744258745588)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35189909416840,35394534493816), powerIntervalFromScaled (737353046453/411159552000:ℚ) (35518388692623,35726453485240)⟩,⟨powerIntervalFromScaled (1393168092535304927/1000000000000000000:ℚ) (16220348448973,16231721708781), powerIntervalFromScaled (1465268874990164937/1000000000000000000:ℚ) (17459274331144,17473379970114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35343111850187,35549339438783), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35653093731524,35862573203865)⟩,⟨powerIntervalFromScaled (1408488335870004927/1000000000000000000:ℚ) (16481194808540,16493132266778), powerIntervalFromScaled (1478880846852664937/1000000000000000000:ℚ) (17696369850844,17711013235357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18943579127/10278988800:ℚ) (37684283850945,37915377367148), powerIntervalFromScaled (760893502261/411159552000:ℚ) (38025092217379,38259863025948)⟩,⟨powerIntervalFromScaled (1642605535945804927/1000000000000000000:ℚ) (20625370574036,20647019850748), powerIntervalFromScaled (1718609829060964937/1000000000000000000:ℚ) (22032145078512,22057379899131)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (737353046453/411159552000:ℚ) (35518388692623,35726453485240), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35848514089870,36060050088301)⟩,⟨powerIntervalFromScaled (704014518685693219/500000000000000000:ℚ) (16473355665207,16485276079883), powerIntervalFromScaled (1480743348964237711/1000000000000000000:ℚ) (17728889346605,17743606848310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35653093731524,35862573203865), powerIntervalFromScaled (1483213685/822319104:ℚ) (35964535583225,36177294894383)⟩,⟨powerIntervalFromScaled (710749770630743219/500000000000000000:ℚ) (16703751807182,16716175389713), powerIntervalFromScaled (1492467829572437711/1000000000000000000:ℚ) (17934030522637,17949217564943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (760893502261/411159552000:ℚ) (38025092217379,38259863025948), powerIntervalFromScaled (127340639907/68526592000:ℚ) (38367555523272,38606035813191)⟩,⟨powerIntervalFromScaled (829349694923493219/500000000000000000:ℚ) (20920812613351,20943203647271), powerIntervalFromScaled (1735341921453237711/1000000000000000000:ℚ) (22345738809267,22371791000736)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35848514089870,36060050088301), powerIntervalFromScaled (49576914721/27410636800:ℚ) (36180286802089,36395325590913)⟩,⟨powerIntervalFromScaled (711440632819070109/500000000000000000:ℚ) (16727441320816,16739916902221), powerIntervalFromScaled (1496210441314750761/1000000000000000000:ℚ) (17999670425436,18015008430299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35964535583225,36177294894383), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36277438400402,36493505584183)⟩,⟨powerIntervalFromScaled (717241707486820109/500000000000000000:ℚ) (16926774774944,16939689819780), powerIntervalFromScaled (1506028440641750761/1000000000000000000:ℚ) (18172221575630,18187958078937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127340639907/68526592000:ℚ) (38367555523272,38606035813191), powerIntervalFromScaled (767194176623/411159552000:ℚ) (38711674931464,38953896984093)⟩,⟨powerIntervalFromScaled (837392704489170109/500000000000000000:ℚ) (21217427758565,21240569592609), powerIntervalFromScaled (1752067580632750761/1000000000000000000:ℚ) (22660601254965,22687480557319)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (49576914721/27410636800:ℚ) (36180286802089,36395325590913), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36513708018577,36732281276506)⟩,⟨powerIntervalFromScaled (1437724655978229311/1000000000000000000:ℚ) (16982594224947,16995632945710), powerIntervalFromScaled (755835010263462467/500000000000000000:ℚ) (18271606140678,18287573249342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36277438400402,36493505584183), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36591803174867,36811206343592)⟩,⟨powerIntervalFromScaled (1447439815809529311/1000000000000000000:ℚ) (17150250818734,17163662605134), powerIntervalFromScaled (759781263617762467/500000000000000000:ℚ) (18410929704284,18427221411081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (767194176623/411159552000:ℚ) (38711674931464,38953896984093), powerIntervalFromScaled (192586128451/102789888000:ℚ) (39057451600823,39303447789636)⟩,⟨powerIntervalFromScaled (1690863468915729311/1000000000000000000:ℚ) (21515204921116,21539106556487), powerIntervalFromScaled (884393335919962467/500000000000000000:ℚ) (22976721070076,23004437181143)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36513708018577,36732281276506), powerIntervalFromScaled (749954395177/411159552000:ℚ) (36848778924460,37070918424058)⟩,⟨powerIntervalFromScaled (1452559088231677449/1000000000000000000:ℚ) (17238803304253,17252413097791), powerIntervalFromScaled (1527121956381257823/1000000000000000000:ℚ) (18544685181099,18561289954431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36591803174867,36811206343592), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36907630895161,37130398239446)⟩,⟨powerIntervalFromScaled (1460368603860677449/1000000000000000000:ℚ) (17374167160726,17388080909319), powerIntervalFromScaled (1533069937920057823/1000000000000000000:ℚ) (18650141717389,18666994309544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192586128451/102789888000:ℚ) (39057451600823,39303447789636), powerIntervalFromScaled (51566323399/27410636800:ℚ) (39404886686275,39654689476594)⟩,⟨powerIntervalFromScaled (1706933446456277449/1000000000000000000:ℚ) (21814133116580,21838803512794), powerIntervalFromScaled (1785499061634857823/1000000000000000000:ℚ) (23294087012104,23322649587514)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (36848778924460,37070918424058), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37185500700722,37411238308132)⟩,⟨powerIntervalFromScaled (91711527713554011/62500000000000000:ℚ) (17496057600091,17510246360632), powerIntervalFromScaled (771283059966150909/500000000000000000:ℚ) (18818896348477,18836147307573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36907630895161,37130398239446), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37224922546572,37451082335118)⟩,⟨powerIntervalFromScaled (92079352530435261/62500000000000000:ℚ) (17598511136114,17612932009021), powerIntervalFromScaled (773275261315450909/500000000000000000:ℚ) (18889844535866,18907263634739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51566323399/27410636800:ℚ) (39404886686275,39654689476594), powerIntervalFromScaled (388322594083/205579776000:ℚ) (39753981338830,40007623287568)⟩,⟨powerIntervalFromScaled (107687201224897761/62500000000000000:ℚ) (22114201462424,22139649537341), powerIntervalFromScaled (901102308937950909/500000000000000000:ℚ) (23612687939399,23642106592595)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37185500700722,37411238308132), powerIntervalFromScaled (756255069539/411159552000:ℚ) (37523874524232,37753242198908)⟩,⟨powerIntervalFromScaled (74110030185475891/50000000000000000:ℚ) (17754346265779,17769121848387), powerIntervalFromScaled (311600476697208001/200000000000000000:ℚ) (19094228554935,19112134181135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37224922546572,37451082335118), powerIntervalFromScaled (296642737/161239040:ℚ) (37543679111161,37773259690536)⟩,⟨powerIntervalFromScaled (74307139414725891/50000000000000000:ℚ) (17823270190902,17838203291865), powerIntervalFromScaled (312000826529768001/200000000000000000:ℚ) (19130025190603,19148016357152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (388322594083/205579776000:ℚ) (39753981338830,40007623287568), powerIntervalFromScaled (779795525347/411159552000:ℚ) (40104736705616,40362250461015)⟩,⟨powerIntervalFromScaled (86952433376015891/50000000000000000:ℚ) (22415399175801,22441633805655), powerIntervalFromScaled (363780641939348001/200000000000000000:ℚ) (23932512809004,23962797111256)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (37523874524232,37753242198908), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (748503726211487231/500000000000000000:ℚ) (18013658563969,18029028784571), powerIntervalFromScaled (786715310289364031/500000000000000000:ℚ) (19370670820403,19389239555293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37543679111161,37773259690536), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (749493955557937231/500000000000000000:ℚ) (18048431879791,18063882254297), powerIntervalFromScaled (786715310289364031/500000000000000000:ℚ) (19370670820403,19389239555293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (779795525347/411159552000:ℚ) (40104736705616,40362250461015), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40457153929904,40718572231283)⟩,⟨powerIntervalFromScaled (877546835280687231/500000000000000000:ℚ) (22717715571451,22744745590877), powerIntervalFromScaled (917797353742764031/500000000000000000:ℚ) (24253550674601,24284710155015)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T4Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T4Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (4253796047/12848736000:ℚ) (898291812451,908276920286)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (409405642432,415451269785)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19589068013,20157456410), powerIntervalFromScaled (1851033307/6424368000:ℚ) (663579154247,671888018180)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (523416641681558421/1000000000000000000:ℚ) (3884044301524,3889363212756)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (898291812451,908276920286), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1664642250652,1678389816376)⟩,⟨powerIntervalFromScaled (22237582584359953/62500000000000000:ℚ) (2209992309571,2214825236140), powerIntervalFromScaled (633090958286655381/1000000000000000000:ℚ) (5128328536263,5133286687936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (409405642432,415451269785), powerIntervalFromScaled (296642737/856582400:ℚ) (990906708361,1001470412124)⟩,⟨powerIntervalFromScaled (26468328860934953/62500000000000000:ℚ) (2850272407165,2855454053979), powerIntervalFromScaled (681979575288555381/1000000000000000000:ℚ) (5717001575833,5721629106557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (663579154247,671888018180), powerIntervalFromScaled (5185280299/12848736000:ℚ) (1383208960926,1395817617310)⟩,⟨powerIntervalFromScaled (24003658828522453/62500000000000000:ℚ) (2471015703944,2476019418629), powerIntervalFromScaled (656562224107055381/1000000000000000000:ℚ) (5408430251901,5413242629433)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1664642250652,1678389816376), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2144574150602,2159774005328)⟩,⟨powerIntervalFromScaled (505035828199718643/1000000000000000000:ℚ) (3686415670808,3691742913007), powerIntervalFromScaled (39970093489227123/62500000000000000:ℚ) (5204601378333,5209521978003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (990906708361,1001470412124), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1386681654459,1399305871155)⟩,⟨powerIntervalFromScaled (581082641617018643/1000000000000000000:ℚ) (4524720676252,4529916021762), powerIntervalFromScaled (44180940628545873/62500000000000000:ℚ) (6024669870974,6029089103390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/12848736000:ℚ) (1383208960926,1395817617310), powerIntervalFromScaled (11853774283/25697472000:ℚ) (1851170533828,1865549453779)⟩,⟨powerIntervalFromScaled (534458283354618643/1000000000000000000:ℚ) (4004317199280,4009623868801), powerIntervalFromScaled (41729051550014623/62500000000000000:ℚ) (5542553289461,5547288367327)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2144574150602,2159774005328), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2690895448624,2707147856458)⟩,⟨powerIntervalFromScaled (133353657258230219/250000000000000000:ℚ) (3992899585561,3998207644243), powerIntervalFromScaled (26575149978729299/40000000000000000:ℚ) (5502748512049,5507507025758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1386681654459,1399305871155), powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182)⟩,⟨powerIntervalFromScaled (154291656065130219/250000000000000000:ℚ) (4940986766672,4946030137992), powerIntervalFromScaled (29606719963301299/40000000000000000:ℚ) (6443381637311,6447481094108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11853774283/25697472000:ℚ) (1851170533828,1865549453779), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (140796762748005219/250000000000000000:ℚ) (4322609990256,4327859440534), powerIntervalFromScaled (27748764445825299/40000000000000000:ℚ) (5861333126493,5865865846827)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2690895448624,2707147856458), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2989349168715,3005953493738)⟩,⟨powerIntervalFromScaled (288254949922420029/500000000000000000:ℚ) (4472799948091,4478010463201), powerIntervalFromScaled (642407408734337229/1000000000000000000:ℚ) (5238946577737,5243849738648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182), powerIntervalFromScaled (296642737/604646400:ℚ) (2117367783169,2132499697833)⟩,⟨powerIntervalFromScaled (331927639717670029/500000000000000000:ℚ) (5496415994201,5501178197989), powerIntervalFromScaled (725973331651937229/1000000000000000000:ℚ) (6263669135267,6267910815024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (28157189621/51394944000:ℚ) (2693383654879,2709639602914)⟩,⟨powerIntervalFromScaled (303070644463620029/500000000000000000:ℚ) (4812574815213,4817670687364), powerIntervalFromScaled (672129643115737229/1000000000000000000:ℚ) (5596781161129,5601483646588)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2989349168715,3005953493738), powerIntervalFromScaled (120928570373/205579776000:ℚ) (3144964848519,3161697460256)⟩,⟨powerIntervalFromScaled (593682922379551899/1000000000000000000:ℚ) (4668762881211,4673911659944), powerIntervalFromScaled (313981861540718937/500000000000000000:ℚ) (5067769335897,5072756135788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2117367783169,2132499697833), powerIntervalFromScaled (2076499159/4111595520:ℚ) (2255488402362,2270949017937)⟩,⟨powerIntervalFromScaled (682757766611451899/1000000000000000000:ℚ) (5726533860488,5731155290594), powerIntervalFromScaled (357580930818018937/500000000000000000:ℚ) (6127870444924,6132214660251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28157189621/51394944000:ℚ) (2693383654879,2709639602914), powerIntervalFromScaled (19265864309/34263296000:ℚ) (2850436711363,2866895144901)⟩,⟨powerIntervalFromScaled (623163153915051899/1000000000000000000:ℚ) (5011274620101,5016287202002), powerIntervalFromScaled (328780137232518937/500000000000000000:ℚ) (5420444576777,5425250224447)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (120928570373/205579776000:ℚ) (3144964848519,3161697460256), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3304863739213,3321691351051)⟩,⟨powerIntervalFromScaled (593133758505792873/1000000000000000000:ℚ) (4662455397176,4667606351084), powerIntervalFromScaled (19599677561189861/31250000000000000:ℚ) (5058646655585,5063637680654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/4111595520:ℚ) (2255488402362,2270949017937), powerIntervalFromScaled (889928211/1713164800:ℚ) (2398345315515,2414104996907)⟩,⟨powerIntervalFromScaled (683892393920192873/1000000000000000000:ℚ) (5740441203260,5745053691580), powerIntervalFromScaled (11189645727715243/15625000000000000:ℚ) (6140084302633,6144419472489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19265864309/34263296000:ℚ) (2850436711363,2866895144901), powerIntervalFromScaled (14820201653/25697472000:ℚ) (3012318513491,3028944068277)⟩,⟨powerIntervalFromScaled (622408486783192873/1000000000000000000:ℚ) (5002411631883,5007428175177), powerIntervalFromScaled (20520077989802361/31250000000000000:ℚ) (5409396233476,5414208071337)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3304863739213,3321691351051), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3469063416877,3485951634890)⟩,⟨powerIntervalFromScaled (591546976208936277/1000000000000000000:ℚ) (4644245352800,4649402517237), powerIntervalFromScaled (312688513985041929/500000000000000000:ℚ) (5037303411831,5042304229011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2398345315515,2414104996907), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2545962602841,2561990231711)⟩,⟨powerIntervalFromScaled (683943116526836277/1000000000000000000:ℚ) (5741063168356,5745675255642), powerIntervalFromScaled (358014435169941929/500000000000000000:ℚ) (6138725936279,6143062113866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14820201653/25697472000:ℚ) (3012318513491,3028944068277), powerIntervalFromScaled (60764020297/102789888000:ℚ) (3179051137038,3195807067090)⟩,⟨powerIntervalFromScaled (620561432988936277/1000000000000000000:ℚ) (4980740291595,4985766425345), powerIntervalFromScaled (327315775271141929/500000000000000000:ℚ) (5385213085863,5390038359123)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1523704192718,1536911374182), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3469063416877,3485951634890), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3637581136310,3654494475864)⟩,⟨powerIntervalFromScaled (294462296829235021/500000000000000000:ℚ) (4614200000548,4619367185952), powerIntervalFromScaled (622527986256925311/1000000000000000000:ℚ) (5003814731972,5008830649650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2545962602841,2561990231711), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2698363802037,2714626804079)⟩,⟨powerIntervalFromScaled (341455680418485021/500000000000000000:ℚ) (5728415871285,5733036094199), powerIntervalFromScaled (714838067660525311/1000000000000000000:ℚ) (6123817896540,6128165105373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60764020297/102789888000:ℚ) (3179051137038,3195807067090), powerIntervalFromScaled (10374538997/17131648000:ℚ) (3350656209329,3367504409931)⟩,⟨powerIntervalFromScaled (308811800125885021/500000000000000000:ℚ) (4946332142546,4951373222890), powerIntervalFromScaled (651529214240825311/1000000000000000000:ℚ) (5347972245601,5352817901293)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3637581136310,3654494475864), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3810433843784,3827335745546)⟩,⟨powerIntervalFromScaled (146317191926031503/250000000000000000:ℚ) (4572417017806,4577597668156), powerIntervalFromScaled (618644936991629533/1000000000000000000:ℚ) (4958285592653,4963321519648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2698363802037,2714626804079), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2855571934690,2872036305714)⟩,⟨powerIntervalFromScaled (170199677921831503/250000000000000000:ℚ) (5702546417601,5707183155693), powerIntervalFromScaled (712566670418929533/1000000000000000000:ℚ) (6095413278478,6099781360033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10374538997/17131648000:ℚ) (3350656209329,3367504409931), powerIntervalFromScaled (63730447667/102789888000:ℚ) (3527154928968,3544055958754)⟩,⟨powerIntervalFromScaled (153399186595831503/250000000000000000:ℚ) (4899291732494,4904352686097), powerIntervalFromScaled (647337429689729533/1000000000000000000:ℚ) (5297783228117,5302655759139)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1288358940643,1300526707553), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3810433843784,3827335745546), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3987638189028,4004491034414)⟩,⟨powerIntervalFromScaled (580581800274555743/1000000000000000000:ℚ) (4519024711412,4524221763373), powerIntervalFromScaled (306865211427964671/500000000000000000:ℚ) (4900851021286,4905911326567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2855571934690,2872036305714), powerIntervalFromScaled (296642737/513949440:ℚ) (3017609530745,3034239861657)⟩,⟨powerIntervalFromScaled (677606917550255743/1000000000000000000:ℚ) (5663532936274,5668194259540), powerIntervalFromScaled (354608306882664671/500000000000000000:ℚ) (6053595763624,6057994225606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63730447667/102789888000:ℚ) (3527154928968,3544055958754), powerIntervalFromScaled (8151707669/12848736000:ℚ) (3708568084259,3725481186441)⟩,⟨powerIntervalFromScaled (608482785071855743/1000000000000000000:ℚ) (4839756897269,4844842065229), powerIntervalFromScaled (321029157168764671/500000000000000000:ℚ) (5234788223830,5239693513513)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3987638189028,4004491034414), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4355166976038,4371804690019)⟩,⟨powerIntervalFromScaled (17383851341728759/31250000000000000:ℚ) (4245421865173,4250688404771), powerIntervalFromScaled (154743817644242929/250000000000000000:ℚ) (4962153675424,4967187925886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3017609530745,3034239861657), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3356260909348,3373111431815)⟩,⟨powerIntervalFromScaled (20504767773616259/31250000000000000:ℚ) (5403501340010,5408316467328), powerIntervalFromScaled (178994534101317929/250000000000000000:ℚ) (6138090548739,6142427197552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/12848736000:ℚ) (3708568084259,3725481186441), powerIntervalFromScaled (34090044361/51394944000:ℚ) (4086218905766,4103028722058)⟩,⟨powerIntervalFromScaled (4555944060401721/7812500000000000:ℚ) (4548379756372,4553567902996), powerIntervalFromScaled (161720570263467929/250000000000000000:ℚ) (5292342639787,5297218042951)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4355166976038,4371804690019), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4740295176989,4756554937868)⟩,⟨powerIntervalFromScaled (270451602031370643/500000000000000000:ℚ) (4075052172773,4080349191386), powerIntervalFromScaled (602850410235479289/1000000000000000000:ℚ) (4774453237624,4779563747482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3356260909348,3373111431815), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3714489169283,3731401968377)⟩,⟨powerIntervalFromScaled (321709250505920643/500000000000000000:ℚ) (5250996414832,5255893380165), powerIntervalFromScaled (702741016904479289/1000000000000000000:ℚ) (5973021249471,5977477068479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34090044361/51394944000:ℚ) (4086218905766,4103028722058), powerIntervalFromScaled (5928876341/8565824000:ℚ) (4483767402100,4500295616859)⟩,⟨powerIntervalFromScaled (283264568081820643/500000000000000000:ℚ) (4360133480170,4365373900269), powerIntervalFromScaled (629745217262679289/1000000000000000000:ℚ) (5088785326680,5093762302678)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4740295176989,4756554937868), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5563840386800,5578824105433)⟩,⟨powerIntervalFromScaled (479439671521178597/1000000000000000000:ℚ) (3416699334323,3422013026986), powerIntervalFromScaled (299372237874485033/500000000000000000:ℚ) (4727024375535,4732152481795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3714489169283,3731401968377), powerIntervalFromScaled (296642737/428291200:ℚ) (4490328966938,4506851137293)⟩,⟨powerIntervalFromScaled (586636968335178597/1000000000000000000:ℚ) (4588040346460,4593216026433), powerIntervalFromScaled (350662538259785033/500000000000000000:ℚ) (5955448427500,5959916547690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/8565824000:ℚ) (4483767402100,4500295616859), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287)⟩,⟨powerIntervalFromScaled (501866491935778597/1000000000000000000:ℚ) (3652669785597,3657996940027), powerIntervalFromScaled (312198626618935033/500000000000000000:ℚ) (5025778831978,5030784882196)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5563840386800,5578824105433), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (285652980660112769/500000000000000000:ℚ) (4413942869543,4419169525869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4490328966938,4506851137293), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (339328551653212769/500000000000000000:ℚ) (5676360089136,5681013371854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (296886754767362769/500000000000000000:ℚ) (4669803588698,4674952007351)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14781041840804,14807682615035)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (706156523007/2000000000000:ℚ) (2185327808481,2190142366250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (296642737/256974720:ℚ) (13654789203742,13674404837994)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15167171260344,15196313775481)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3919413775481/10000000000000:ℚ) (2545454902972,2550499811379)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14781041840804,14807682615035), powerIntervalFromScaled (15788353/12092928:ℚ) (17836006947754,17883630429220)⟩,⟨powerIntervalFromScaled (3377935875275317/15625000000000000:ℚ) (1067338203687,1070799481917), powerIntervalFromScaled (302878518184935033/500000000000000000:ℚ) (4808118699367,4813216305163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13654789203742,13674404837994), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16792181777222,16832339687955)⟩,⟨powerIntervalFromScaled (809083064932971/7812500000000000:ℚ) (364233272198,365983389080), powerIntervalFromScaled (250313981121685033/500000000000000000:ℚ) (3639509023726,3644836021874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15167171260344,15196313775481), powerIntervalFromScaled (17050989779/12848736000:ℚ) (18478620162389,18530981832871)⟩,⟨powerIntervalFromScaled (3981263093306567/15625000000000000:ℚ) (1356940145983,1360867748136), powerIntervalFromScaled (335246088367485033/500000000000000000:ℚ) (5576873821188,5581588360157)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17836006947754,17883630429220), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21202424943239,21275982051782)⟩,⟨powerIntervalFromScaled (202662971997020029/500000000000000000:ℚ) (2673431769223,2678540180754), powerIntervalFromScaled (433496006206264671/500000000000000000:ℚ) (8118029489771,8120479125644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16792181777222,16832339687955), powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292)⟩,⟨powerIntervalFromScaled (150471713470420029/500000000000000000:ℚ) (1730435059259,1734833239441), powerIntervalFromScaled (387101168881764671/500000000000000000:ℚ) (6880743110853,6884466549947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17050989779/12848736000:ℚ) (18478620162389,18530981832871), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22145033384417,22226315485875)⟩,⟨powerIntervalFromScaled (234793632728770029/500000000000000000:ℚ) (3314618156246,3319918808294), powerIntervalFromScaled (481012677910914671/500000000000000000:ℚ) (9450142791159,9450916207330)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21202424943239,21275982051782), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23003767913183,23092250166096)⟩,⟨powerIntervalFromScaled (167247977250655219/250000000000000000:ℚ) (5558654116030,5563379596618), powerIntervalFromScaled (37307247245521299/40000000000000000:ℚ) (9032030310819,9033361019976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292), powerIntervalFromScaled (296642737/205579776:ℚ) (22160508843423,22241919349042)⟩,⟨powerIntervalFromScaled (144234464793505219/250000000000000000:ℚ) (4477651146064,4482860280578), powerIntervalFromScaled (33905923977305299/40000000000000000:ℚ) (7854801610904,7857546600333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22145033384417,22226315485875), powerIntervalFromScaled (2267742389/1511616000:ℚ) (24112950589733,24210952664209)⟩,⟨powerIntervalFromScaled (190813188280105219/250000000000000000:ℚ) (6739047357612,6742897147772), powerIntervalFromScaled (41782057237973299/40000000000000000:ℚ) (10656466790418,10657448717826)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23003767913183,23092250166096), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23934196886723,24030648443639)⟩,⟨powerIntervalFromScaled (808847505627792849/1000000000000000000:ℚ) (7335148081797,7338438284019), powerIntervalFromScaled (59604410328545873/62500000000000000:ℚ) (9330491974866,9331427654519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22160508843423,22241919349042), powerIntervalFromScaled (296642737/201548800:ℚ) (23133540290885,23223123731060)⟩,⟨powerIntervalFromScaled (724521598651792849/1000000000000000000:ℚ) (6245379956928,6249635696154), powerIntervalFromScaled (54557380874927123/62500000000000000:ℚ) (8199216265479,8201572297870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267742389/1511616000:ℚ) (24112950589733,24210952664209), powerIntervalFromScaled (78586454911/51394944000:ℚ) (25130853735762,25237801227641)⟩,⟨powerIntervalFromScaled (919765773282792849/1000000000000000000:ℚ) (8849905786074,8851470573292), powerIntervalFromScaled (67149115228558373/62500000000000000:ℚ) (11103348789981,11105032966834)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23934196886723,24030648443639), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24884546885453,24989311932814)⟩,⟨powerIntervalFromScaled (859052917404818643/1000000000000000000:ℚ) (8009664936686,8012237679698), powerIntervalFromScaled (504646827749347303/500000000000000000:ℚ) (10135856492400,10136054702020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (23133540290885,23223123731060), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24129152853269,24227295772042)⟩,⟨powerIntervalFromScaled (778987257821018643/1000000000000000000:ℚ) (6942954861198,6946621487747), powerIntervalFromScaled (466546019710747303/500000000000000000:ℚ) (9037843143518,9039166293677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78586454911/51394944000:ℚ) (25130853735762,25237801227641), powerIntervalFromScaled (6672472383/4282912000:ℚ) (26171484978619,26287775772124)⟩,⟨powerIntervalFromScaled (978718602308718643/1000000000000000000:ℚ) (9690645384029,9691086049684), powerIntervalFromScaled (569570019714847303/500000000000000000:ℚ) (12092885005267,12096215662948)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24884546885453,24989311932814), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25854878773959,25968306197778)⟩,⟨powerIntervalFromScaled (908669228476108547/1000000000000000000:ℚ) (8694367570525,8696127981133), powerIntervalFromScaled (1064370759309555381/1000000000000000000:ℚ) (10952692296070,10954136754474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24129152853269,24227295772042), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25147421199589,25254515894434)⟩,⟨powerIntervalFromScaled (833129825257708547/1000000000000000000:ℚ) (7659047228523,7662003618639), powerIntervalFromScaled (992991728975155381/1000000000000000000:ℚ) (9897786641060,9897933791741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6672472383/4282912000:ℚ) (26171484978619,26287775772124), powerIntervalFromScaled (81552882281/51394944000:ℚ) (27234916680706,27360954265233)⟩,⟨powerIntervalFromScaled (1037363037792708547/1000000000000000000:ℚ) (10549659973652,10550478045637), powerIntervalFromScaled (1203635566055055381/1000000000000000000:ℚ) (13104466039058,13109601422108)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25854878773959,25968306197778), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26845252524863,26967695853342)⟩,⟨powerIntervalFromScaled (95768101980099933/100000000000000000:ℚ) (9387866563469,9388724709999), powerIntervalFromScaled (279721101821674547/250000000000000000:ℚ) (11780501084643,11783298797069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25147421199589,25254515894434), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26188418816258,26304863262182)⟩,⟨powerIntervalFromScaled (88693526236399933/100000000000000000:ℚ) (8392261008362,8394389826579), powerIntervalFromScaled (263150287042674547/250000000000000000:ℚ) (10776472122317,10777640006199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81552882281/51394944000:ℚ) (27234916680706,27360954265233), powerIntervalFromScaled (41518047983/25697472000:ℚ) (28321220100164,28457413498972)⟩,⟨powerIntervalFromScaled (109568481047569933/100000000000000000:ℚ) (11425890654256,11428097972087), powerIntervalFromScaled (316964042962424547/250000000000000000:ℚ) (14136757252023,14143851239809)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26845252524863,26967695853342), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27347973603262,27475058892552)⟩,⟨powerIntervalFromScaled (206345037994438869/200000000000000000:ℚ) (10466128634347,10466819651363), powerIntervalFromScaled (280392357611628077/250000000000000000:ℚ) (11821761735075,11824629158167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26188418816258,26304863262182), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26717463752125,26838734068278)⟩,⟨powerIntervalFromScaled (193208363822338869/200000000000000000:ℚ) (9507834373769,9508528767987), powerIntervalFromScaled (264484237004778077/250000000000000000:ℚ) (10856250850050,10857543431204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41518047983/25697472000:ℚ) (28321220100164,28457413498972), powerIntervalFromScaled (167555405617/102789888000:ℚ) (28872970679145,29014397079182)⟩,⟨powerIntervalFromScaled (235864389500458869/200000000000000000:ℚ) (12720121841941,12724557681539), powerIntervalFromScaled (318875812277378077/250000000000000000:ℚ) (14261307799291,14268645665226)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27347973603262,27475058892552), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27855727247149,27987544594962)⟩,⟨powerIntervalFromScaled (528172862694344659/500000000000000000:ℚ) (10832440171517,10833695446282), powerIntervalFromScaled (71737543083863951/62500000000000000:ℚ) (12227232486318,12230795968907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26717463752125,26838734068278), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27252218047606,27378415823624)⟩,⟨powerIntervalFromScaled (496647370137494659/500000000000000000:ℚ) (9902199106760,9902339936456), powerIntervalFromScaled (67930488263001451/62500000000000000:ℚ) (11292320964340,11294310016280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167555405617/102789888000:ℚ) (28872970679145,29014397079182), powerIntervalFromScaled (28173103217/17131648000:ℚ) (29430465427355,29577229128408)⟩,⟨powerIntervalFromScaled (604422716488494659/500000000000000000:ℚ) (13187289271319,13192577560626), powerIntervalFromScaled (81673071417901451/62500000000000000:ℚ) (14774102407170,14782460848452)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27855727247149,27987544594962), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28368520714626,28505160783537)⟩,⟨powerIntervalFromScaled (540404342574941761/500000000000000000:ℚ) (11200307307099,11202147332172), powerIntervalFromScaled (9391042303538059/8000000000000000:ℚ) (12634595353732,12638877802485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27252218047606,27378415823624), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27792690573598,27923918088496)⟩,⟨powerIntervalFromScaled (510228882597791761/500000000000000000:ℚ) (10299815717079,10300256653301), powerIntervalFromScaled (8926048147505259/8000000000000000:ℚ) (11732484511476,11735201363133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28173103217/17131648000:ℚ) (29430465427355,29577229128408), powerIntervalFromScaled (170521832987/102789888000:ℚ) (29993712957433,30145918931908)⟩,⟨powerIntervalFromScaled (619141251585241761/500000000000000000:ℚ) (13658329862675,13664501998844), powerIntervalFromScaled (10703648822234859/8000000000000000:ℚ) (15291240546623,15300654384689)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28368520714626,28505160783537), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28886361213115,29027915227274)⟩,⟨powerIntervalFromScaled (69069523403122453/62500000000000000:ℚ) (11569581608788,11572026261561), powerIntervalFromScaled (1199806368040912161/1000000000000000000:ℚ) (13043696550759,13048720225748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27792690573598,27923918088496), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28338890134306,28475250352166)⟩,⟨powerIntervalFromScaled (65470585021697453/62500000000000000:ℚ) (10700812557215,10701862974106), powerIntervalFromScaled (1144539880530112161/1000000000000000000:ℚ) (12176594732531,12180070206716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170521832987/102789888000:ℚ) (29993712957433,30145918931908), powerIntervalFromScaled (10750315417/6424368000:ℚ) (30562721819521,30720475708369)⟩,⟨powerIntervalFromScaled (79226974920666203/62500000000000000:ℚ) (14133104749166,14140191609091), powerIntervalFromScaled (1369062416150412161/1000000000000000000:ℚ) (15812579424822,15823082942423)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28886361213115,29027915227274), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29409255900135,29555815642022)⟩,⟨powerIntervalFromScaled (225851027159459519/200000000000000000:ℚ) (11940118095615,11943186641423), powerIntervalFromScaled (1225577112685058421/1000000000000000000:ℚ) (13454385662186,13460172179540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28338890134306,28475250352166), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28890825468350,29032422034059)⟩,⟨powerIntervalFromScaled (214901605583279519/200000000000000000:ℚ) (11105190795471,11106877921690), powerIntervalFromScaled (1173237751888758421/1000000000000000000:ℚ) (12624508606807,12628773020385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/6424368000:ℚ) (30562721819521,30720475708369), powerIntervalFromScaled (57829420119/34263296000:ℚ) (31137500502255,31300908610958)⟩,⟨powerIntervalFromScaled (259378239287579519/200000000000000000:ℚ) (14611478315069,14619510256362), powerIntervalFromScaled (1400086409578658421/1000000000000000000:ℚ) (16337979416729,16349606358435)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29409255900135,29555815642022), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29672600787608,29821697985394)⟩,⟨powerIntervalFromScaled (36483550518677469/31250000000000000:ℚ) (12534134679604,12538238027079), powerIntervalFromScaled (306118393469903379/250000000000000000:ℚ) (13436717484746,13442470805308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28890825468350,29032422034059), powerIntervalFromScaled (67337901299/41115955200:ℚ) (29168946763520,29313200581589)⟩,⟨powerIntervalFromScaled (1089482981854667/976562500000000:ℚ) (11730560385069,11733274002400), powerIntervalFromScaled (293405958374778379/250000000000000000:ℚ) (12630569141917,12634844390372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57829420119/34263296000:ℚ) (31137500502255,31300908610958), powerIntervalFromScaled (348459734399/205579776000:ℚ) (31427056162482,31593331452253)⟩,⟨powerIntervalFromScaled (41884314900302469/31250000000000000:ℚ) (15330300149479,15339794744468), powerIntervalFromScaled (350409230141378379/250000000000000000:ℚ) (16364379132654,16376063177064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29672600787608,29821697985394), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29937211884053,30088869691285)⟩,⟨powerIntervalFromScaled (1179569836236692673/1000000000000000000:ℚ) (12724022224835,12728465079675), powerIntervalFromScaled (1237091896184759491/1000000000000000000:ℚ) (13639177554883,13645313288621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (29168946763520,29313200581589), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29448505249825,29595442484883)⟩,⟨powerIntervalFromScaled (1129204433827892673/1000000000000000000:ℚ) (11939336094214,11942403305561), powerIntervalFromScaled (1187749175544559491/1000000000000000000:ℚ) (12852929938940,12857605621120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348459734399/205579776000:ℚ) (31427056162482,31593331452253), powerIntervalFromScaled (87485737021/51394944000:ℚ) (31718057433729,31887226728347)⟩,⟨powerIntervalFromScaled (1355015373724092673/1000000000000000000:ℚ) (15576471880895,15586478754201), powerIntervalFromScaled (1416927599890959491/1000000000000000000:ℚ) (16625441683670,16637693721809)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29937211884053,30088869691285), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30203090070457,30357331709583)⟩,⟨powerIntervalFromScaled (1191625109508386591/1000000000000000000:ℚ) (12914157806625,12918944734474), powerIntervalFromScaled (1249670196183972461/1000000000000000000:ℚ) (13841940484218,13848463576536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29448505249825,29595442484883), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29729502001617,29879148902225)⟩,⟨powerIntervalFromScaled (1142754446085586591/1000000000000000000:ℚ) (12148896376070,12152323839776), powerIntervalFromScaled (1201851915448172461/1000000000000000000:ℚ) (13076148399057,13081231676861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87485737021/51394944000:ℚ) (31718057433729,31887226728347), powerIntervalFromScaled (117142053923/68526592000:ℚ) (32010505360202,32182595565412)⟩,⟨powerIntervalFromScaled (1369709664475986591/1000000000000000000:ℚ) (15823485490755,15834012073196), powerIntervalFromScaled (1432196581766872461/1000000000000000000:ℚ) (16887426569459,16900254593352)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30203090070457,30357331709583), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30470236224826,30627084986999)⟩,⟨powerIntervalFromScaled (240727848163629831/200000000000000000:ℚ) (13104524400309,13109659890838), powerIntervalFromScaled (50488330497570803/40000000000000000:ℚ) (14044988706388,14051904024017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29729502001617,29879148902225), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30011938089342,30164320987739)⟩,⟨powerIntervalFromScaled (231256086786829831/200000000000000000:ℚ) (12359225024235,12363019337652), powerIntervalFromScaled (48637274500530803/40000000000000000:ℚ) (13300207945994,13305705918815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117142053923/68526592000:ℚ) (32010505360202,32182595565412), powerIntervalFromScaled (176454687727/102789888000:ℚ) (32304400982442,32479439085710)⟩,⟨powerIntervalFromScaled (276876153958529831/200000000000000000:ℚ) (16071325067085,16082378724492), powerIntervalFromScaled (57897746892414803/40000000000000000:ℚ) (17150317473972,17163729409167)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30470236224826,30627084986999), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30738651222211,30898130467095)⟩,⟨powerIntervalFromScaled (607806018297704003/500000000000000000:ℚ) (13295105160980,13300593628105), powerIntervalFromScaled (1274705885697745943/1000000000000000000:ℚ) (14248304833099,14255617164297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30011938089342,30164320987739), powerIntervalFromScaled (22841490749/13705318400:ℚ) (30295814579576,30450959891424)⟩,⟨powerIntervalFromScaled (584891111523504003/500000000000000000:ℚ) (12570306025477,12574473725042), powerIntervalFromScaled (1229988828130645943/1000000000000000000:ℚ) (13525092193360,13531011898136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176454687727/102789888000:ℚ) (32304400982442,32479439085710), powerIntervalFromScaled (354392589139/205579776000:ℚ) (32599745337350,32777758407628)⟩,⟨powerIntervalFromScaled (699514256178504003/500000000000000000:ℚ) (16319974864422,16331562897727), powerIntervalFromScaled (1462668679751045943/1000000000000000000:ℚ) (17414098245718,17428101951351)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30738651222211,30898130467095), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31008335934722,31170469090301)⟩,⟨powerIntervalFromScaled (245508661050855993/200000000000000000:ℚ) (13485883419602,13491729201714), powerIntervalFromScaled (257432571769654961/200000000000000000:ℚ) (14451871650338,14459585705091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (30295814579576,30450959891424), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30581132535050,30739066759187)⟩,⟨powerIntervalFromScaled (236651928198155993/200000000000000000:ℚ) (12782123554525,12786671115834), powerIntervalFromScaled (248804525147374961/200000000000000000:ℚ) (13750784939627,13757133350889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354392589139/205579776000:ℚ) (32599745337350,32777758407628), powerIntervalFromScaled (14828158451/8565824000:ℚ) (32896539458217,33077554645704)⟩,⟨powerIntervalFromScaled (282730543353635993/200000000000000000:ℚ) (16569419299832,16581548945155), powerIntervalFromScaled (295574282877714961/200000000000000000:ℚ) (17678752893895,17693356162751)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31008335934722,31170469090301), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31279291231558,31444101793945)⟩,⟨powerIntervalFromScaled (1239432857155050807/1000000000000000000:ℚ) (13676842679271,13683050039463), powerIntervalFromScaled (259915795376241847/200000000000000000:ℚ) (14655672114749,14663792524978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30581132535050,30739066759187), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30867893014685,31028642732875)⟩,⟨powerIntervalFromScaled (1196712517187850807/1000000000000000000:ℚ) (12994661969080,12999595806969), powerIntervalFromScaled (251606614154841847/200000000000000000:ℚ) (13977270163309,13984054193243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14828158451/8565824000:ℚ) (32896539458217,33077554645704), powerIntervalFromScaled (357359016509/205579776000:ℚ) (33194784374751,33378828910658)⟩,⟨powerIntervalFromScaled (1428253209504550807/1000000000000000000:ℚ) (16819642949103,16832321377846), powerIntervalFromScaled (298610337710501847/200000000000000000:ℚ) (17944265584677,17959476143257)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31279291231558,31444101793945), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31551517979021,31719029512271)⟩,⟨powerIntervalFromScaled (1251280504567480573/1000000000000000000:ℚ) (13867966611622,13874539737921), powerIntervalFromScaled (1311954036847101883/1000000000000000000:ℚ) (14859689350111,14868220669878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30867893014685,31028642732875), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31156097073620,31319688950304)⟩,⟨powerIntervalFromScaled (1210140682880180573/1000000000000000000:ℚ) (13207905805028,13213232273658), powerIntervalFromScaled (1272019980650401883/1000000000000000000:ℚ) (14204532018329,14211758516836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357359016509/205579776000:ℚ) (33194784374751,33378828910658), powerIntervalFromScaled (10554183241/6046464000:ℚ) (33494481113103,33681582309419)⟩,⟨powerIntervalFromScaled (1442829818886780573/1000000000000000000:ℚ) (17070630543059,17083864861999), powerIntervalFromScaled (1508209316561901883/1000000000000000000:ℚ) (18210620637618,18226446146209)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31551517979021,31719029512271), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31825017040544,31995253176462)⟩,⟨powerIntervalFromScaled (252617212326885191/200000000000000000:ℚ) (14059239053357,14066182058958), powerIntervalFromScaled (1324287837818634173/1000000000000000000:ℚ) (15063906643972,15072853349692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31156097073620,31319688950304), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31445745763241,31612206545294)⟩,⟨powerIntervalFromScaled (244708794218865191/200000000000000000:ℚ) (13421839771861,13427565164802), powerIntervalFromScaled (1285983174701834173/1000000000000000000:ℚ) (14432554829602,14440230584364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10554183241/6046464000:ℚ) (33494481113103,33681582309419), powerIntervalFromScaled (120108481293/68526592000:ℚ) (33795630695896,33985815945157)⟩,⟨powerIntervalFromScaled (291476475008525191/200000000000000000:ℚ) (17322366964020,17336164215407), powerIntervalFromScaled (1523344114688134173/1000000000000000000:ℚ) (18477802522221,18494250574971)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31825017040544,31995253176462), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32099789276707,32272773714664)⟩,⟨powerIntervalFromScaled (1274849344337088219/1000000000000000000:ℚ) (14250644002911,14257960926412), powerIntervalFromScaled (1336580180851968387/1000000000000000000:ℚ) (15268307444383,15277673935041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31445745763241,31612206545294), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31736840131213,31906196647700)⟩,⟨powerIntervalFromScaled (1236922216606788219/1000000000000000000:ℚ) (13636448748263,13642579298587), powerIntervalFromScaled (1299922474155568387/1000000000000000000:ℚ) (14661323088768,14669454825312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120108481293/68526592000:ℚ) (33795630695896,33985815945157), powerIntervalFromScaled (90452164391/51394944000:ℚ) (34098234142251,34291530917309)⟩,⟨powerIntervalFromScaled (1471910709872288219/1000000000000000000:ℚ) (17574837242390,17589204404048), powerIntervalFromScaled (1538455901116468387/1000000000000000000:ℚ) (18745795854594,18762873979583)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32099789276707,32272773714664), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32375835545259,32551592052007)⟩,⟨powerIntervalFromScaled (1286570170460752663/1000000000000000000:ℚ) (14442165617226,14449860422871), powerIntervalFromScaled (1348830868950280667/1000000000000000000:ℚ) (15472875356763,15482665954126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31736840131213,31906196647700), powerIntervalFromScaled (23434776223/13705318400:ℚ) (32029381221506,32201660383439)⟩,⟨powerIntervalFromScaled (1250275255911352663/1000000000000000000:ℚ) (13851717777899,13858259658270), powerIntervalFromScaled (1313837702093480667/1000000000000000000:ℚ) (14890821450094,14899415831866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90452164391/51394944000:ℚ) (34098234142251,34291530917309), powerIntervalFromScaled (363291871249/205579776000:ℚ) (34402292467812,34598728321607)⟩,⟨powerIntervalFromScaled (1486414657015152663/1000000000000000000:ℚ) (17828026553369,17842970538792), powerIntervalFromScaled (1553544495910280667/1000000000000000000:ℚ) (19014585394244,19032301053561)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (219/256:ℚ) (7115493822943,7126610189815)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32375835545259,32551592052007), powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32514336708959,32691488183639)⟩,⟨powerIntervalFromScaled (261246570006130453/200000000000000000:ℚ) (14765258710746,14773599329467), powerIntervalFromScaled (1347017614328594017/1000000000000000000:ℚ) (15442542801947,15452270265108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (32029381221506,32201660383439), powerIntervalFromScaled (5636212003/3289276416:ℚ) (32176194612761,32349945214589)⟩,⟨powerIntervalFromScaled (254317483531070453/200000000000000000:ℚ) (14197486400042,14204699101310), powerIntervalFromScaled (1312863317423594017/1000000000000000000:ℚ) (14874714841112,14883276585098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363291871249/205579776000:ℚ) (34402292467812,34598728321607), powerIntervalFromScaled (728066956183/411159552000:ℚ) (34554867526740,34752883277220)⟩,⟨powerIntervalFromScaled (301775708457190453/200000000000000000:ℚ) (18222408921166,18238261777456), powerIntervalFromScaled (1553157123686694017/1000000000000000000:ℚ) (19007669673830,19025368860432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7115493822943,7126610189815), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32514336708959,32691488183639), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32653156701139,32831709110624)⟩,⟨powerIntervalFromScaled (52483939037245123/40000000000000000:ℚ) (14862075828073,14870611978603), powerIntervalFromScaled (1353073788142940833/1000000000000000000:ℚ) (15543925009447,15553863827333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3289276416:ℚ) (32176194612761,32349945214589), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32323370074425,32498598874523)⟩,⟨powerIntervalFromScaled (51131370652453123/40000000000000000:ℚ) (14306688283558,14314115400761), powerIntervalFromScaled (1319762764532840833/1000000000000000000:ℚ) (14988880821878,14997674452069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728066956183/411159552000:ℚ) (34554867526740,34752883277220), powerIntervalFromScaled (60795847489/34263296000:ℚ) (34707806684774,34907409250105)⟩,⟨powerIntervalFromScaled (60646062308369123/40000000000000000:ℚ) (18350676261101,18366827399901), powerIntervalFromScaled (1560643802091040833/1000000000000000000:ℚ) (19141468637612,19159487170181)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (221/256:ℚ) (7257917582584,7268595638701)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32653156701139,32831709110624), powerIntervalFromScaled (11371381591/6578552832:ℚ) (32792295628233,32972254947764)⟩,⟨powerIntervalFromScaled (1317953408533226931/1000000000000000000:ℚ) (14958914642801,14967647285107), powerIntervalFromScaled (679559707840464189/500000000000000000:ℚ) (15645338492466,15655489690974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32323370074425,32498598874523), powerIntervalFromScaled (47166195183/27410636800:ℚ) (32470907735970,32647621502889)⟩,⟨powerIntervalFromScaled (1284974745861826931/1000000000000000000:ℚ) (14416048683488,14423691740802), powerIntervalFromScaled (663328035596714189/500000000000000000:ℚ) (15103218937862,15112246069454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60795847489/34263296000:ℚ) (34707806684774,34907409250105), powerIntervalFromScaled (731033383553/411159552000:ℚ) (34861110067903,35062306376197)⟩,⟨powerIntervalFromScaled (1523418406896726931/1000000000000000000:ℚ) (18479117053898,18495568183497), powerIntervalFromScaled (784062279262114189/500000000000000000:ℚ) (19275456171607,19293795861661)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7257917582584,7268595638701), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (32792295628233,32972254947764), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32931753596498,33113125809678)⟩,⟨powerIntervalFromScaled (66189881282117717/50000000000000000:ℚ) (15055773226402,15064703311202), powerIntervalFromScaled (170644309137173113/125000000000000000:ℚ) (15746781263967,15757145859473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47166195183/27410636800:ℚ) (32470907735970,32647621502889), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32618807726639,32797013239092)⟩,⟨powerIntervalFromScaled (64582941820802717/50000000000000000:ℚ) (14525565785648,14533426299700), powerIntervalFromScaled (166692902004848113/125000000000000000:ℚ) (15217727332726,15226989573218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (731033383553/411159552000:ℚ) (34861110067903,35062306376197), powerIntervalFromScaled (366258298619/205579776000:ℚ) (35014777801906,35217574791207)⟩,⟨powerIntervalFromScaled (76533953480467717/50000000000000000:ℚ) (18607729494380,18624482315033), powerIntervalFromScaled (196949921406285613/125000000000000000:ℚ) (19409630426474,19428293077346)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (223/256:ℚ) (7401870405790,7412092458746)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32931753596498,33113125809678), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33071530712019,33254321810799)⟩,⟨powerIntervalFromScaled (664815552584736163/500000000000000000:ℚ) (15152649659546,15161778128323), powerIntervalFromScaled (1371178936659576241/1000000000000000000:ℚ) (15848251346075,15858830345444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32618807726639,32797013239092), powerIntervalFromScaled (142091871023/82231910400:ℚ) (32767070175453,32946774222298)⟩,⟨powerIntervalFromScaled (649168259091786163/500000000000000000:ℚ) (14635237785234,14643317265108), powerIntervalFromScaled (1340424177809476241/1000000000000000000:ℚ) (15332404159438,15341903108637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366258298619/205579776000:ℚ) (35014777801906,35217574791207), powerIntervalFromScaled (244666603641/137053184000:ℚ) (35168810012347,35373214630620)⟩,⟨powerIntervalFromScaled (768966762855136163/500000000000000000:ℚ) (18736511785705,18753567989638), powerIntervalFromScaled (1583068218641676241/1000000000000000000:ℚ) (19543989561144,19562976967988)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7401870405790,7412092458746), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33071530712019,33254321810799), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33211627080713,33395843065378)⟩,⟨powerIntervalFromScaled (1335453825130133433/1000000000000000000:ℚ) (15249542032007,15258869817026), powerIntervalFromScaled (137719278274726749/100000000000000000:ℚ) (15949746770006,15960541170611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142091871023/82231910400:ℚ) (32767070175453,32946774222298), powerIntervalFromScaled (296642737/171316480:ℚ) (32915695211207,33096904591435)⟩,⟨powerIntervalFromScaled (1305007771473533433/1000000000000000000:ℚ) (14745062886714,14753362833959), powerIntervalFromScaled (134729893535296749/100000000000000000:ℚ) (15447247580181,15456984830206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (244666603641/137053184000:ℚ) (35168810012347,35373214630620), powerIntervalFromScaled (22983844519/12848736000:ℚ) (35323206824581,35529226029696)⟩,⟨powerIntervalFromScaled (1545181755162933433/1000000000000000000:ℚ) (18865462139262,18882823410680), powerIntervalFromScaled (159053107917906749/100000000000000000:ℚ) (19678531742750,19697845692544)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (225/256:ℚ) (7547354774177,7557102966478)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33211627080713,33395843065378), powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33352042808320,33537689687485)⟩,⟨powerIntervalFromScaled (670632881822271209/500000000000000000:ℚ) (15346448442603,15355976466927), powerIntervalFromScaled (43224874620347859/31250000000000000:ℚ) (16051265575981,16062276365716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32915695211207,33096904591435), powerIntervalFromScaled (142685156497/82231910400:ℚ) (33064682962475,33247404485194)⟩,⟨powerIntervalFromScaled (655836288346971209/500000000000000000:ℚ) (14855039303723,14863561212358), powerIntervalFromScaled (10579433340797121/7812500000000000:ℚ) (15562255766230,15572232901519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/12848736000:ℚ) (35323206824581,35529226029696), powerIntervalFromScaled (736966238293/411159552000:ℚ) (35477968363753,35685609123470)⟩,⟨powerIntervalFromScaled (776211869015671209/500000000000000000:ℚ) (18994578774604,19012246789698), powerIntervalFromScaled (6242140357225123/3906250000000000:ℚ) (19813255146529,19832897418083)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7547354774177,7557102966478), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33352042808320,33537689687485), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33492778000413,33679861791004)⟩,⟨powerIntervalFromScaled (336766724733741179/250000000000000000:ℚ) (15443366999085,15453096176588), powerIntervalFromScaled (1389188528571233887/1000000000000000000:ℚ) (16152805813131,16164033970423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142685156497/82231910400:ℚ) (33064682962475,33247404485194), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33214033557607,33398274042028)⟩,⟨powerIntervalFromScaled (329582728587616179/250000000000000000:ℚ) (14965165258955,14973910615476), powerIntervalFromScaled (1361029753673633887/1000000000000000000:ℚ) (15677426897852,15687645495166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736966238293/411159552000:ℚ) (35477968363753,35685609123470), powerIntervalFromScaled (123074908663/68526592000:ℚ) (35633094754797,35842364046756)⟩,⟨powerIntervalFromScaled (389914863619566179/250000000000000000:ℚ) (19123859919351,19141836346304), powerIntervalFromScaled (1605438754146433887/1000000000000000000:ℚ) (19948157955744,19968130319706)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (227/256:ℚ) (7694373151181,7703629461244)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33492778000413,33679861791004), powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33633832762395,33822359489642)⟩,⟨powerIntervalFromScaled (338214302331568841/250000000000000000:ℚ) (15540295818074,15550227053460), powerIntervalFromScaled (69758519080862827/50000000000000000:ℚ) (16254365539439,16265812033266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33214033557607,33398274042028), powerIntervalFromScaled (47759480657/27410636800:ℚ) (33363747124733,33549513400155)⟩,⟨powerIntervalFromScaled (331245691261418841/250000000000000000:ℚ) (15075438984057,15084409267444), powerIntervalFromScaled (68394288633427827/50000000000000000:ℚ) (15792759164208,15803220792637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123074908663/68526592000:ℚ) (35633094754797,35842364046756), powerIntervalFromScaled (739932665663/411159552000:ℚ) (35788586122441,35999490934144)⟩,⟨powerIntervalFromScaled (391722221191168841/250000000000000000:ℚ) (19253303809108,19271590308104), powerIntervalFromScaled (80644176303372827/50000000000000000:ℚ) (20083238361605,20103542580462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7694373151181,7703629461244), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33633832762395,33822359489642), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33775207199497,33965182896923)⟩,⟨powerIntervalFromScaled (679318336622209271/500000000000000000:ℚ) (15637233024980,15647367213796), powerIntervalFromScaled (1401141523806769811/1000000000000000000:ℚ) (16355942821650,16367608611552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47759480657/27410636800:ℚ) (33363747124733,33549513400155), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33513823791763,33701122697558)⟩,⟨powerIntervalFromScaled (665814054739109271/500000000000000000:ℚ) (15185858719530,15195055401254), powerIntervalFromScaled (1374735503870269811/1000000000000000000:ℚ) (15908250763255,15918956984223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739932665663/411159552000:ℚ) (35788586122441,35999490934144), powerIntervalFromScaled (185353969837/102789888000:ℚ) (35944442591203,36156989920004)⟩,⟨powerIntervalFromScaled (787056004624509271/500000000000000000:ℚ) (19382908687394,19401506910621), powerIntervalFromScaled (1620322226114869811/1000000000000000000:ℚ) (20218494563187,20239132391277)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (229/256:ℚ) (7842927982345,7851674225489)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33775207199497,33965182896923), powerIntervalFromScaled (1443682839347/822319104000:ℚ) (33916901416785,34108332126192)⟩,⟨powerIntervalFromScaled (1364405269215530959/1000000000000000000:ℚ) (15734176753915,15744514782568), powerIntervalFromScaled (703550966032083289/500000000000000000:ℚ) (16457535735186,16469421771283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33513823791763,33701122697558), powerIntervalFromScaled (28774345489/16446382080:ℚ) (33664263686384,33853102071986)⟩,⟨powerIntervalFromScaled (1338266928442130959/1000000000000000000:ℚ) (15296422714634,15305847258662), powerIntervalFromScaled (690789463321783289/500000000000000000:ℚ) (16023899901634,16034852268906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185353969837/102789888000:ℚ) (35944442591203,36156989920004), powerIntervalFromScaled (14566648883/8061952000:ℚ) (36100664285395,36314861138483)⟩,⟨powerIntervalFromScaled (1581328808386130959/1000000000000000000:ℚ) (19512672805549,19531584397211), powerIntervalFromScaled (813877416646633289/500000000000000000:ℚ) (20353924767341,20374897950855)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7842927982345,7851674225489), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (1443682839347/822319104000:ℚ) (33916901416785,34108332126192), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34058915519152,34251807290614)⟩,⟨powerIntervalFromScaled (685081487932700697/500000000000000000:ℚ) (15831125147626,15841667893399), powerIntervalFromScaled (282610316684067339/200000000000000000:ℚ) (16559142364088,16571249587092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28774345489/16446382080:ℚ) (33664263686384,33853102071986), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33815066936070,34005451660953)⟩,⟨powerIntervalFromScaled (672449601412650697/500000000000000000:ℚ) (15407129227275,15416783090080), powerIntervalFromScaled (277683204090847339/200000000000000000:ℚ) (16139704794589,16150904854274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14566648883/8061952000:ℚ) (36100664285395,36314861138483), powerIntervalFromScaled (372191153359/205579776000:ℚ) (36257251329123,36473104723510)⟩,⟨powerIntervalFromScaled (794269631363200697/500000000000000000:ℚ) (19642594422664,19661821018985), powerIntervalFromScaled (327036265341987339/200000000000000000:ℚ) (20489527188638,20510837465626)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (231/256:ℚ) (7993021695606,8001239525025)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34058915519152,34251807290614), powerIntervalFromScaled (289849574893/164463820800:ℚ) (34201249611328,34395608503176)⟩,⟨powerIntervalFromScaled (55036390876706231/40000000000000000:ℚ) (15928076357404,15938824688472), powerIntervalFromScaled (1418990455011175457/1000000000000000000:ℚ) (16660760800925,16673090142157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33815066936070,34005451660953), powerIntervalFromScaled (144465012919/82231910400:ℚ) (33966233668071,34158171601744)⟩,⟨powerIntervalFromScaled (54060996544378231/40000000000000000:ℚ) (15517976523924,15527861154490), powerIntervalFromScaled (1395246764867975457/1000000000000000000:ℚ) (16255663665866,16267112956426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372191153359/205579776000:ℚ) (36257251329123,36473104723510), powerIntervalFromScaled (745865520403/411159552000:ℚ) (36414203846287,36631720808795)⟩,⟨powerIntervalFromScaled (63829734116590231/40000000000000000:ℚ) (19772671805494,19792215034725), powerIntervalFromScaled (1642601685573075457/1000000000000000000:ℚ) (20625300049272,20646949149650)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7993021695606,8001239525025), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (289849574893/164463820800:ℚ) (34201249611328,34395608503176), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34343903797872,34539735876687)⟩,⟨powerIntervalFromScaled (172705704524302359/125000000000000000:ℚ) (16025028543031,16035983318477), powerIntervalFromScaled (712459262038453493/500000000000000000:ℚ) (16762389146729,16774941528132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (33966233668071,34158171601744), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34117764009425,34311262031411)⟩,⟨powerIntervalFromScaled (169768005233589859/125000000000000000:ℚ) (15628962879514,15639079719341), powerIntervalFromScaled (701035569774653493/500000000000000000:ℚ) (16371774747616,16383474799869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745865520403/411159552000:ℚ) (36414203846287,36631720808795), powerIntervalFromScaled (31139530587/17131648000:ℚ) (36571521960584,36790709527829)⟩,⟨powerIntervalFromScaled (200367632461289859/125000000000000000:ℚ) (19902903228396,19922764710824), powerIntervalFromScaled (825007944595553493/500000000000000000:ℚ) (20761241578992,20783231224547)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (233/256:ℚ) (8144656701574,8152327609301)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34343903797872,34539735876687), powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34486878183180,34684189523777)⟩,⟨powerIntervalFromScaled (1387370547613935531/1000000000000000000:ℚ) (16121979872686,16133141942515), powerIntervalFromScaled (44713617748787339/31250000000000000:ℚ) (16864025510920,16876801845074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34117764009425,34311262031411), powerIntervalFromScaled (48352766131/27410636800:ℚ) (34269658086950,34464723086774)⟩,⟨powerIntervalFromScaled (1364756568769235531/1000000000000000000:ℚ) (15740086577350,15750437060466), powerIntervalFromScaled (11006946283288241/7812500000000000:ℚ) (16488036280310,16499988617437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31139530587/17131648000:ℚ) (36571521960584,36790709527829), powerIntervalFromScaled (748831947773/411159552000:ℚ) (36729205795503,36950071013885)⟩,⟨powerIntervalFromScaled (1610132363885135531/1000000000000000000:ℚ) (20033286973242,20053468321196), powerIntervalFromScaled (51794497405374839/31250000000000000:ℚ) (20897350015032,20919681919429)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8144656701574,8152327609301), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34486878183180,34684189523777), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34630172871479,34828969556901)⟩,⟨powerIntervalFromScaled (1393084485191032367/1000000000000000000:ℚ) (16218928522888,16230298728046), powerIntervalFromScaled (718371082055150797/500000000000000000:ℚ) (16965668011235,16978669201375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (34269658086950,34464723086774), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34421916027250,34618554904426)⟩,⟨powerIntervalFromScaled (1371362475568032367/1000000000000000000:ℚ) (15851345909017,15861931461980), powerIntervalFromScaled (707850349431400797/500000000000000000:ℚ) (16604446512648,16616652650199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748831947773/411159552000:ℚ) (36729205795503,36950071013885), powerIntervalFromScaled (375157580729/205579776000:ℚ) (36887255474333,37109805400021)⟩,⟨powerIntervalFromScaled (1617317246423332367/1000000000000000000:ℚ) (20163821329347,20184324147206), powerIntervalFromScaled (832412874211150797/500000000000000000:ℚ) (21033623602036,21056299470822)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (235/256:ℚ) (8297835393808,8304940711657)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34630172871479,34828969556901), powerIntervalFromScaled (1460377944701/822319104000:ℚ) (34773787966833,34974076088337)⟩,⟨powerIntervalFromScaled (1398787428035051767/1000000000000000000:ℚ) (16315872678412,16327451850799), powerIntervalFromScaled (144263769007176107/100000000000000000:ℚ) (17067314773654,17080541713681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34421916027250,34618554904426), powerIntervalFromScaled (145651583867/82231910400:ℚ) (34574537956714,34772757620728)⟩,⟨powerIntervalFromScaled (1377961743612151767/1000000000000000000:ℚ) (15962739174288,15973561216195), powerIntervalFromScaled (142250584331086107/100000000000000000:ℚ) (16721003701457,16733465147357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375157580729/205579776000:ℚ) (36887255474333,37109805400021), powerIntervalFromScaled (250599458381/137053184000:ℚ) (37045671120161,37269912819077)⟩,⟨powerIntervalFromScaled (1624495688320451767/1000000000000000000:ℚ) (20294504593397,20315330477596), powerIntervalFromScaled (167222136314576107/100000000000000000:ℚ) (21170060591974,21193082122588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8297835393808,8304940711657), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (1460377944701/822319104000:ℚ) (34773787966833,34974076088337), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34917723573139,35119509230187)⟩,⟨powerIntervalFromScaled (1404479355350339121/1000000000000000000:ℚ) (16412810532233,16424599494722), powerIntervalFromScaled (90532645218397853/62500000000000000:ℚ) (17168963932344,17182417506841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (34574537956714,34772757620728), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34727524001517,34927331371815)⟩,⟨powerIntervalFromScaled (1384554354338439121/1000000000000000000:ℚ) (16074264681041,16085324623538), powerIntervalFromScaled (89331533603572853/62500000000000000:ℚ) (16837706111633,16850424366187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250599458381/137053184000:ℚ) (37045671120161,37269912819077), powerIntervalFromScaled (188320397207/102789888000:ℚ) (37204452855870,37430393403679)⟩,⟨powerIntervalFromScaled (1631667670683139121/1000000000000000000:ℚ) (20425335069390,20446485608429), powerIntervalFromScaled (104975671302722853/62500000000000000:ℚ) (21306659244098,21330028125871)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (237/256:ℚ) (8452560149075,8459081049577)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34917723573139,35119509230187), powerIntervalFromScaled (1465942979819/822319104000:ℚ) (35061979794132,35265269094379)⟩,⟨powerIntervalFromScaled (1410160246434151287/1000000000000000000:ℚ) (16509740285441,16521739851893), powerIntervalFromScaled (11362469079112003/7812500000000000:ℚ) (17270613629570,17284294713820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34727524001517,34927331371815), powerIntervalFromScaled (8602639373/4837171200:ℚ) (34880874287622,35082276293596)⟩,⟨powerIntervalFromScaled (1391140289271951287/1000000000000000000:ℚ) (16185920745166,16197219992451), powerIntervalFromScaled (44878023814001137/31250000000000000:ℚ) (16954552016027,16967528571927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188320397207/102789888000:ℚ) (37204452855870,37430393403679), powerIntervalFromScaled (754764802513/411159552000:ℚ) (37363600804143,37591247286239)⟩,⟨powerIntervalFromScaled (1638833174707251287/1000000000000000000:ℚ) (20556311068543,20577787842993), powerIntervalFromScaled (3294909885375657/1953125000000000:ℚ) (21443417824845,21467135739012)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8452560149075,8459081049577), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (1465942979819/822319104000:ℚ) (35061979794132,35265269094379), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35206556733382,35411355792665)⟩,⟨powerIntervalFromScaled (1415830080676931053/1000000000000000000:ℚ) (16606660147189,16618871122470), powerIntervalFromScaled (58410352952618453/40000000000000000:ℚ) (17372262015654,17386171475651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (34880874287622,35082276293596), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35034588940778,35237592521751)⟩,⟨powerIntervalFromScaled (1397719530025931053/1000000000000000000:ℚ) (16297705690489,16309245639321), powerIntervalFromScaled (57715299868962453/40000000000000000:ℚ) (17071539695383,17084776037714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (754764802513/411159552000:ℚ) (37363600804143,37591247286239), powerIntervalFromScaled (126041336033/68526592000:ℚ) (37523115087462,37752474598954)⟩,⟨powerIntervalFromScaled (1645992181678031053/1000000000000000000:ℚ) (20687430909238,20709235491749), powerIntervalFromScaled (67774828177774453/40000000000000000:ℚ) (21580334607791,21604403227495)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (239/256:ℚ) (8608833327614,8614750824938)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35206556733382,35411355792665), powerIntervalFromScaled (1471508014937/822319104000:ℚ) (35351454494297,35557769436626)⟩,⟨powerIntervalFromScaled (710744418780383339/500000000000000000:ℚ) (16703568334614,16715991514610), powerIntervalFromScaled (9163191540670171/6250000000000000:ℚ) (17473907248883,17488045941350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35034588940778,35237592521751), powerIntervalFromScaled (9789210321/5482127360:ℚ) (35188668086524,35393280191737)⟩,⟨powerIntervalFromScaled (702146029150183339/500000000000000000:ℚ) (16409617848675,16421399888382), powerIntervalFromScaled (4530192881307273/3125000000000000:ℚ) (17188667438235,17202165044482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126041336033/68526592000:ℚ) (37523115087462,37752474598954), powerIntervalFromScaled (757731229883/411159552000:ℚ) (37682995828110,37914075473811)⟩,⟨powerIntervalFromScaled (826572336484383339/500000000000000000:ℚ) (20818692916950,20840826872259), powerIntervalFromScaled (2658970703477699/1562500000000000:ℚ) (21717407873565,21741828863863)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8608833327614,8614750824938), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (1471508014937/822319104000:ℚ) (35351454494297,35557769436626), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35496673180122,35704510137666)⟩,⟨powerIntervalFromScaled (285427299331870717/200000000000000000:ℚ) (16800463072786,16813099244419), powerIntervalFromScaled (735975744122448417/500000000000000000:ℚ) (17575547495464,17589916267868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (35188668086524,35393280191737), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35343111850187,35549339438783)⟩,⟨powerIntervalFromScaled (282171571176410717/200000000000000000:ℚ) (16521655559165,16533681071650), powerIntervalFromScaled (728217209178298417/500000000000000000:ℚ) (17305933540845,17319693880897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757731229883/411159552000:ℚ) (37682995828110,37914075473811), powerIntervalFromScaled (47450902723/25697472000:ℚ) (37843243148172,38076050042580)⟩,⟨powerIntervalFromScaled (332058126008130717/200000000000000000:ℚ) (20950095424184,20972560309123), powerIntervalFromScaled (854552739368148417/500000000000000000:ℚ) (21854635909796,21879410927664)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (241/256:ℚ) (8766657273385,8771952224245)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35496673180122,35704510137666), powerIntervalFromScaled (295414610011/164463820800:ℚ) (35642212893940,35851578007019)⟩,⟨powerIntervalFromScaled (286554607527263119/200000000000000000:ℚ) (16897342594623,16910192535869), powerIntervalFromScaled (1477781327168064937/1000000000000000000:ℚ) (17677180929451,17691780620017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35343111850187,35549339438783), powerIntervalFromScaled (147431440289/82231910400:ℚ) (35497920356884,35705770397898)⟩,⟨powerIntervalFromScaled (283483380928563119/200000000000000000:ℚ) (16633817169073,16646087528822), powerIntervalFromScaled (1463200566255964937/1000000000000000000:ℚ) (17423336307115,17437360843273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47450902723/25697472000:ℚ) (37843243148172,38076050042580), powerIntervalFromScaled (253565885751/137053184000:ℚ) (38003857169533,38238398436825)⟩,⟨powerIntervalFromScaled (333486006888263119/200000000000000000:ℚ) (21081636770402,21104434133903), powerIntervalFromScaled (1716463370148664937/1000000000000000000:ℚ) (21992017011045,22017147705388)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8766657273385,8771952224245), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (295414610011/164463820800:ℚ) (35642212893940,35851578007019), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35788073738672,35998973155747)⟩,⟨powerIntervalFromScaled (1438398440245304927/1000000000000000000:ℚ) (16994205140847,17007269620752), powerIntervalFromScaled (296720028302469387/200000000000000000:ℚ) (17778805732686,17793637170415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (35497920356884,35705770397898), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35653093731524,35862573203865)⟩,⟨powerIntervalFromScaled (1423969186539704927/1000000000000000000:ℚ) (16746101033124,16758617607214), powerIntervalFromScaled (293992029264829387/200000000000000000:ℚ) (17540874048506,17555164235490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253565885751/137053184000:ℚ) (38003857169533,38238398436825), powerIntervalFromScaled (381090435469/205579776000:ℚ) (38164838013882,38401120787895)⟩,⟨powerIntervalFromScaled (1674562867804604927/1000000000000000000:ℚ) (21213315301963,21236446685069), powerIntervalFromScaled (344762980945429387/200000000000000000:ℚ) (22129549478734,22155037490390)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (243/256:ℚ) (8926034314321,8930687418870)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35788073738672,35998973155747), powerIntervalFromScaled (1482638085173/822319104000:ℚ) (35934255817080,36146695694739)⟩,⟨powerIntervalFromScaled (144401268432864897/100000000000000000:ℚ) (17091048959908,17104328738604), powerIntervalFromScaled (1489407909608037711/1000000000000000000:ℚ) (17880420094733,17895484099413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35653093731524,35862573203865), powerIntervalFromScaled (148024725763/82231910400:ℚ) (35808632098807,36019747991246)⟩,⟨powerIntervalFromScaled (143051468361384897/100000000000000000:ℚ) (16858505513569,16871269661676), powerIntervalFromScaled (1476713139258737711/1000000000000000000:ℚ) (17658545083968,17673102368922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381090435469/205579776000:ℚ) (38164838013882,38401120787895), powerIntervalFromScaled (763664084623/411159552000:ℚ) (38326185802710,38564217226933)⟩,⟨powerIntervalFromScaled (168168911184964897/100000000000000000:ℚ) (21345129372060,21368596307928), powerIntervalFromScaled (1731160062827437711/1000000000000000000:ℚ) (22267231621096,22293078582841)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8926034314321,8930687418870), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (1482638085173/822319104000:ℚ) (35934255817080,36146695694739), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36080759231764,36294745734715)⟩,⟨powerIntervalFromScaled (724807874908543219/500000000000000000:ℚ) (17187872307933,17201368136654), powerIntervalFromScaled (1495204609879835151/1000000000000000000:ℚ) (17982022212821,17997319595048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (35808632098807,36019747991246), powerIntervalFromScaled (1483213685/822319104:ℚ) (35964535583225,36177294894383)⟩,⟨powerIntervalFromScaled (718526688994893219/500000000000000000:ℚ) (16971028980111,16984042054516), powerIntervalFromScaled (1483459525846635151/1000000000000000000:ℚ) (17776347739861,17791173562359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763664084623/411159552000:ℚ) (38326185802710,38564217226933), powerIntervalFromScaled (63762274859/34263296000:ℚ) (38487900657312,38727687884870)⟩,⟨powerIntervalFromScaled (844404374190043219/500000000000000000:ℚ) (21477077340651,21500881354565), powerIntervalFromScaled (1738498824895335151/1000000000000000000:ℚ) (22405061753098,22431269289657)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (245/256:ℚ) (9086966762566,9090958565279)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36080759231764,36294745734715), powerIntervalFromScaled (1488203120291/822319104000:ℚ) (36227584085165,36443123386223)⟩,⟨powerIntervalFromScaled (1455207616728452449/1000000000000000000:ℚ) (17284673448653,17298386069753), powerIntervalFromScaled (1500990220845750761/1000000000000000000:ℚ) (18083610291784,18099141852975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35964535583225,36177294894383), powerIntervalFromScaled (49539337079/27410636800:ℚ) (36120804309064,36335214047396)⟩,⟨powerIntervalFromScaled (1443585251874552449/1000000000000000000:ℚ) (17083669809823,17096933155419), powerIntervalFromScaled (1490199286963050761/1000000000000000000:ℚ) (17894280349883,17909376141937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63762274859/34263296000:ℚ) (38487900657312,38727687884870), powerIntervalFromScaled (766630511993/411159552000:ℚ) (38649982698790,38891532892430)⟩,⟨powerIntervalFromScaled (1695921759283252449/1000000000000000000:ℚ) (21609157574398,21633300183774), powerIntervalFromScaled (1745831171466450761/1000000000000000000:ℚ) (22543038196392,22569607924441)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9086966762566,9090958565279), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1488203120291/822319104000:ℚ) (36227584085165,36443123386223), powerIntervalFromScaled (29819712757/16446382080:ℚ) (36374730479564,36591828759643)⟩,⟨powerIntervalFromScaled (730394132583820109/500000000000000000:ℚ) (17381450653356,17395380800324), powerIntervalFromScaled (753382360558247373/500000000000000000:ℚ) (18185182544002,18200949076407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (36120804309064,36335214047396), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36277438400402,36493505584183)⟩,⟨powerIntervalFromScaled (725055143778770109/500000000000000000:ℚ) (17196426387085,17209941341387), powerIntervalFromScaled (748466201785247373/500000000000000000:ℚ) (18012341254987,18027708441054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (766630511993/411159552000:ℚ) (38649982698790,38891532892430), powerIntervalFromScaled (22591580167/12092928000:ℚ) (38812432048047,39055752380129)⟩,⟨powerIntervalFromScaled (851514063265070109/500000000000000000:ℚ) (21741368446621,21765851161014), powerIntervalFromScaled (876578541582547373/500000000000000000:ℚ) (22681159279248,22708092807423)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (247/256:ℚ) (9249456914710,9252767805257)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (36374730479564,36591828759643), powerIntervalFromScaled (1493768155409/822319104000:ℚ) (36522198517086,36740861965184)⟩,⟨powerIntervalFromScaled (1466357675325373367/1000000000000000000:ℚ) (17478202200820,17492350598298), powerIntervalFromScaled (756264044697362467/500000000000000000:ℚ) (18286737189342,18302739476067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36277438400402,36493505584183), powerIntervalFromScaled (149211296711/82231910400:ℚ) (36434437981113,36652169638428)⟩,⟨powerIntervalFromScaled (1456628467409173367/1000000000000000000:ℚ) (17309297103500,17323064996652), powerIntervalFromScaled (751829428359562467/500000000000000000:ℚ) (18130528803332,18146168800318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22591580167/12092928000:ℚ) (38812432048047,39055752380129), powerIntervalFromScaled (256532313121/137053184000:ℚ) (38975248825797,39220346478275)⟩,⟨powerIntervalFromScaled (1710127832173673367/1000000000000000000:ℚ) (21873708337212,21898532658326), powerIntervalFromScaled (880238270351912467/500000000000000000:ℚ) (22819423336499,22846722265402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9249456914710,9252767805257), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (1493768155409/822319104000:ℚ) (36522198517086,36740861965184), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36669988299695,36890223112888)⟩,⟨powerIntervalFromScaled (1471915827477929311/1000000000000000000:ℚ) (17574926377260,17589293741060), powerIntervalFromScaled (151828030447386801/100000000000000000:ℚ) (18388272455094,18404511270112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (36434437981113,36652169638428), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36591803174867,36811206343592)⟩,⟨powerIntervalFromScaled (1463139773880629311/1000000000000000000:ℚ) (17422280357832,17436302512613), powerIntervalFromScaled (151037862754426801/100000000000000000:ℚ) (18248841350181,18264755567449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (256532313121/137053184000:ℚ) (38975248825797,39220346478275), powerIntervalFromScaled (96385019131/51394944000:ℚ) (39138433152556,39385315316973)⟩,⟨powerIntervalFromScaled (1717220858349029311/1000000000000000000:ℚ) (22006175632602,22031343054294), powerIntervalFromScaled (176778952488236801/100000000000000000:ℚ) (22957828709475,22985494631680)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (249/256:ℚ) (9413507052021,9416117266125)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36669988299695,36890223112888), powerIntervalFromScaled (88196070031/48371712000:ℚ) (36818099929199,37039912312629)⟩,⟨powerIntervalFromScaled (11819701615886799/8000000000000000:ℚ) (17671621476265,17686208513384), powerIntervalFromScaled (1524021345238357823/1000000000000000000:ℚ) (18489786575936,18506262684102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36591803174867,36811206343592), powerIntervalFromScaled (29960916437/16446382080:ℚ) (36749534105129,36970615832922)⟩,⟨powerIntervalFromScaled (11757153516024399/8000000000000000:ℚ) (17535374555927,17549652287762), powerIntervalFromScaled (1517091697267657823/1000000000000000000:ℚ) (18367277257863,18383467097242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96385019131/51394944000:ℚ) (39138433152556,39385315316973), powerIntervalFromScaled (772563366733/411159552000:ℚ) (39301985148650,39550659026120)⟩,⟨powerIntervalFromScaled (13794457498175599/8000000000000000:ℚ) (22138768725678,22164280733971), powerIntervalFromScaled (1775096016587457823/1000000000000000000:ℚ) (23096373745960,23124408246022)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9413507052021,9416117266125), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (88196070031/48371712000:ℚ) (36818099929199,37039912312629), powerIntervalFromScaled (751057854043/411159552000:ℚ) (36966533507248,37189929674113)⟩,⟨powerIntervalFromScaled (1482998279293877449/1000000000000000000:ℚ) (17768285798749,17783093207385), powerIntervalFromScaled (1529751190661943851/1000000000000000000:ℚ) (18591277793855,18607991950925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (36749534105129,36970615832922), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36907630895161,37130398239446)⟩,⟨powerIntervalFromScaled (1476141696886877449/1000000000000000000:ℚ) (17648578110651,17663112727616), powerIntervalFromScaled (1523798047195243851/1000000000000000000:ℚ) (18485834895683,18502301751472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772563366733/411159552000:ℚ) (39301985148650,39550659026120), powerIntervalFromScaled (129007763403/68526592000:ℚ) (39465904934214,39716377735407)⟩,⟨powerIntervalFromScaled (1731386801238977449/1000000000000000000:ℚ) (22271486015747,22297344088834), powerIntervalFromScaled (1782395996791343851/1000000000000000000:ℚ) (23235056800117,23263461454574)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (251/256:ℚ) (9579119440673,9581009060955)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (36966533507248,37189929674113), powerIntervalFromScaled (300979645129/164463820800:ℚ) (37115289135337,37340275306880)⟩,⟨powerIntervalFromScaled (297704507985993121/200000000000000000:ℚ) (17864917652891,17879946122465), powerIntervalFromScaled (767734909903550909/500000000000000000:ℚ) (18692744358100,18709697310744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36907630895161,37130398239446), powerIntervalFromScaled (50132622553/27410636800:ℚ) (37066093668023,37290553695979)⟩,⟨powerIntervalFromScaled (296526455744253121/200000000000000000:ℚ) (17761889441820,17776682244649), powerIntervalFromScaled (765248829358500909/500000000000000000:ℚ) (18604512639861,18621257898836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129007763403/68526592000:ℚ) (39465904934214,39716377735407), powerIntervalFromScaled (775529794103/411159552000:ℚ) (39630192629188,39882471574325)⟩,⟨powerIntervalFromScaled (347691936525313121/200000000000000000:ℚ) (22404325908472,22430531516724), powerIntervalFromScaled (894844723275800909/500000000000000000:ℚ) (23373876232443,23402652609829)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9579119440673,9581009060955), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (300979645129/164463820800:ℚ) (37115289135337,37340275306880), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37264366914803,37490949320301)⟩,⟨powerIntervalFromScaled (93377216531535261/62500000000000000:ℚ) (17961515354082,17976765565247), powerIntervalFromScaled (1541177211824846463/1000000000000000000:ℚ) (18794184525133,18811377010954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (37066093668023,37290553695979), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37224922546572,37451082335118)⟩,⟨powerIntervalFromScaled (93069744860822761/62500000000000000:ℚ) (17875306976127,17890359258223), powerIntervalFromScaled (1537190513306546463/1000000000000000000:ℚ) (18723308873473,18740333914893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (775529794103/411159552000:ℚ) (39630192629188,39882471574325), powerIntervalFromScaled (194253251947/102789888000:ℚ) (39794848353326,40048940672159)⟩,⟨powerIntervalFromScaled (109095363368104011/62500000000000000:ℚ) (22537286815805,22563841421782), powerIntervalFromScaled (1796976347010646463/1000000000000000000:ℚ) (23512830409718,23541980070567)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (253/256:ℚ) (9746296331958,9747445288778)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37264366914803,37490949320301), powerIntervalFromScaled (1510463260763/822319104000:ℚ) (37413766946831,37641951823586)⟩,⟨powerIntervalFromScaled (749768516855046859/500000000000000000:ℚ) (18058077224869,18073549849533), powerIntervalFromScaled (309374669190768001/200000000000000000:ℚ) (18895596558580,18913029306127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37224922546572,37451082335118), powerIntervalFromScaled (150991153133/82231910400:ℚ) (37384117653466,37611984289247)⟩,⟨powerIntervalFromScaled (747796298443496859/500000000000000000:ℚ) (17988829147082,18004142194524), powerIntervalFromScaled (308775318503988001/200000000000000000:ℚ) (18842221986375,18859528181992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194253251947/102789888000:ℚ) (39794848353326,40048940672159), powerIntervalFromScaled (259498740491/137053184000:ℚ) (39959872226188,40215785157991)⟩,⟨powerIntervalFromScaled (876292588781196859/500000000000000000:ℚ) (22670367155953,22697272214409), powerIntervalFromScaled (360851335878868001/200000000000000000:ℚ) (23651917704940,23681442201789)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9746296331958,9747445288778), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (1510463260763/822319104000:ℚ) (37413766946831,37641951823586), powerIntervalFromScaled (756622889161/411159552000:ℚ) (37563489332447,37793282925775)⟩,⟨powerIntervalFromScaled (75251361416020891/50000000000000000:ℚ) (18154601594909,18170297296251), powerIntervalFromScaled (776279100759464149/500000000000000000:ℚ) (18996978729155,19014652457941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (37384117653466,37611984289247), powerIntervalFromScaled (296642737/161239040:ℚ) (37543679111161,37773259690536)⟩,⟨powerIntervalFromScaled (75103114949195891/50000000000000000:ℚ) (18102454394949,18118029486499), powerIntervalFromScaled (775277938997514149/500000000000000000:ℚ) (18961250375142,18978839089206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (259498740491/137053184000:ℚ) (39959872226188,40215785157991), powerIntervalFromScaled (389989717579/205579776000:ℚ) (40125264367147,40383005160702)⟩,⟨powerIntervalFromScaled (87981887812805891/50000000000000000:ℚ) (22803565353306,22830822311197), powerIntervalFromScaled (905765212505814149/500000000000000000:ℚ) (23791136497273,23821037374676)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (255/256:ℚ) (9915039962508,9915428034788)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (37563489332447,37793282925775), powerIntervalFromScaled (1516028295881/822319104000:ℚ) (37713534172526,37944942735747)⟩,⟨powerIntervalFromScaled (377626507297423007/250000000000000000:ℚ) (18251086800906,18267006233391), powerIntervalFromScaled (779115878965964031/500000000000000000:ℚ) (19098329314645,19116244735161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37543679111161,37773259690536), powerIntervalFromScaled (151584438607/82231910400:ℚ) (37703607041915,37934908670944)⟩,⟨powerIntervalFromScaled (377131251765273007/250000000000000000:ℚ) (18216181166676,18232019573786), powerIntervalFromScaled (778614175725814031/500000000000000000:ℚ) (19080392443016,19098265032281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (389989717579/205579776000:ℚ) (40125264367147,40383005160702), powerIntervalFromScaled (781462648843/411159552000:ℚ) (40291024895387,40550600808973)⟩,⟨powerIntervalFromScaled (441670883164923007/250000000000000000:ℚ) (22936879838392,22964490134886), powerIntervalFromScaled (909398782627264031/500000000000000000:ℚ) (23930485172011,23960763966541)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915039962508,9915428034788), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1516028295881/822319104000:ℚ) (37713534172526,37944942735747), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (757986708626187231/500000000000000000:ℚ) (18347531186573,18363674995969), powerIntervalFromScaled (390973498672358837/250000000000000000:ℚ) (19199646599825,19217804413558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (37703607041915,37934908670944), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (757490352095637231/500000000000000000:ℚ) (18330007915836,18346110902660), powerIntervalFromScaled (390973498672358837/250000000000000000:ℚ) (19199646599825,19217804413558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (781462648843/411159552000:ℚ) (40291024895387,40550600808973), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40457153929904,40718572231283)⟩,⟨powerIntervalFromScaled (886861244769237231/500000000000000000:ℚ) (23070309047827,23098274114310), powerIntervalFromScaled (456514520399058837/250000000000000000:ℚ) (24069962120501,24100620360758)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T4Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T4Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T4Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T4Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T4Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T4Pack4Fast.wy smallRowParametersB7T4Pack4Fast.wz smallRowParametersB7T4Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T5Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(5818296273129/8000000000000:ℚ),(3519944273129/8000000000000:ℚ),(11309/50000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (214851361148,218669822307), powerIntervalFromScaled (18788821/214145600:ℚ) (49676960340,50900624465)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (547242530713558421/1000000000000000000:ℚ) (4145008182480,4150293909047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (559686231/4282912000:ℚ) (118393518739,120827523327)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534446875427958421/1000000000000000000:ℚ) (4004192340590,4009499025557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (232871063/1606092000:ℚ) (148502010273,151397562012)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (534446875427958421/1000000000000000000:ℚ) (4004192340590,4009499025557)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/214145600:ℚ) (49676960340,50900624465), powerIntervalFromScaled (232871063/1070728000:ℚ) (359427479578,364952979685)⟩,⟨powerIntervalFromScaled (30446562813678703/62500000000000000:ℚ) (3497212043190,3502532900733), powerIntervalFromScaled (717952443497755381/1000000000000000000:ℚ) (6162831903517,6167150133115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (118393518739,120827523327), powerIntervalFromScaled (6508454567/25697472000:ℚ) (500980356825,507907730526)⟩,⟨powerIntervalFromScaled (29553095620922453/62500000000000000:ℚ) (3348310377939,3353615830357), powerIntervalFromScaled (711080787657855381/1000000000000000000:ℚ) (6076854348675,6081235964663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (148502010273,151397562012), powerIntervalFromScaled (882523/3212184:ℚ) (598215756042,605994372679)⟩,⟨powerIntervalFromScaled (28940054107466203/62500000000000000:ℚ) (3247333126111,3252622703192), powerIntervalFromScaled (708069938504455381/1000000000000000000:ℚ) (6039303118232,6043711868184)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1070728000:ℚ) (359427479578,364952979685), powerIntervalFromScaled (151167271/535364000:ℚ) (634983977721,643064715749)⟩,⟨powerIntervalFromScaled (656706757157618643/1000000000000000000:ℚ) (5410169590225,5414980995850), powerIntervalFromScaled (48127685808439623/62500000000000000:ℚ) (6826808326638,6830580361793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (500980356825,507907730526), powerIntervalFromScaled (1077816421/3426329600:ℚ) (803563374898,812910957361)⟩,⟨powerIntervalFromScaled (639722132996418643/1000000000000000000:ℚ) (5206986852052,5211906251067), powerIntervalFromScaled (47242980325645873/62500000000000000:ℚ) (6644262701130,6648194612454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (598215756042,605994372679), powerIntervalFromScaled (1090913437/3212184000:ℚ) (949637663646,959948716135)⟩,⟨powerIntervalFromScaled (625018357119018643/1000000000000000000:ℚ) (5033083587261,5038086324993), powerIntervalFromScaled (46635259080539623/62500000000000000:ℚ) (6519776476045,6523813267443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/535364000:ℚ) (634983977721,643064715749), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (175849636841655219/250000000000000000:ℚ) (5981187219230,5985637296507), powerIntervalFromScaled (32613510670253299/40000000000000000:ℚ) (7421288106799,7424491514019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (803563374898,812910957361), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1184597014881,1196245480246)⟩,⟨powerIntervalFromScaled (171126216663530219/250000000000000000:ℚ) (5747952819310,5752560457732), powerIntervalFromScaled (31939193081545299/40000000000000000:ℚ) (7198206367970,7201631535756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (949637663646,959948716135), powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766)⟩,⟨powerIntervalFromScaled (165962383175530219/250000000000000000:ℚ) (5496346487627,5501108731860), powerIntervalFromScaled (31354895926553299/40000000000000000:ℚ) (7006651562734,7010259185719)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (813059521/2141456000:ℚ) (1210934748855,1222718856917)⟩,⟨powerIntervalFromScaled (377416681763470029/500000000000000000:ℚ) (6630728813735,6634672291928), powerIntervalFromScaled (811825945127837229/1000000000000000000:ℚ) (7374639127094,7377889718496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1184597014881,1196245480246), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1405348560675,1418055735204)⟩,⟨powerIntervalFromScaled (367649837849120029/500000000000000000:ℚ) (6381565332747,6385714538530), powerIntervalFromScaled (793037252108637229/1000000000000000000:ℚ) (7126644637270,7130138840274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766), powerIntervalFromScaled (561399637/1284873600:ℚ) (1644741130729,1658415835228)⟩,⟨powerIntervalFromScaled (355631832847920029/500000000000000000:ℚ) (6079137563093,6083517518422), powerIntervalFromScaled (772481047417737229/1000000000000000000:ℚ) (6858406776641,6862150415536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (813059521/2141456000:ℚ) (1210934748855,1222718856917), powerIntervalFromScaled (882523/2141456:ℚ) (1447894079296,1460786085612)⟩,⟨powerIntervalFromScaled (763774059843951899/1000000000000000000:ℚ) (6745772342561,6749616232663), powerIntervalFromScaled (25643521622639861/31250000000000000:ℚ) (7491264494633,7494396328617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1405348560675,1418055735204), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1646647415108,1660329146624)⟩,⟨powerIntervalFromScaled (743819753742751899/1000000000000000000:ℚ) (6489873576097,6493935051337), powerIntervalFromScaled (25035978460702361/31250000000000000:ℚ) (7233414815104,7236805639360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1644741130729,1658415835228), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1922640479826,1937237882384)⟩,⟨powerIntervalFromScaled (716128880166751899/1000000000000000000:ℚ) (6139978511717,6144313760071), powerIntervalFromScaled (24287876679283611/31250000000000000:ℚ) (6919853710646,6923541527909)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/2141456:ℚ) (1447894079296,1460786085612), powerIntervalFromScaled (951986479/2141456000:ℚ) (1707926361529,1721828632952)⟩,⟨powerIntervalFromScaled (767959276402736277/1000000000000000000:ℚ) (6799839270330,6803635374281), powerIntervalFromScaled (824644920015025311/1000000000000000000:ℚ) (7545366620626,7548442469734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1646647415108,1660329146624), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1908764372973,1923320327159)⟩,⟨powerIntervalFromScaled (747810106982036277/1000000000000000000:ℚ) (6540796740624,6544816061753), powerIntervalFromScaled (804769586433825311/1000000000000000000:ℚ) (7281187686647,7284531515689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1922640479826,1937237882384), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2224159836660,2239549394562)⟩,⟨powerIntervalFromScaled (716187200241736277/1000000000000000000:ℚ) (6140708980085,6145043686365), powerIntervalFromScaled (777170279962025311/1000000000000000000:ℚ) (6919310391188,6922998705497)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (951986479/2141456000:ℚ) (1707926361529,1721828632952), powerIntervalFromScaled (510724979/1070728000:ℚ) (1991348668231,2006144578911)⟩,⟨powerIntervalFromScaled (191846971091906503/250000000000000000:ℚ) (6792449691331,6796252363217), powerIntervalFromScaled (411990585540714671/500000000000000000:ℚ) (7536496364495,7539581431083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1908764372973,1923320327159), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2191955061472,2207269459189)⟩,⟨powerIntervalFromScaled (186818849084956503/250000000000000000:ℚ) (6533965711894,6537990721125), powerIntervalFromScaled (401948684968514671/500000000000000000:ℚ) (7269662552039,7273017760192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2224159836660,2239549394562), powerIntervalFromScaled (429021187/803046000:ℚ) (2549585208537,2565618908934)⟩,⟨powerIntervalFromScaled (177860112841331503/250000000000000000:ℚ) (6081344972065,6085723320692), powerIntervalFromScaled (386178911784164671/500000000000000000:ℚ) (6856808640607,6860553720745)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/1070728000:ℚ) (1991348668231,2006144578911), powerIntervalFromScaled (1090913437/2141456000:ℚ) (2298459605556,2314014437513)⟩,⟨powerIntervalFromScaled (23814445880810009/31250000000000000:ℚ) (6723697745398,6727560965931), powerIntervalFromScaled (204651055664167929/250000000000000000:ℚ) (7464760994087,7467920048023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2191955061472,2207269459189), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2496461707172,2512403984577)⟩,⟨powerIntervalFromScaled (23194478546235009/31250000000000000:ℚ) (6469535689531,6473613839250), powerIntervalFromScaled (199635895833142929/250000000000000000:ℚ) (7199046003731,7202470355400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2549585208537,2565618908934), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2899187804884,2915700903624)⟩,⟨powerIntervalFromScaled (10967087837106567/15625000000000000:ℚ) (5962502511360,5966965702604), powerIntervalFromScaled (190695142156517929/250000000000000000:ℚ) (6732957888096,6736813012384)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/2141456000:ℚ) (2298459605556,2314014437513), powerIntervalFromScaled (290094229/535364000:ℚ) (2629541544539,2645703290369)⟩,⟨powerIntervalFromScaled (375994184406320643/500000000000000000:ℚ) (6594252277505,6598226731612), powerIntervalFromScaled (808521147283679289/1000000000000000000:ℚ) (7330824973612,7334119493419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2496461707172,2512403984577), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2822514602919,2838940006572)⟩,⟨powerIntervalFromScaled (366332348596170643/500000000000000000:ℚ) (6348185783053,6352361492830), powerIntervalFromScaled (788720937122079289/1000000000000000000:ℚ) (7070052166948,7073600229306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2899187804884,2915700903624), powerIntervalFromScaled (384895037/642436800:ℚ) (3273225637223,3290037325693)⟩,⟨powerIntervalFromScaled (343777482640120643/500000000000000000:ℚ) (5785406575145,5789989819945), powerIntervalFromScaled (748448327350879289/1000000000000000000:ℚ) (6548953072591,6552965588546)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (290094229/535364000:ℚ) (2629541544539,2645703290369), powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693)⟩,⟨powerIntervalFromScaled (699168942495178597/1000000000000000000:ℚ) (5928720674048,5933207360156), powerIntervalFromScaled (404909919496985033/500000000000000000:ℚ) (7348032867618,7351310179676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2822514602919,2838940006572), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3540127852834,3557031141543)⟩,⟨powerIntervalFromScaled (681618967910178597/1000000000000000000:ℚ) (5712586093412,5717216442238), powerIntervalFromScaled (395261266577985033/500000000000000000:ℚ) (7093656113103,7097181790770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3273225637223,3290037325693), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918)⟩,⟨powerIntervalFromScaled (626083471672678597/1000000000000000000:ℚ) (5045618105904,5050615123890), powerIntervalFromScaled (372725714862785033/500000000000000000:ℚ) (6510681145398,6514725465713)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (84933450400098149/250000000000000000:ℚ) (2065730542747,2070450228915), powerIntervalFromScaled (395611126642812769/500000000000000000:ℚ) (7102830315648,7106347262340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3540127852834,3557031141543), powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635)⟩,⟨powerIntervalFromScaled (84933450400098149/250000000000000000:ℚ) (2065730542747,2070450228915), powerIntervalFromScaled (386838607358412769/500000000000000000:ℚ) (6873926420199,6877656035079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (57657774960073149/250000000000000000:ℚ) (1173090816905,1176734159884), powerIntervalFromScaled (359065952741712769/500000000000000000:ℚ) (6165082417174,6169398964196)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113037441471776851/250000000000000000:ℚ) (3136362352307,3141629235221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7312228395490,7322735929635), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12576506419477,12589799644435)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113037441471776851/250000000000000000:ℚ) (3136362352307,3141629235221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14400275679589,14424495273102)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12930622855251,12945946866826), powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (426101261988535033/500000000000000000:ℚ) (7916530645290,7919207500893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12576506419477,12589799644435), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (380824135911035033/500000000000000000:ℚ) (6718362438491,6722230315371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14400275679589,14424495273102), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22145033384417,22226315485875)⟩,⟨powerIntervalFromScaled (30876408588770029/500000000000000000:ℚ) (171141663745,172152041157), powerIntervalFromScaled (520012771017685033/500000000000000000:ℚ) (10589180624733,10590059144412)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20281884444953,20348085305292), powerIntervalFromScaled (1622140643/1070728000:ℚ) (24631353703333,24733887103715)⟩,⟨powerIntervalFromScaled (493821673227818643/1000000000000000000:ℚ) (3567452774499,3572777689605), powerIntervalFromScaled (43873794995997299/40000000000000000:ℚ) (11443541380773,11445777711731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19383335280244,19442542783742), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23386298452949,23478036374961)⟩,⟨powerIntervalFromScaled (403966756756918643/1000000000000000000:ℚ) (2660345747824,2665448080395), powerIntervalFromScaled (38850392080981299/40000000000000000:ℚ) (9582949518708,9583540267744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22145033384417,22226315485875), powerIntervalFromScaled (252516587/160609200:ℚ) (26696067852639,26817142046705)⟩,⟨powerIntervalFromScaled (680136567174218643/1000000000000000000:ℚ) (5694446043753,5699087918306), powerIntervalFromScaled (52206814767957299/40000000000000000:ℚ) (14747742863510,14756048205531)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (1622140643/1070728000:ℚ) (24631353703333,24733887103715), powerIntervalFromScaled (845802061/535364000:ℚ) (26977672463751,27101334299925)⟩,⟨powerIntervalFromScaled (83532851273839933/100000000000000000:ℚ) (7688592567571,7691517509755), powerIntervalFromScaled (1177673569524255381/1000000000000000000:ℚ) (12694195154238,12698584406162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23386298452949,23478036374961), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25540349242228,25650949928122)⟩,⟨powerIntervalFromScaled (71082298769999933/100000000000000000:ℚ) (6073636200996,6078020155546), powerIntervalFromScaled (1032635132343955381/1000000000000000000:ℚ) (10479596363609,10480307800430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26696067852639,26817142046705), powerIntervalFromScaled (5258722177/3212184000:ℚ) (29144270801077,29288288357288)⟩,⟨powerIntervalFromScaled (104179992766899933/100000000000000000:ℚ) (10615544354228,10616463316888), powerIntervalFromScaled (1396368975260555381/1000000000000000000:ℚ) (16274739287115,16286229692278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/535364000:ℚ) (26977672463751,27101334299925), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29439484593565,29586335048025)⟩,⟨powerIntervalFromScaled (60376721835153703/62500000000000000:ℚ) (9507629210281,9508323886417), powerIntervalFromScaled (333174261498453077/250000000000000000:ℚ) (15203643924736,15212877181472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25540349242228,25650949928122), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27797062890512,27928331295648)⟩,⟨powerIntervalFromScaled (51393451700634953/62500000000000000:ℚ) (7513980430099,7517088826190), powerIntervalFromScaled (291724167689028077/250000000000000000:ℚ) (12525100187895,12529187485828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (29144270801077,29288288357288), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31708668333169,31877744058667)⟩,⟨powerIntervalFromScaled (73917961443441203/62500000000000000:ℚ) (12773107070887,12777638358094), powerIntervalFromScaled (390459486764503077/250000000000000000:ℚ) (19162837201852,19180906862106)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29439484593565,29586335048025), powerIntervalFromScaled (3591598681/2141456000:ℚ) (30713949508340,30873186217835)⟩,⟨powerIntervalFromScaled (1156258216832392673/1000000000000000000:ℚ) (12358878619213,12362672324144), powerIntervalFromScaled (1357314170266358421/1000000000000000000:ℚ) (15615034359210,15625121994362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27797062890512,27928331295648), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28964132699166,29106428459632)⟩,⟨powerIntervalFromScaled (992016046527092673/1000000000000000000:ℚ) (9883582920307,9883750398920), powerIntervalFromScaled (1180638394446058421/1000000000000000000:ℚ) (12740839660795,12745312783404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31708668333169,31877744058667), powerIntervalFromScaled (2228523133/1284873600:ℚ) (33034681762306,33217098537852)⟩,⟨powerIntervalFromScaled (1383176590792792673/1000000000000000000:ℚ) (16050937230789,16061947319144), powerIntervalFromScaled (1591705402268058421/1000000000000000000:ℚ) (19699729127638,19719094647000)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (3591598681/2141456000:ℚ) (30713949508340,30873186217835), powerIntervalFromScaled (45763277/26768200:ℚ) (32017583105119,32189744155993)⟩,⟨powerIntervalFromScaled (245014626773435993/200000000000000000:ℚ) (13446315817536,13452087168253), powerIntervalFromScaled (1432911440824972461/1000000000000000000:ℚ) (16899723638253,16912578843569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28964132699166,29106428459632), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30157122789071,30310916932004)⟩,⟨powerIntervalFromScaled (210018290589955993/200000000000000000:ℚ) (10739012213330,10740121841271), powerIntervalFromScaled (1245028718426072461/1000000000000000000:ℚ) (13767010076487,13773389515904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (33034681762306,33217098537852), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34390030807007,34586339829342)⟩,⟨powerIntervalFromScaled (291429271852755993/200000000000000000:ℚ) (17318275024041,17332063082349), powerIntervalFromScaled (1672571008159872461/1000000000000000000:ℚ) (21176517834907,21199555756610)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (45763277/26768200:ℚ) (32017583105119,32189744155993), powerIntervalFromScaled (3730525639/2141456000:ℚ) (33350480531448,33536111475202)⟩,⟨powerIntervalFromScaled (1294105950794588219/1000000000000000000:ℚ) (14565726251519,14573666808966), powerIntervalFromScaled (301755989001381847/200000000000000000:ℚ) (18220671998217,18236520824315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30157122789071,30310916932004), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31376115255601,31541885225064)⟩,⟨powerIntervalFromScaled (1108059919189788219/1000000000000000000:ℚ) (11614622576301,11617142158209), powerIntervalFromScaled (261871463998621847/200000000000000000:ℚ) (14816805964540,14825250573711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34390030807007,34586339829342), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35774808024386,35985567785369)⟩,⟨powerIntervalFromScaled (1531350720983388219/1000000000000000000:ℚ) (18619641022386,18636421849828), powerIntervalFromScaled (350745115204721847/200000000000000000:ℚ) (22691888603106,22718850442731)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (3730525639/2141456000:ℚ) (33350480531448,33536111475202), powerIntervalFromScaled (1899994559/1070728000:ℚ) (34712735447928,34912389203733)⟩,⟨powerIntervalFromScaled (1363348807073033433/1000000000000000000:ℚ) (15716408364769,15726708967436), powerIntervalFromScaled (1584910584122880667/1000000000000000000:ℚ) (19577177164474,19596244995217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31376115255601,31541885225064), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32621190947752,32799420523388)⟩,⟨powerIntervalFromScaled (1165912279488333433/1000000000000000000:ℚ) (12509690170252,12513750114520), powerIntervalFromScaled (1373613716088380667/1000000000000000000:ℚ) (15889318466179,15899984507926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35774808024386,35985567785369), powerIntervalFromScaled (367743343/200761500:ℚ) (37189104571628,37414880765962)⟩,⟨powerIntervalFromScaled (1605781556366833433/1000000000000000000:ℚ) (19954371574119,19974359174121), powerIntervalFromScaled (1835159740345780667/1000000000000000000:ℚ) (24245167625679,24276304174273)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1070728000:ℚ) (34712735447928,34912389203733), powerIntervalFromScaled (1533888343/856582400:ℚ) (35404900839758,35611775622759)⟩,⟨powerIntervalFromScaled (733263470898859271/500000000000000000:ℚ) (17481145333966,17495300382728), powerIntervalFromScaled (49706393168079109/31250000000000000:ℚ) (19679858300302,19699175476409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32621190947752,32799420523388), powerIntervalFromScaled (119216781031/68526592000:ℚ) (33253534938068,33438177692382)⟩,⟨powerIntervalFromScaled (628686245890059271/500000000000000000:ℚ) (13966565491033,13973328811085), powerIntervalFromScaled (5364237454456373/3906250000000000:ℚ) (15883093659873,15893746498128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (37189104571628,37414880765962), powerIntervalFromScaled (23743964389/12848736000:ℚ) (37907350709109,38140849481969)⟩,⟨powerIntervalFromScaled (857081927083859271/500000000000000000:ℚ) (21949053072727,21974072400068), powerIntervalFromScaled (57609748978110359/31250000000000000:ℚ) (24406297832958,24437875888899)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (1533888343/856582400:ℚ) (35404900839758,35611775622759), powerIntervalFromScaled (3869452597/2141456000:ℚ) (36104440078513,36318676838723)⟩,⟨powerIntervalFromScaled (187751344879677359/125000000000000000:ℚ) (18101548327167,18117121325024), powerIntervalFromScaled (814068201658633289/500000000000000000:ℚ) (20360885058310,20381875512502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (33253534938068,33438177692382), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33892429509122,34083608727237)⟩,⟨powerIntervalFromScaled (160859271108552359/125000000000000000:ℚ) (14447143725207,14454848402306), powerIntervalFromScaled (702314796084333289/500000000000000000:ℚ) (16415371624678,16427166141106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (37907350709109,38140849481969), powerIntervalFromScaled (11976177413/6424368000:ℚ) (38633010251848,38874375687560)⟩,⟨powerIntervalFromScaled (219031968246564859/125000000000000000:ℚ) (22664151362659,22691040027183), powerIntervalFromScaled (941853144100483289/500000000000000000:ℚ) (25186395911698,25220133164398)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (3869452597/2141456000:ℚ) (36104440078513,36318676838723), powerIntervalFromScaled (7808368673/4282912000:ℚ) (36811364475537,37033105057826)⟩,⟨powerIntervalFromScaled (1537544566518339121/1000000000000000000:ℚ) (18729599834749,18746639722886), powerIntervalFromScaled (1626686837271577/976562500000000:ℚ) (21050241295516,21072959196474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33892429509122,34083608727237), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34537884434408,34735724171581)⟩,⟨powerIntervalFromScaled (1316343509579239121/1000000000000000000:ℚ) (14932267689947,14940946172952), powerIntervalFromScaled (44874663523174839/31250000000000000:ℚ) (16952700222215,16965672675369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (38633010251848,38874375687560), powerIntervalFromScaled (24160745263/12848736000:ℚ) (39366094220809,39615471279306)⟩,⟨powerIntervalFromScaled (1790401583851839121/1000000000000000000:ℚ) (23387444582945,23416257357286), powerIntervalFromScaled (7515484154351933/3906250000000000:ℚ) (25975414855938,26011371715196)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (7808368673/4282912000:ℚ) (36811364475537,37033105057826), powerIntervalFromScaled (984729019/535364000:ℚ) (37525685258216,37755072396753)⟩,⟨powerIntervalFromScaled (314625498956670717/200000000000000000:ℚ) (19365227406051,19383783028110), powerIntervalFromScaled (26615255818183381/15625000000000000:ℚ) (21747853924440,21772353352473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34537884434408,34735724171581), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35189909416840,35394534493816)⟩,⟨powerIntervalFromScaled (269155898134090717/200000000000000000:ℚ) (15421841931554,15431526357569), powerIntervalFromScaled (45853830689688637/31250000000000000:ℚ) (17494981674872,17509168002477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (39366094220809,39615471279306), powerIntervalFromScaled (243691357/128487360:ℚ) (40106613557655,40364148069208)⟩,⟨powerIntervalFromScaled (365720093862110717/200000000000000000:ℚ) (24118862457711,24149654009280), powerIntervalFromScaled (61383873112788637/31250000000000000:ℚ) (26773283418401,26811520199063)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (984729019/535364000:ℚ) (37525685258216,37755072396753), powerIntervalFromScaled (7947295631/4282912000:ℚ) (38247413571336,38484590884119)⟩,⟨powerIntervalFromScaled (804379346965343219/500000000000000000:ℚ) (20008360625088,20028480726617), powerIntervalFromScaled (1741082614878064937/1000000000000000000:ℚ) (22453651826594,22479986772828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35189909416840,35394534493816), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35848514089870,36060050088301)⟩,⟨powerIntervalFromScaled (687590554896543219/500000000000000000:ℚ) (15915773175749,15926495370303), powerIntervalFromScaled (1498628535296264937/1000000000000000000:ℚ) (18042120316514,18057556135376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (40106613557655,40364148069208), powerIntervalFromScaled (24577526137/12848736000:ℚ) (40854579125993,41120417786014)⟩,⟨powerIntervalFromScaled (933425761937293219/500000000000000000:ℚ) (24858336485864,24891161376408), powerIntervalFromScaled (2004665305067564937/1000000000000000000:ℚ) (27579932087796,27620509009013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (7947295631/4282912000:ℚ) (38247413571336,38484590884119), powerIntervalFromScaled (801675911/428291200:ℚ) (38976560478414,39221672461877)⟩,⟨powerIntervalFromScaled (1644437332902929311/1000000000000000000:ℚ) (20658931001409,20680664229355), powerIntervalFromScaled (1778845128411150761/1000000000000000000:ℚ) (23167565750065,23195790115689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35848514089870,36060050088301), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36513708018577,36732281276506)⟩,⟨powerIntervalFromScaled (1404547384756329311/1000000000000000000:ℚ) (16413970216395,16425761693683), powerIntervalFromScaled (1529906009874050761/1000000000000000000:ℚ) (18594022488281,18610743094261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (40854579125993,41120417786014), powerIntervalFromScaled (12392958287/6424368000:ℚ) (41610001712597,41884292076513)⟩,⟨powerIntervalFromScaled (1905153888368629311/1000000000000000000:ℚ) (25605799854425,25640712539629), powerIntervalFromScaled (2045107089874750761/1000000000000000000:ℚ) (28395293006215,28438270190758)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (801675911/428291200:ℚ) (38976560478414,39221672461877), powerIntervalFromScaled (8086222589/4282912000:ℚ) (39713136962993,39966328986693)⟩,⟨powerIntervalFromScaled (105010162425766511/62500000000000000:ℚ) (21316871869119,21340266771379), powerIntervalFromScaled (1816663012644757823/1000000000000000000:ℚ) (23889528214551,23919695810122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36513708018577,36732281276506), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37185500700722,37411238308132)⟩,⟨powerIntervalFromScaled (89617334551785261/62500000000000000:ℚ) (16916343812550,16929235775727), powerIntervalFromScaled (1561153944788657823/1000000000000000000:ℚ) (19150596441947,19168636810001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (41610001712597,41884292076513), powerIntervalFromScaled (24994307011/12848736000:ℚ) (42372892028590,42655782506797)⟩,⟨powerIntervalFromScaled (121469170139410261/62500000000000000:ℚ) (26361187357823,26398242186944), powerIntervalFromScaled (2085608364655157823/1000000000000000000:ℚ) (29219299892063,29264737365678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (8086222589/4282912000:ℚ) (39713136962993,39966328986693), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40457153929904,40718572231283)⟩,⟨powerIntervalFromScaled (857966848149537231/500000000000000000:ℚ) (21982118293302,22007223318317), powerIntervalFromScaled (370907077344708001/200000000000000000:ℚ) (24619473423162,24651637967948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37185500700722,37411238308132), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (731585035035987231/500000000000000000:ℚ) (17422806593045,17436829934581), powerIntervalFromScaled (318474259963348001/200000000000000000:ℚ) (19711752250181,19731147034447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (42372892028590,42655782506797), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43143260710609,43434900563487)⟩,⟨powerIntervalFromScaled (990954601429387231/500000000000000000:ℚ) (27124435322592,27163686538133), powerIntervalFromScaled (425233643988788001/200000000000000000:ℚ) (30051887968043,30099845658848)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T5Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T5Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (214851361148,218669822307), powerIntervalFromScaled (1663145097/4282912000:ℚ) (1271851350096,1283939161344)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (503890412368058421/1000000000000000000:ℚ) (3674208424154,3679535686423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (4253796047/12848736000:ℚ) (898291812451,908276920286)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (739617643/2141456000:ℚ) (985121671236,995650444462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (1663145097/4282912000:ℚ) (1271851350096,1283939161344), powerIntervalFromScaled (4253796047/8565824000:ℚ) (2174184453672,2189456448531)⟩,⟨powerIntervalFromScaled (19043416133391203/62500000000000000:ℚ) (1762035022562,1766467260685), powerIntervalFromScaled (595735004522155381/1000000000000000000:ℚ) (4692356092978,4697496626291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (898291812451,908276920286), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1664642250652,1678389816376)⟩,⟨powerIntervalFromScaled (22237582584359953/62500000000000000:ℚ) (2209992309571,2214825236140), powerIntervalFromScaled (633090958286655381/1000000000000000000:ℚ) (5128328536263,5133286687936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (985121671236,995650444462), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1847109675803,1861475805112)⟩,⟨powerIntervalFromScaled (21093295154759953/62500000000000000:ℚ) (2045854485566,2050557448309), powerIntervalFromScaled (624407972408155381/1000000000000000000:ℚ) (5025904870936,5030910864130)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/8565824000:ℚ) (2174184453672,2189456448531), powerIntervalFromScaled (9435097947/17131648000:ℚ) (2724363478725,2740662623545)⟩,⟨powerIntervalFromScaled (446946966378018643/1000000000000000000:ℚ) (3083781798985,3089035956597), powerIntervalFromScaled (36785454720352123/62500000000000000:ℚ) (4610110873697,4615279401101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1664642250652,1678389816376), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2144574150602,2159774005328)⟩,⟨powerIntervalFromScaled (505035828199718643/1000000000000000000:ℚ) (3686415670808,3691742913007), powerIntervalFromScaled (39970093489227123/62500000000000000:ℚ) (5204601378333,5209521978003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1847109675803,1861475805112), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2389005825242,2404747175770)⟩,⟨powerIntervalFromScaled (480538511155518643/1000000000000000000:ℚ) (3428144862348,3433459739487), powerIntervalFromScaled (38829672082033373/62500000000000000:ℚ) (4989106106061,4994128553725)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (9435097947/17131648000:ℚ) (2724363478725,2740662623545), powerIntervalFromScaled (1164570691/2015488000:ℚ) (3024772342972,3041409071803)⟩,⟨powerIntervalFromScaled (124997126874605219/250000000000000000:ℚ) (3632719971108,3638046861727), powerIntervalFromScaled (142809638900310657/250000000000000000:ℚ) (4413182118741,4418408976298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2144574150602,2159774005328), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2409355004883,2425136080664)⟩,⟨powerIntervalFromScaled (140403951653080219/250000000000000000:ℚ) (4305004130146,4310257655170), powerIntervalFromScaled (157304372103385657/250000000000000000:ℚ) (5082556937536,5087536838097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2389005825242,2404747175770), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2688408487125,2704657345968)⟩,⟨powerIntervalFromScaled (133415920020480219/250000000000000000:ℚ) (3995623278126,4000931009706), powerIntervalFromScaled (151193580237385657/250000000000000000:ℚ) (4796728230660,4801830240738)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (1164570691/2015488000:ℚ) (3024772342972,3041409071803), powerIntervalFromScaled (51813019/85658240:ℚ) (3342258665319,3359103306518)⟩,⟨powerIntervalFromScaled (63245302470257621/125000000000000000:ℚ) (3696300142908,3701627325988), powerIntervalFromScaled (23054357209249299/40000000000000000:ℚ) (4471089004978,4476300005187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2409355004883,2425136080664), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2690895448624,2707147856458)⟩,⟨powerIntervalFromScaled (71394745596007621/125000000000000000:ℚ) (4412272613108,4417499710996), powerIntervalFromScaled (25516026561605299/40000000000000000:ℚ) (5185343165002,5190273399723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2688408487125,2704657345968), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453)⟩,⟨powerIntervalFromScaled (67438428021070121/125000000000000000:ℚ) (4059699935713,4064999200961), powerIntervalFromScaled (24399812632637299/40000000000000000:ℚ) (4857341297158,4862419422741)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3342258665319,3359103306518), powerIntervalFromScaled (21652713453/34263296000:ℚ) (3676963808034,3693877792834)⟩,⟨powerIntervalFromScaled (253858734967620029/500000000000000000:ℚ) (3715045114539,3720372080543), powerIntervalFromScaled (577271087064837229/1000000000000000000:ℚ) (4481429649974,4486637703901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2690895448624,2707147856458), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2989349168715,3005953493738)⟩,⟨powerIntervalFromScaled (288254949922420029/500000000000000000:ℚ) (4472799948091,4478010463201), powerIntervalFromScaled (642407408734337229/1000000000000000000:ℚ) (5238946577737,5243849738648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3345056579303,3361902417177)⟩,⟨powerIntervalFromScaled (270457503750470029/500000000000000000:ℚ) (4075182077173,4080479076418), powerIntervalFromScaled (610793701410237229/1000000000000000000:ℚ) (4866631287500,4871705655340)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (21652713453/34263296000:ℚ) (3676963808034,3693877792834), powerIntervalFromScaled (11290109653/17131648000:ℚ) (4029024034424,4045860160642)⟩,⟨powerIntervalFromScaled (505266652340951899/1000000000000000000:ℚ) (3688877220463,3694204451521), powerIntervalFromScaled (8968590406352743/15625000000000000:ℚ) (4444266490721,4449484971810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2989349168715,3005953493738), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3304863739213,3321691351051)⟩,⟨powerIntervalFromScaled (577683533300051899/1000000000000000000:ℚ) (4486107810609,4491314520277), powerIntervalFromScaled (20085976560577361/31250000000000000:ℚ) (5243043374580,5247944433563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3345056579303,3361902417177), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3702652111894,3719565473595)⟩,⟨powerIntervalFromScaled (537896121045651899/1000000000000000000:ℚ) (4041999899356,4047301650545), powerIntervalFromScaled (18974390902489861/31250000000000000:ℚ) (4824633004824,4829724155842)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/17131648000:ℚ) (4029024034424,4045860160642), powerIntervalFromScaled (23507725159/34263296000:ℚ) (4398570900037,4415173577503)⟩,⟨powerIntervalFromScaled (498624781947636277/1000000000000000000:ℚ) (3618254744248,3623581344479), powerIntervalFromScaled (566531924502225311/1000000000000000000:ℚ) (4360164829124,4365405241483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3304863739213,3321691351051), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3637581136310,3654494475864)⟩,⟨powerIntervalFromScaled (574692692111536277/1000000000000000000:ℚ) (4452219203002,4457435490416), powerIntervalFromScaled (638947954023325311/1000000000000000000:ℚ) (5197784160604,5202708182792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3702652111894,3719565473595), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4079983988500,4096796852071)⟩,⟨powerIntervalFromScaled (530462454490836277/1000000000000000000:ℚ) (3960658452532,3965970178458), powerIntervalFromScaled (599169116755225311/1000000000000000000:ℚ) (4731922600599,4737048921345)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (23507725159/34263296000:ℚ) (4398570900037,4415173577503), powerIntervalFromScaled (6108807753/8565824000:ℚ) (4785731599215,4801937078877)⟩,⟨powerIntervalFromScaled (121952158592756503/250000000000000000:ℚ) (3504173900092,3509495250281), powerIntervalFromScaled (277458358615314671/500000000000000000:ℚ) (4230195501082,4235465173167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3637581136310,3654494475864), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3987638189028,4004491034414)⟩,⟨powerIntervalFromScaled (141888309704331503/250000000000000000:ℚ) (4371652123976,4376889678163), powerIntervalFromScaled (315507846801664671/500000000000000000:ℚ) (5103789674533,5108759559932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4079983988500,4096796852071), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4477211030683,4493745241107)⟩,⟨powerIntervalFromScaled (129656954537006503/250000000000000000:ℚ) (3832242246005,3837564779015), powerIntervalFromScaled (293387704192164671/500000000000000000:ℚ) (4589622114103,4594797286560)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (6108807753/8565824000:ℚ) (4785731599215,4801937078877), powerIntervalFromScaled (5072547373/6852659200:ℚ) (5190629273645,5206265862013)⟩,⟨powerIntervalFromScaled (14776160179247509/31250000000000000:ℚ) (3348182065615,3353487500686), powerIntervalFromScaled (134791482389567929/250000000000000000:ℚ) (4055946607535,4061246409277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3987638189028,4004491034414), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4355166976038,4371804690019)⟩,⟨powerIntervalFromScaled (17383851341728759/31250000000000000:ℚ) (4245421865173,4250688404771), powerIntervalFromScaled (154743817644242929/250000000000000000:ℚ) (4962153675424,4967187925886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4477211030683,4493745241107), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4894486484163,4910554046568)⟩,⟨powerIntervalFromScaled (7850129801256567/15625000000000000:ℚ) (3658431888896,3663759090139), powerIntervalFromScaled (142504496602867929/250000000000000000:ℚ) (4399413755397,4404644222100)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/6852659200:ℚ) (5190629273645,5206265862013), powerIntervalFromScaled (13145121359/17131648000:ℚ) (5613383288332,5628271548707)⟩,⟨powerIntervalFromScaled (226865771489420643/500000000000000000:ℚ) (3152403611021,3157674121172), powerIntervalFromScaled (519304180474779289/1000000000000000000:ℚ) (3839545334049,3844867417497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4355166976038,4371804690019), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4740295176989,4756554937868)⟩,⟨powerIntervalFromScaled (270451602031370643/500000000000000000:ℚ) (4075052172773,4080349191386), powerIntervalFromScaled (602850410235479289/1000000000000000000:ℚ) (4774453237624,4779563747482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4894486484163,4910554046568), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5331958435647,5347361788688)⟩,⟨powerIntervalFromScaled (240911259490370643/500000000000000000:ℚ) (3441534392531,3446850585152), powerIntervalFromScaled (548918459422979289/1000000000000000000:ℚ) (4163565141118,4168847584429)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (13145121359/17131648000:ℚ) (5613383288332,5628271548707), powerIntervalFromScaled (3518156803/4282912000:ℚ) (6512920378167,6525743635090)⟩,⟨powerIntervalFromScaled (384747718555478597/1000000000000000000:ℚ) (2477495898459,2482503326836), powerIntervalFromScaled (255717832307335033/500000000000000000:ℚ) (3754856280110,3760182331929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4740295176989,4756554937868), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5563840386800,5578824105433)⟩,⟨powerIntervalFromScaled (479439671521178597/1000000000000000000:ℚ) (3416699334323,3422013026986), powerIntervalFromScaled (299372237874485033/500000000000000000:ℚ) (4727024375535,4732152481795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5331958435647,5347361788688), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6268060567322,6281505813727)⟩,⟨powerIntervalFromScaled (409171500691778597/1000000000000000000:ℚ) (2710565638453,2715690796664), powerIntervalFromScaled (269789074941585033/500000000000000000:ℚ) (4060477410832,4065776564322)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/4282912000:ℚ) (6512920378167,6525743635090), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (238198981091762769/500000000000000000:ℚ) (3385079908190,3390390039662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5563840386800,5578824105433), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073)⟩,⟨powerIntervalFromScaled (28329526614148149/250000000000000000:ℚ) (415424914106,417341576612), powerIntervalFromScaled (285652980660112769/500000000000000000:ℚ) (4413942869543,4419169525869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6268060567322,6281505813727), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (250441971634012769/500000000000000000:ℚ) (3642227879421,3647554915491)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (5373168509/4282912000:ℚ) (16357847004873,16394986183323)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5118086183323/10000000000000:ℚ) (3758856922518,3764182848590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9585029217742,9586892881073), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14781041840804,14807682615035)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (706156523007/2000000000000:ℚ) (2185327808481,2190142366250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16765536873409,16805508080728)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (691076010091/1250000000000:ℚ) (4207320299324,4212594528341)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (5373168509/4282912000:ℚ) (16357847004873,16394986183323), powerIntervalFromScaled (11673842871/8565824000:ℚ) (19576948200577,19637646532034)⟩,⟨powerIntervalFromScaled (11683387888266259/31250000000000000:ℚ) (2375827926754,2380774221000), powerIntervalFromScaled (390579323325635033/500000000000000000:ℚ) (6971244657539,6974885182496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14781041840804,14807682615035), powerIntervalFromScaled (15788353/12092928:ℚ) (17836006947754,17883630429220)⟩,⟨powerIntervalFromScaled (3377935875275317/15625000000000000:ℚ) (1067338203687,1070799481917), powerIntervalFromScaled (302878518184935033/500000000000000000:ℚ) (4808118699367,4813216305163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16765536873409,16805508080728), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20252383069410,20318351341025)⟩,⟨powerIntervalFromScaled (12957418727441259/31250000000000000:ℚ) (2763623185172,2768770995881), powerIntervalFromScaled (424614563775185033/500000000000000000:ℚ) (7876213022168,7878934457762)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (11673842871/8565824000:ℚ) (19576948200577,19637646532034), powerIntervalFromScaled (4855038319/3426329600:ℚ) (21303886847879,21378266270496)⟩,⟨powerIntervalFromScaled (642456959755636277/1000000000000000000:ℚ) (5239536905606,5244439763925), powerIntervalFromScaled (438610217141964671/500000000000000000:ℚ) (8258317372968,8260604533867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17836006947754,17883630429220), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19480012047746,19539962849566)⟩,⟨powerIntervalFromScaled (468362834473336277/1000000000000000000:ℚ) (3302000174081,3307298901054), powerIntervalFromScaled (346695046095464671/500000000000000000:ℚ) (5857272568424,5861808026973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20252383069410,20318351341025), powerIntervalFromScaled (37056471731/25697472000:ℚ) (22129563754133,22210717550013)⟩,⟨powerIntervalFromScaled (710000446638936277/1000000000000000000:ℚ) (6063371918617,6067763315527), powerIntervalFromScaled (480232781117814671/500000000000000000:ℚ) (9427768144459,9428572071078)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (4855038319/3426329600:ℚ) (21303886847879,21378266270496), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23109785100844,23199166712133)⟩,⟨powerIntervalFromScaled (376056967003270029/500000000000000000:ℚ) (6595860847424,6599833941669), powerIntervalFromScaled (31444463688227361/31250000000000000:ℚ) (10090902920736,10091035250450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19480012047746,19539962849566), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21202424943239,21275982051782)⟩,⟨powerIntervalFromScaled (284863226996620029/500000000000000000:ℚ) (4396127196304,4401358515316), powerIntervalFromScaled (12717255812315243/15625000000000000:ℚ) (7402236524048,7405459252789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (22129563754133,22210717550013), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24096754193924,24194615525689)⟩,⟨powerIntervalFromScaled (417340812315970029/500000000000000000:ℚ) (7679896143187,7682830358879), powerIntervalFromScaled (34555241230589861/31250000000000000:ℚ) (11579591073213,11582052355542)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23109785100844,23199166712133), powerIntervalFromScaled (3019582397/2015488000:ℚ) (24042502504512,24139892771211)⟩,⟨powerIntervalFromScaled (112183907562282621/125000000000000000:ℚ) (8538292609661,8540245276174), powerIntervalFromScaled (41497817665981299/40000000000000000:ℚ) (10550882431154,10551702369698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21202424943239,21275982051782), powerIntervalFromScaled (29622717659/20557977600:ℚ) (22093198178500,22174050555166)⟩,⟨powerIntervalFromScaled (88341905592220121/125000000000000000:ℚ) (6022680359497,6027101013125), powerIntervalFromScaled (33634448801801299/40000000000000000:ℚ) (7763098055511,7765942967040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24096754193924,24194615525689), powerIntervalFromScaled (4621328501/3023232000:ℚ) (25114292158699,25221092550669)⟩,⟨powerIntervalFromScaled (124521021225782621/125000000000000000:ℚ) (9944072950716,9944153653685), powerIntervalFromScaled (45822616783813299/40000000000000000:ℚ) (12192513410066,12196016518025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (3019582397/2015488000:ℚ) (24042502504512,24139892771211), powerIntervalFromScaled (26130203301/17131648000:ℚ) (24995147981091,25100891633219)⟩,⟨powerIntervalFromScaled (238249916282480219/250000000000000000:ℚ) (9320904744654,9321853330376), powerIntervalFromScaled (274596016698910657/250000000000000000:ℚ) (11466973865938,11469248774748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (22093198178500,22174050555166), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23003767913183,23092250166096)⟩,⟨powerIntervalFromScaled (189517308132180219/250000000000000000:ℚ) (6672293937189,6676201764669), powerIntervalFromScaled (224379980020835657/250000000000000000:ℚ) (8538968885449,8540920727754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (25114292158699,25221092550669), powerIntervalFromScaled (13340966367/8565824000:ℚ) (26154557046486,26270694292080)⟩,⟨powerIntervalFromScaled (265044657637155219/250000000000000000:ℚ) (10889822736810,10891168046879), powerIntervalFromScaled (303841083170435657/250000000000000000:ℚ) (13291153497243,13296634604986)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (26130203301/17131648000:ℚ) (24995147981091,25100891633219), powerIntervalFromScaled (10637582491/6852659200:ℚ) (25967782291075,26082228751533)⟩,⟨powerIntervalFromScaled (1007985512418592849/1000000000000000000:ℚ) (10116698957202,10116869055810), powerIntervalFromScaled (72426787252883373/62500000000000000:ℚ) (12398975754746,12402839986869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23003767913183,23092250166096), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23934196886723,24030648443639)⟩,⟨powerIntervalFromScaled (808847505627792849/1000000000000000000:ℚ) (7335148081797,7338438284019), powerIntervalFromScaled (59604410328545873/62500000000000000:ℚ) (9330491974866,9331427654519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (26154557046486,26270694292080), powerIntervalFromScaled (81529011887/51394944000:ℚ) (27217621237767,27343498736745)⟩,⟨powerIntervalFromScaled (1123926418958092849/1000000000000000000:ℚ) (11858018857216,11860947709997), powerIntervalFromScaled (80309724660458373/62500000000000000:ℚ) (14415735269104,14423377705833)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (10637582491/6852659200:ℚ) (25967782291075,26082228751533), powerIntervalFromScaled (107303330763/68526592000:ℚ) (26461614002483,26580544351538)⟩,⟨powerIntervalFromScaled (27103786807098621/25000000000000000:ℚ) (11250874431373,11252796220580), powerIntervalFromScaled (584208448685547303/500000000000000000:ℚ) (12548910083191,12553039699161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23934196886723,24030648443639), powerIntervalFromScaled (62027952877/41115955200:ℚ) (24406877932656,24507442916401)⟩,⟨powerIntervalFromScaled (22019823296218621/25000000000000000:ℚ) (8307494294542,8309723682609), powerIntervalFromScaled (480553376928697303/500000000000000000:ℚ) (9436963769486,9437755166072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (27217621237767,27343498736745), powerIntervalFromScaled (54847079153/34263296000:ℚ) (27757725387997,27888626020989)⟩,⟨powerIntervalFromScaled (30228384173828621/25000000000000000:ℚ) (13191903279769,13197200109598), powerIntervalFromScaled (649612532158097303/500000000000000000:ℚ) (14649850512328,14657959257558)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (107303330763/68526592000:ℚ) (26461614002483,26580544351538), powerIntervalFromScaled (13528854577/8565824000:ℚ) (26960465306324,27083968633712)⟩,⟨powerIntervalFromScaled (1111794628980818643/1000000000000000000:ℚ) (11671771063703,11674386081350), powerIntervalFromScaled (598836033263980901/500000000000000000:ℚ) (13009863696468,13014825357020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (24406877932656,24507442916401), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24884546885453,24989311932814)⟩,⟨powerIntervalFromScaled (906321021998118643/1000000000000000000:ℚ) (8661564900850,8663366056915), powerIntervalFromScaled (494103198219080901/500000000000000000:ℚ) (9828184726936,9828431207502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54847079153/34263296000:ℚ) (27757725387997,27888626020989), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28303556008161,28439582695275)⟩,⟨powerIntervalFromScaled (1241405767532218643/1000000000000000000:ℚ) (13708611369595,13714879260298), powerIntervalFromScaled (666616736342130901/500000000000000000:ℚ) (15212571578696,15221823206412)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (13528854577/8565824000:ℚ) (26960465306324,27083968633712), powerIntervalFromScaled (109158342469/68526592000:ℚ) (27464343552354,27592509518609)⟩,⟨powerIntervalFromScaled (1139294429879921219/1000000000000000000:ℚ) (12095275882991,12098610665212), powerIntervalFromScaled (1226791091392655381/1000000000000000000:ℚ) (13473830465903,13479653557092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24884546885453,24989311932814), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25367211324629,25476263658005)⟩,⟨powerIntervalFromScaled (931702587792821219/1000000000000000000:ℚ) (9018189901555,9019538586988), powerIntervalFromScaled (1015166505332255381/1000000000000000000:ℚ) (10222003667473,10222328934096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28303556008161,28439582695275), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28855121841069,28996378183492)⟩,⟨powerIntervalFromScaled (1273603500063621219/1000000000000000000:ℚ) (14230333875766,14237610944637), powerIntervalFromScaled (1367177957880955381/1000000000000000000:ℚ) (15780839970238,15791276425411)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (109158342469/68526592000:ℚ) (27464343552354,27592509518609), powerIntervalFromScaled (55042924161/34263296000:ℚ) (27973256038231,28106174871313)⟩,⟨powerIntervalFromScaled (1166648895166208547/1000000000000000000:ℚ) (12521220857217,12525301266522), powerIntervalFromScaled (313942949824574857/250000000000000000:ℚ) (13940636993918,13947350200582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25367211324629,25476263658005), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25854878773959,25968306197778)⟩,⟨powerIntervalFromScaled (956935672393708547/1000000000000000000:ℚ) (9377195040532,9378067646472), powerIntervalFromScaled (260496232986199857/250000000000000000:ℚ) (10618294324673,10619217511371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28855121841069,28996378183492), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29412431564937,29559021840738)⟩,⟨powerIntervalFromScaled (1305726724037708547/1000000000000000000:ℚ) (14756914003065,14765237811883), powerIntervalFromScaled (350264124060199857/250000000000000000:ℚ) (16354494990526,16366157648243)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (55042924161/34263296000:ℚ) (27973256038231,28106174871313), powerIntervalFromScaled (4440534167/2741063680:ℚ) (28487210010328,28624972502300)⟩,⟨powerIntervalFromScaled (59692804711891631/50000000000000000:ℚ) (12949441988648,12954293216304), powerIntervalFromScaled (321153018045624547/250000000000000000:ℚ) (14410113827345,14417745134857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25854878773959,25968306197778), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26347556702381,26465447599563)⟩,⟨powerIntervalFromScaled (49100918390531631/50000000000000000:ℚ) (9738410904029,9738784449561), powerIntervalFromScaled (267164895477199547/250000000000000000:ℚ) (11017129628412,11018676251130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29412431564937,29559021840738), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29975493794433,30127522954434)⟩,⟨powerIntervalFromScaled (66888682345421631/50000000000000000:ℚ) (15288198851090,15297606406433), powerIntervalFromScaled (358716779348974547/250000000000000000:ℚ) (16933379739525,16946309404671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (4440534167/2741063680:ℚ) (28487210010328,28624972502300), powerIntervalFromScaled (27985215007/17131648000:ℚ) (29006212664518,29148910168267)⟩,⟨powerIntervalFromScaled (122091414343789933/100000000000000000:ℚ) (13379779105121,13385425673717), powerIntervalFromScaled (164163730503676453/125000000000000000:ℚ) (14882095259418,14890671955645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26347556702381,26465447599563), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26845252524863,26967695853342)⟩,⟨powerIntervalFromScaled (100694881264319933/100000000000000000:ℚ) (10101524761178,10101672631129), powerIntervalFromScaled (136898551567113953/125000000000000000:ℚ) (11418340429416,11420535348757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29975493794433,30127522954434), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30544317081696,30701890745391)⟩,⟨powerIntervalFromScaled (136974252184839933/100000000000000000:ℚ) (15824039197073,15834566950819), powerIntervalFromScaled (183575987717726453/125000000000000000:ℚ) (17517340907912,17531577815054)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (27985215007/17131648000:ℚ) (29006212664518,29148910168267), powerIntervalFromScaled (112868365881/68526592000:ℚ) (29530271146945,29677995572951)⟩,⟨powerIntervalFromScaled (249564240787538869/200000000000000000:ℚ) (13812075668616,13818541434809), powerIntervalFromScaled (335465774621603077/250000000000000000:ℚ) (15356419147770,15365967825239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26845252524863,26967695853342), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27347973603262,27475058892552)⟩,⟨powerIntervalFromScaled (206345037994438869/200000000000000000:ℚ) (10466128634347,10466819651363), powerIntervalFromScaled (280392357611628077/250000000000000000:ℚ) (11821761735075,11824629158167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30544317081696,30701890745391), powerIntervalFromScaled (57813506523/34263296000:ℚ) (31118909917326,31282134368869)⟩,⟨powerIntervalFromScaled (280326329131098869/200000000000000000:ℚ) (16364289296880,16375973146870), powerIntervalFromScaled (375569244519553077/250000000000000000:ℚ) (18106228588193,18121812401652)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102)⟩ ![
    ⟨⟨powerIntervalFromScaled (112868365881/68526592000:ℚ) (29530271146945,29677995572951), powerIntervalFromScaled (45332847523/27410636800:ℚ) (29794198543505,29944471070444)⟩,⟨powerIntervalFromScaled (643741858502189281/500000000000000000:ℚ) (14457126969957,14464851451066), powerIntervalFromScaled (83968333555626451/62500000000000000:ℚ) (15383641425828,15393246538902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27347973603262,27475058892552), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27601220899691,27730660920647)⟩,⟨powerIntervalFromScaled (534626981318039281/500000000000000000:ℚ) (11026069263950,11027630103593), powerIntervalFromScaled (70132020119395201/62500000000000000:ℚ) (11830109839755,11832991392581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (31118909917326,31282134368869), powerIntervalFromScaled (348364252823/205579776000:ℚ) (31408372552502,31574462461151)⟩,⟨powerIntervalFromScaled (723173797021239281/500000000000000000:ℚ) (17131376284894,17144745952771), powerIntervalFromScaled (94155779747545201/62500000000000000:ℚ) (18180389791414,18196145217990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (45332847523/27410636800:ℚ) (29794198543505,29944471070444), powerIntervalFromScaled (56897935867/34263296000:ℚ) (30059392554775,30212236367922)⟩,⟨powerIntervalFromScaled (650484109706494659/500000000000000000:ℚ) (14678531166341,14686697412713), powerIntervalFromScaled (54300484437224661/40000000000000000:ℚ) (15618356230005,15628450828663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27601220899691,27730660920647), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27855727247149,27987544594962)⟩,⟨powerIntervalFromScaled (540835227515794659/500000000000000000:ℚ) (11213336648209,11215197709346), powerIntervalFromScaled (45401717345384661/40000000000000000:ℚ) (12029491908118,12032713456147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348364252823/205579776000:ℚ) (31408372552502,31574462461151), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31699280731351,31868262915601)⟩,⟨powerIntervalFromScaled (731192810156344659/500000000000000000:ℚ) (17409182561030,17423175185388), powerIntervalFromScaled (60924590627940661/40000000000000000:ℚ) (18473744590246,18490183145683)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760)⟩ ![
    ⟨⟨powerIntervalFromScaled (56897935867/34263296000:ℚ) (30059392554775,30212236367922), powerIntervalFromScaled (228519249321/137053184000:ℚ) (30325854060369,30481292413809)⟩,⟨powerIntervalFromScaled (32860354363825889/25000000000000000:ℚ) (14900353138268,14908966846586), powerIntervalFromScaled (10971947607755659/8000000000000000:ℚ) (15853554339633,15864144570096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27855727247149,27987544594962), powerIntervalFromScaled (132403458431/82231910400:ℚ) (28111493551296,28245710891661)⟩,⟨powerIntervalFromScaled (27351191094760889/25000000000000000:ℚ) (11400995257797,11403161721475), powerIntervalFromScaled (9183482390037259/8000000000000000:ℚ) (12229324282790,12232891407477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31699280731351,31868262915601), powerIntervalFromScaled (117110226731/68526592000:ℚ) (31991635498316,32163536858642)⟩,⟨powerIntervalFromScaled (36960074805265889/25000000000000000:ℚ) (17688029482158,17702653871601), powerIntervalFromScaled (12317743163622059/8000000000000000:ℚ) (18768230982646,18785362107844)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (228519249321/137053184000:ℚ) (30325854060369,30481292413809), powerIntervalFromScaled (114723377587/68526592000:ℚ) (30593583936930,30751640153364)⟩,⟨powerIntervalFromScaled (663910683235941761/500000000000000000:ℚ) (15122574476120,15131641260270), powerIntervalFromScaled (346359280910817881/250000000000000000:ℚ) (16089216789977,16100308713158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (28111493551296,28245710891661), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28368520714626,28505160783537)⟩,⟨powerIntervalFromScaled (553192657782291761/500000000000000000:ℚ) (11589026470069,11591503439709), powerIntervalFromScaled (290197296665142881/250000000000000000:ℚ) (12429587817449,12433506020136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (31991635498316,32163536858642), powerIntervalFromScaled (176406946939/102789888000:ℚ) (32285437894173,32460285412788)⟩,⟨powerIntervalFromScaled (747199755133291761/500000000000000000:ℚ) (17967899943045,17983164836767), powerIntervalFromScaled (389075412396417881/250000000000000000:ℚ) (19063831449868,19081664515074)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950)⟩ ![
    ⟨⟨powerIntervalFromScaled (114723377587/68526592000:ℚ) (30593583936930,30751640153364), powerIntervalFromScaled (230374261027/137053184000:ℚ) (30862583058153,31023280528704)⟩,⟨powerIntervalFromScaled (26823791632407829/20000000000000000:ℚ) (15345176959709,15354702350981), powerIntervalFromScaled (1399342898183912161/1000000000000000000:ℚ) (16325324804130,16336924395811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28368520714626,28505160783537), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28626809636488,28765895240033)⟩,⟨powerIntervalFromScaled (22373665187799829/20000000000000000:ℚ) (11777411879452,11780204381038), powerIntervalFromScaled (1173604369316812161/1000000000000000000:ℚ) (12630263580062,12634538282140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (32285437894173,32460285412788), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32580688956057,32758509696675)⟩,⟨powerIntervalFromScaled (30207499546893829/20000000000000000:ℚ) (18248777016787,18264691084643), powerIntervalFromScaled (1572865814981012161/1000000000000000000:ℚ) (19360528649556,19379072954405)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (230374261027/137053184000:ℚ) (30862583058153,31023280528704), powerIntervalFromScaled (1445636043/856582400:ℚ) (31132852294805,31296214478830)⟩,⟨powerIntervalFromScaled (84657413050166203/62500000000000000:ℚ) (15568142554163,15578132001458), powerIntervalFromScaled (56528421854587527/40000000000000000:ℚ) (16561859789008,16573972940016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28626809636488,28765895240033), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28886361213115,29027915227274)⟩,⟨powerIntervalFromScaled (70683829164759953/62500000000000000:ℚ) (11966133292069,11969246274346), powerIntervalFromScaled (47455224848363527/40000000000000000:ℚ) (12831332847705,12835969390783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32580688956057,32758509696675), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32877389717490,33058210825087)⟩,⟨powerIntervalFromScaled (95395574912066203/62500000000000000:ℚ) (18530643950538,18547215793119), powerIntervalFromScaled (63576407239615527/40000000000000000:ℚ) (19658305411588,19677570185145)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187)⟩ ![
    ⟨⟨powerIntervalFromScaled (1445636043/856582400:ℚ) (31132852294805,31296214478830), powerIntervalFromScaled (232229272733/137053184000:ℚ) (31404392514751,31570442939648)⟩,⟨powerIntervalFromScaled (1367808239127395197/1000000000000000000:ℚ) (15791453405953,15801912275992), powerIntervalFromScaled (1427039842447658421/1000000000000000000:ℚ) (16798803331478,16811435847863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28886361213115,29027915227274), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29147176337642,29291221708085)⟩,⟨powerIntervalFromScaled (1143159130958395197/1000000000000000000:ℚ) (12155172720609,12158611055285), powerIntervalFromScaled (1199117719291358421/1000000000000000000:ℚ) (13032777101566,13037780747646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32877389717490,33058210825087), powerIntervalFromScaled (357263534933/205579776000:ℚ) (33175541208410,33359389908988)⟩,⟨powerIntervalFromScaled (1542261981395895197/1000000000000000000:ℚ) (18813484161407,18830722310119), powerIntervalFromScaled (1605934539381658421/1000000000000000000:ℚ) (19957144734078,19977139134886)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (232229272733/137053184000:ℚ) (31404392514751,31570442939648), powerIntervalFromScaled (116578389293/68526592000:ℚ) (31677204582970,31845966843990)⟩,⟨powerIntervalFromScaled (276211653192179519/200000000000000000:ℚ) (16015091839081,16026025416618), powerIntervalFromScaled (720415281565914069/500000000000000000:ℚ) (17036137194608,17049294797830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29147176337642,29291221708085), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29409255900135,29555815642022)⟩,⟨powerIntervalFromScaled (231067329649999519/200000000000000000:ℚ) (12344512379382,12348280861333), powerIntervalFromScaled (605907721467514069/500000000000000000:ℚ) (13234578022162,13239953953819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (33175541208410,33359389908988), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33475144455197,33662048055552)⟩,⟨powerIntervalFromScaled (311634627065359519/200000000000000000:ℚ) (19097281232507,19115194149647), powerIntervalFromScaled (811219342144014069/500000000000000000:ℚ) (20257029779505,20277762895636)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (116578389293/68526592000:ℚ) (31677204582970,31845966843990), powerIntervalFromScaled (234084284439/137053184000:ℚ) (31951289361579,32122787121640)⟩,⟨powerIntervalFromScaled (10892722538134211/7812500000000000:ℚ) (16239040351390,16250453839429), powerIntervalFromScaled (363645621876053379/250000000000000000:ℚ) (17273843314083,17287531641200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29409255900135,29555815642022), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29672600787608,29821697985394)⟩,⟨powerIntervalFromScaled (36483550518677469/31250000000000000:ℚ) (12534134679604,12538238027079), powerIntervalFromScaled (306118393469903379/250000000000000000:ℚ) (13436717484746,13442470805308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33475144455197,33662048055552), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33776200480700,33966186368190)⟩,⟨powerIntervalFromScaled (49189452253246219/31250000000000000:ℚ) (19382018909148,19400614987989), powerIntervalFromScaled (409730603039803379/250000000000000000:ℚ) (20557943871001,20579424720108)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (234084284439/137053184000:ℚ) (31951289361579,32122787121640), powerIntervalFromScaled (58752947573/34263296000:ℚ) (32226647709852,32400904699352)⟩,⟨powerIntervalFromScaled (1407438693633792673/1000000000000000000:ℚ) (16463281611016,16475180131028), powerIntervalFromScaled (1468295396991459491/1000000000000000000:ℚ) (17511903794724,17526128398582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29672600787608,29821697985394), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29937211884053,30088869691285)⟩,⟨powerIntervalFromScaled (1179569836236692673/1000000000000000000:ℚ) (12724022224835,12728465079675), powerIntervalFromScaled (1237091896184759491/1000000000000000000:ℚ) (13639177554883,13645313288621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33776200480700,33966186368190), powerIntervalFromScaled (90428293997/51394944000:ℚ) (34078710304264,34271805946577)⟩,⟨powerIntervalFromScaled (1589929805545892673/1000000000000000000:ℚ) (19667681095164,19686968660043), powerIntervalFromScaled (1655385521713959491/1000000000000000000:ℚ) (20859870488757,20882108018131)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (58752947573/34263296000:ℚ) (32226647709852,32400904699352), powerIntervalFromScaled (47187859229/27410636800:ℚ) (32503280484245,32680320500875)⟩,⟨powerIntervalFromScaled (1420568692088286591/1000000000000000000:ℚ) (16687798452961,16700187045105), powerIntervalFromScaled (1481969075313172461/1000000000000000000:ℚ) (17750300907140,17765067256568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29937211884053,30088869691285), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30203090070457,30357331709583)⟩,⟨powerIntervalFromScaled (1191625109508386591/1000000000000000000:ℚ) (12914157806625,12918944734474), powerIntervalFromScaled (1249670196183972461/1000000000000000000:ℚ) (13841940484218,13848463576536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (34078710304264,34271805946577), powerIntervalFromScaled (363196389673/205579776000:ℚ) (34382674941756,34578907886683)⟩,⟨powerIntervalFromScaled (1605774951529486591/1000000000000000000:ℚ) (19954251849371,19974239155776), powerIntervalFromScaled (1671827813893972461/1000000000000000000:ℚ) (21162793266566,21185796353195)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (47187859229/27410636800:ℚ) (32503280484245,32680320500875), powerIntervalFromScaled (6966670647/4030976000:ℚ) (32781188538409,32961035446974)⟩,⟨powerIntervalFromScaled (286731656439389831/200000000000000000:ℚ) (16912573875786,16925457499135), powerIntervalFromScaled (59824132337470803/40000000000000000:ℚ) (17989017084493,18004330564500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30203090070457,30357331709583), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30470236224826,30627084986999)⟩,⟨powerIntervalFromScaled (240727848163629831/200000000000000000:ℚ) (13104524400309,13109659890838), powerIntervalFromScaled (50488330497570803/40000000000000000:ℚ) (14044988706388,14051904024017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (34382674941756,34578907886683), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34688095405592,34887493280799)⟩,⟨powerIntervalFromScaled (324319545589609831/200000000000000000:ℚ) (20241715382155,20262410616813), powerIntervalFromScaled (67529963672770803/40000000000000000:ℚ) (21466695988481,21490473439116)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (6966670647/4030976000:ℚ) (32781188538409,32961035446974), powerIntervalFromScaled (237794307851/137053184000:ℚ) (33060372723217,33243050455449)⟩,⟨powerIntervalFromScaled (723353633976854003/500000000000000000:ℚ) (17137591038420,17150974571187), powerIntervalFromScaled (1509197884533145943/1000000000000000000:ℚ) (18228034919371,18243900831348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30470236224826,30627084986999), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30738651222211,30898130467095)⟩,⟨powerIntervalFromScaled (607806018297704003/500000000000000000:ℚ) (13295105160980,13300593628105), powerIntervalFromScaled (1274705885697745943/1000000000000000000:ℚ) (14248304833099,14255617164297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34688095405592,34887493280799), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34994972704762,35197563217563)⟩,⟨powerIntervalFromScaled (818698977336004003/500000000000000000:ℚ) (20530056052178,20551467333151), powerIntervalFromScaled (1704649160744545943/1000000000000000000:ℚ) (21771562585590,21796123136806)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (237794307851/137053184000:ℚ) (33060372723217,33243050455449), powerIntervalFromScaled (29840226713/17131648000:ℚ) (33340833886780,33526366441158)⟩,⟨powerIntervalFromScaled (291943091070975993/200000000000000000:ℚ) (17362833257079,17376721496843), powerIntervalFromScaled (304550518786794961/200000000000000000:ℚ) (18467337160767,18483760722688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30738651222211,30898130467095), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31008335934722,31170469090301)⟩,⟨powerIntervalFromScaled (245508661050855993/200000000000000000:ℚ) (13485883419602,13491729201714), powerIntervalFromScaled (257432571769654961/200000000000000000:ℚ) (14451871650338,14459585705091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34994972704762,35197563217563), powerIntervalFromScaled (45955753841/25697472000:ℚ) (35303307844856,35509118781989)⟩,⟨powerIntervalFromScaled (330635090701875993/200000000000000000:ℚ) (20819258363191,20841393739968), powerIntervalFromScaled (344205565603414961/200000000000000000:ℚ) (22077377132901,22102729451168)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (29840226713/17131648000:ℚ) (33340833886780,33526366441158), powerIntervalFromScaled (239649319557/137053184000:ℚ) (33622572874469,33810984316039)⟩,⟨powerIntervalFromScaled (1472682652360850807/1000000000000000000:ℚ) (17588284002284,17602681666226), powerIntervalFromScaled (307253445818121847/200000000000000000:ℚ) (18706906711172,18723893057804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31008335934722,31170469090301), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31279291231558,31444101793945)⟩,⟨powerIntervalFromScaled (1239432857155050807/1000000000000000000:ℚ) (13676842679271,13683050039463), powerIntervalFromScaled (259915795376241847/200000000000000000:ℚ) (14655672114749,14663792524978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (35303307844856,35509118781989), powerIntervalFromScaled (123043081471/68526592000:ℚ) (35613101828089,35822161055494)⟩,⟨powerIntervalFromScaled (1668930048168450807/1000000000000000000:ℚ) (21109306960968,21132174414565), powerIntervalFromScaled (347476980607221847/200000000000000000:ℚ) (22384123846340,22410276528089)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (239649319557/137053184000:ℚ) (33622572874469,33810984316039), powerIntervalFromScaled (24057682541/13705318400:ℚ) (33905590528931,34096904989128)⟩,⟨powerIntervalFromScaled (1485608668858580573/1000000000000000000:ℚ) (17813926895986,17828838621119), powerIntervalFromScaled (1549741584532801883/1000000000000000000:ℚ) (18946726623739,18964280806846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31279291231558,31444101793945), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31551517979021,31719029512271)⟩,⟨powerIntervalFromScaled (1251280504567480573/1000000000000000000:ℚ) (13867966611622,13874539737921), powerIntervalFromScaled (1311954036847101883/1000000000000000000:ℚ) (14859689350111,14868220669878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (35613101828089,35822161055494), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35924355653324,36136691115922)⟩,⟨powerIntervalFromScaled (1684661564220580573/1000000000000000000:ℚ) (21400186630326,21423794073385), powerIntervalFromScaled (1753720197212201883/1000000000000000000:ℚ) (22691787079825,22718748651526)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (24057682541/13705318400:ℚ) (33905590528931,34096904989128), powerIntervalFromScaled (241504331263/137053184000:ℚ) (34189887690112,34384129366581)⟩,⟨powerIntervalFromScaled (299698663325085191/200000000000000000:ℚ) (18039745708779,18055176052182), powerIntervalFromScaled (1563175456830534173/1000000000000000000:ℚ) (19186780099571,19204907088130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31551517979021,31719029512271), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31825017040544,31995253176462)⟩,⟨powerIntervalFromScaled (252617212326885191/200000000000000000:ℚ) (14059239053357,14066182058958), powerIntervalFromScaled (1324287837818634173/1000000000000000000:ℚ) (15063906643972,15072853349692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35924355653324,36136691115922), powerIntervalFromScaled (372095671783/205579776000:ℚ) (36237070316099,36452710037572)⟩,⟨powerIntervalFromScaled (340073965812945191/200000000000000000:ℚ) (21691882292265,21716237569150), powerIntervalFromScaled (1770033523929634173/1000000000000000000:ℚ) (23000351322477,23028130240711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (241504331263/137053184000:ℚ) (34189887690112,34384129366581), powerIntervalFromScaled (60607959279/34263296000:ℚ) (34475465195274,34672658351694)⟩,⟨powerIntervalFromScaled (1511336409293888219/1000000000000000000:ℚ) (18265724357208,18281677796270), powerIntervalFromScaled (1576568644554968387/1000000000000000000:ℚ) (19427050485068,19445755165480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31825017040544,31995253176462), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32099789276707,32272773714664)⟩,⟨powerIntervalFromScaled (1274849344337088219/1000000000000000000:ℚ) (14250644002911,14257960926412), powerIntervalFromScaled (1336580180851968387/1000000000000000000:ℚ) (15268307444383,15277673935041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (36237070316099,36452710037572), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36551246808652,36770218891222)⟩,⟨powerIntervalFromScaled (1716054671892588219/1000000000000000000:ℚ) (21984379001182,22009489888089), powerIntervalFromScaled (1786324698507768387/1000000000000000000:ℚ) (23309801195879,23338405847415)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (60607959279/34263296000:ℚ) (34475465195274,34672658351694), powerIntervalFromScaled (243359342969/137053184000:ℚ) (34762323879014,34962492844922)⟩,⟨powerIntervalFromScaled (1524137762317452663/1000000000000000000:ℚ) (18491846901173,18508327833825), powerIntervalFromScaled (1589920948241780667/1000000000000000000:ℚ) (19667521269383,19686808445688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32099789276707,32272773714664), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32375835545259,32551592052007)⟩,⟨powerIntervalFromScaled (1286570170460752663/1000000000000000000:ℚ) (14442165617226,14449860422871), powerIntervalFromScaled (1348830868950280667/1000000000000000000:ℚ) (15472875356763,15482665954126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36551246808652,36770218891222), powerIntervalFromScaled (375062099153/205579776000:ℚ) (36866886119942,37089218744159)⟩,⟨powerIntervalFromScaled (1731715923655252663/1000000000000000000:ℚ) (22277661942204,22303536147260), powerIntervalFromScaled (1802593538165480667/1000000000000000000:ℚ) (23620121451465,23649560153340)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (243359342969/137053184000:ℚ) (34762323879014,34962492844922), powerIntervalFromScaled (122143424411/68526592000:ℚ) (35050464573285,35253633743899)⟩,⟨powerIntervalFromScaled (61475887717465123/40000000000000000:ℚ) (18718097541391,18735110286353), powerIntervalFromScaled (1603232170354594017/1000000000000000000:ℚ) (19908176081936,19928050476037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32375835545259,32551592052007), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32653156701139,32831709110624)⟩,⟨powerIntervalFromScaled (51929934382445123/40000000000000000:ℚ) (14633788208638,14641864786556), powerIntervalFromScaled (1361039707027094017/1000000000000000000:ℚ) (15677594140851,15687813089694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (36866886119942,37089218744159), powerIntervalFromScaled (188272656419/102789888000:ℚ) (37183989235675,37409710660197)⟩,⟨powerIntervalFromScaled (69894136681177123/40000000000000000:ℚ) (22571716428567,22598361591938), powerIntervalFromScaled (1818839861984394017/1000000000000000000:ℚ) (23931296967949,23961577967551)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (122143424411/68526592000:ℚ) (35050464573285,35253633743899), powerIntervalFromScaled (9808574187/5482127360:ℚ) (35339888107410,35546081943461)⟩,⟨powerIntervalFromScaled (77480726007377717/50000000000000000:ℚ) (18944460616980,18962009413999), powerIntervalFromScaled (808251057625314189/500000000000000000:ℚ) (20148998690039,20169464941916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32653156701139,32831709110624), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32931753596498,33113125809678)⟩,⟨powerIntervalFromScaled (65494186646647717/50000000000000000:ℚ) (14825496241897,14833958408345), powerIntervalFromScaled (686603250936164189/500000000000000000:ℚ) (15882447707801,15893099176124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (37183989235675,37409710660197), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37502557138327,37731695699709)⟩,⟨powerIntervalFromScaled (88148349319327717/50000000000000000:ℚ) (22866527899125,22893951593125), powerIntervalFromScaled (917531745437714189/500000000000000000:ℚ) (24243312748883,24274444224033)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (9808574187/5482127360:ℚ) (35339888107410,35546081943461), powerIntervalFromScaled (15383866283/8565824000:ℚ) (35630595308104,35839838335659)⟩,⟨powerIntervalFromScaled (1562289564669233433/1000000000000000000:ℚ) (19170920603071,19189009613173), powerIntervalFromScaled (1629730589145576241/1000000000000000000:ℚ) (20389972996556,20411035664494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32931753596498,33113125809678), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33211627080713,33395843065378)⟩,⟨powerIntervalFromScaled (1321476113578033433/1000000000000000000:ℚ) (15017274331260,15026125828870), powerIntervalFromScaled (1385331062117476241/1000000000000000000:ℚ) (16087420117338,16098508196595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37502557138327,37731695699709), powerIntervalFromScaled (23719483763/12848736000:ℚ) (37822590807166,38055174919647)⟩,⟨powerIntervalFromScaled (1778556467760933433/1000000000000000000:ℚ) (23162081915903,23190291645100), powerIntervalFromScaled (1851264247544376241/1000000000000000000:ℚ) (24556153920253,24588143979288)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/8565824000:ℚ) (35630595308104,35839838335659), powerIntervalFromScaled (247069366381/137053184000:ℚ) (35922586999489,36134903809784)⟩,⟨powerIntervalFromScaled (393730537228341179/250000000000000000:ℚ) (19397462108535,19416095414264), powerIntervalFromScaled (25670584376266117/15625000000000000:ℚ) (20631083037669,20652746598480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33211627080713,33395843065378), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33492778000413,33679861791004)⟩,⟨powerIntervalFromScaled (333256331543566179/250000000000000000:ℚ) (15209107237693,15218351735719), powerIntervalFromScaled (21834581221922367/15625000000000000:ℚ) (16292495575039,16304024280363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (37822590807166,38055174919647), powerIntervalFromScaled (380994953893/205579776000:ℚ) (38144091218279,38380149373567)⟩,⟨powerIntervalFromScaled (448530424704891179/250000000000000000:ℚ) (23458364161740,23487367363071), powerIntervalFromScaled (58357561139354109/31250000000000000:ℚ) (24869805728169,24902662410034)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (247069366381/137053184000:ℚ) (35922586999489,36134903809784), powerIntervalFromScaled (123998436117/68526592000:ℚ) (36215864003115,36431279252381)⟩,⟨powerIntervalFromScaled (793756048476909271/500000000000000000:ℚ) (19624069873750,19643251479421), powerIntervalFromScaled (82803117894557827/50000000000000000:ℚ) (20872312980683,20894581829935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33492778000413,33679861791004), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33775207199497,33965182896923)⟩,⟨powerIntervalFromScaled (672265598523109271/500000000000000000:ℚ) (15400979866178,15410620960747), powerIntervalFromScaled (70472636117267827/50000000000000000:ℚ) (16497658429678,16509631700111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (38144091218279,38380149373567), powerIntervalFromScaled (63746361263/34263296000:ℚ) (38467059344587,38706620111657)⟩,⟨powerIntervalFromScaled (904831259416409271/500000000000000000:ℚ) (23755360438009,23785164480888), powerIntervalFromScaled (94179822190937827/50000000000000000:ℚ) (25184253536624,25217984810958)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (123998436117/68526592000:ℚ) (36215864003115,36431279252381), powerIntervalFromScaled (248924378087/137053184000:ℚ) (36510427137976,36728965547272)⟩,⟨powerIntervalFromScaled (800029617249200697/500000000000000000:ℚ) (19850728768470,19870462600417), powerIntervalFromScaled (834582637086083289/500000000000000000:ℚ) (21113647121933,21136525574177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33775207199497,33965182896923), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34058915519152,34251807290614)⟩,⟨powerIntervalFromScaled (677996777068300697/500000000000000000:ℚ) (15592877263112,15602918477476), powerIntervalFromScaled (710724724253183289/500000000000000000:ℚ) (16702893170695,16715314869420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (38467059344587,38706620111657), powerIntervalFromScaled (383961381263/205579776000:ℚ) (38791496155878,39034588180754)⟩,⟨powerIntervalFromScaled (912589384322800697/500000000000000000:ℚ) (24053056662403,24083668848838), powerIntervalFromScaled (949863768760183289/500000000000000000:ℚ) (25499482825320,25534096592547)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (248924378087/137053184000:ℚ) (36510427137976,36728965547272), powerIntervalFromScaled (12492594197/6852659200:ℚ) (36806277220527,37027963575572)⟩,⟨powerIntervalFromScaled (201570423607402359/125000000000000000:ℚ) (20077423789717,20097713696545), powerIntervalFromScaled (1682225962250775457/1000000000000000000:ℚ) (21355069884721,21378562173723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34058915519152,34251807290614), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34343903797872,34539735876687)⟩,⟨powerIntervalFromScaled (170926528372102359/125000000000000000:ℚ) (15784784613769,15795229398555), powerIntervalFromScaled (1433403192362275457/1000000000000000000:ℚ) (16908184425717,16921058340294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (38791496155878,39034588180754), powerIntervalFromScaled (96361148737/51394944000:ℚ) (39117402618819,39364054624374)⟩,⟨powerIntervalFromScaled (230083786331177359/125000000000000000:ℚ) (24351438866789,24382866431493), powerIntervalFromScaled (1915835067130975457/1000000000000000000:ℚ) (25815479187561,25850983278983)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (12492594197/6852659200:ℚ) (36806277220527,37027963575572), powerIntervalFromScaled (250779389793/137053184000:ℚ) (37103415064703,37328274215707)⟩,⟨powerIntervalFromScaled (1625024388925732367/1000000000000000000:ℚ) (20304140059776,20324989812612), powerIntervalFromScaled (52976382411068589/31250000000000000:ℚ) (21596565817324,21620676096297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34343903797872,34539735876687), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34630172871479,34828969556901)⟩,⟨powerIntervalFromScaled (1378787046660232367/1000000000000000000:ℚ) (15976687239871,15987538973340), powerIntervalFromScaled (45166055352299839/31250000000000000:ℚ) (17113516958170,17126846800768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (39117402618819,39364054624374), powerIntervalFromScaled (128975936211/68526592000:ℚ) (39444779696985,39695020482733)⟩,⟨powerIntervalFromScaled (1856136928754932367/1000000000000000000:ℚ) (24650493195124,24682743305634), powerIntervalFromScaled (60372464495524839/31250000000000000:ℚ) (26132228328205,26168630506094)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (250779389793/137053184000:ℚ) (37103415064703,37328274215707), powerIntervalFromScaled (125853447823/68526592000:ℚ) (37401841481934,37629898343436)⟩,⟨powerIntervalFromScaled (1637442065137339121/1000000000000000000:ℚ) (20530862824221,20552276116971), powerIntervalFromScaled (170821991558166107/100000000000000000:ℚ) (21838119591084,21862851932923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34630172871479,34828969556901), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34917723573139,35119509230187)⟩,⟨powerIntervalFromScaled (1390117845814939121/1000000000000000000:ℚ) (16168570597226,16179832585529), powerIntervalFromScaled (145718100425676107/100000000000000000:ℚ) (17318875664979,17332665072617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (39444779696985,39695020482733), powerIntervalFromScaled (194205511159/102789888000:ℚ) (39773628350878,40027486792768)⟩,⟨powerIntervalFromScaled (1871578528365539121/1000000000000000000:ℚ) (24950205901439,24983285658232), powerIntervalFromScaled (194797876051486107/100000000000000000:ℚ) (26449716061684,26487024019379)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (125853447823/68526592000:ℚ) (37401841481934,37629898343436), powerIntervalFromScaled (14860847147/8061952000:ℚ) (37701557281163,37932836831863)⟩,⟨powerIntervalFromScaled (1649816249457131053/1000000000000000000:ℚ) (20757577450017,20779557899620), powerIntervalFromScaled (6723253187010689/3906250000000000:ℚ) (22079715998511,22105074396027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34917723573139,35119509230187), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35206556733382,35411355792665)⟩,⟨powerIntervalFromScaled (1401404458577631053/1000000000000000000:ℚ) (16360420273447,16372095750882), powerIntervalFromScaled (22953198624295881/15625000000000000:ℚ) (17524245574320,17538498109108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (39773628350878,40027486792768), powerIntervalFromScaled (22934955059/12092928000:ℚ) (40103949537949,40361454588163)⟩,⟨powerIntervalFromScaled (1886994936351531053/1000000000000000000:ℚ) (25250563347882,25284479784494), powerIntervalFromScaled (15343863996130753/7812500000000000:ℚ) (26767928310075,26806149672079)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (14860847147/8061952000:ℚ) (37701557281163,37932836831863), powerIntervalFromScaled (31695238419/17131648000:ℚ) (38002563268863,38237090551459)⟩,⟨powerIntervalFromScaled (332429355069190717/200000000000000000:ℚ) (20984269423665,21006820570347), powerIntervalFromScaled (2709441809360199/1562500000000000:ℚ) (22321339951480,22347328317640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35206556733382,35411355792665), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35496673180122,35704510137666)⟩,⟨powerIntervalFromScaled (282529344113570717/200000000000000000:ℚ) (16552221985737,16564314115010), powerIntervalFromScaled (9254904478820171/6250000000000000:ℚ) (17729611843469,17744330992846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (40103949537949,40361454588163), powerIntervalFromScaled (16307393737/8565824000:ℚ) (40435744212617,40696924899370)⟩,⟨powerIntervalFromScaled (380477200204910717/200000000000000000:ℚ) (25551552002815,25586312085958), powerIntervalFromScaled (12375163704885171/6250000000000000:ℚ) (27086851101234,27125993423312)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (31695238419/17131648000:ℚ) (38002563268863,38237090551459), powerIntervalFromScaled (50897882641/27410636800:ℚ) (38304860249053,38542660370078)⟩,⟨powerIntervalFromScaled (1674433477737604927/1000000000000000000:ℚ) (21210924349412,21234049656949), powerIntervalFromScaled (1746889563473964937/1000000000000000000:ℚ) (22562976479457,22589598647624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35496673180122,35704510137666), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35788073738672,35998973155747)⟩,⟨powerIntervalFromScaled (1423844468863504927/1000000000000000000:ℚ) (16743961578757,16756473451243), powerIntervalFromScaled (1492520842040864937/1000000000000000000:ℚ) (17934959756691,17950148933673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (40435744212617,40696924899370), powerIntervalFromScaled (392860663373/205579776000:ℚ) (40769013326296,41033898753632)⟩,⟨powerIntervalFromScaled (1917751572113004927/1000000000000000000:ℚ) (25853158438962,25888769068649), powerIntervalFromScaled (1996013401829364937/1000000000000000000:ℚ) (27406470566979,27446541336257)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (50897882641/27410636800:ℚ) (38304860249053,38542660370078), powerIntervalFromScaled (127708459529/68526592000:ℚ) (38608449023314,38849547152975)⟩,⟨powerIntervalFromScaled (843338096507193219/500000000000000000:ℚ) (21437527947508,21461230803483), powerIntervalFromScaled (1759693055431637711/1000000000000000000:ℚ) (22804610727790,22831870451960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35788073738672,35998973155747), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36080759231764,36294745734715)⟩,⟨powerIntervalFromScaled (717498770988143219/500000000000000000:ℚ) (16935625022551,16948559658558), powerIntervalFromScaled (1504212913605637711/1000000000000000000:ℚ) (18140274723220,18155937266641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (40769013326296,41033898753632), powerIntervalFromScaled (197171938529/102789888000:ℚ) (41103757827409,41372377175003)⟩,⟨powerIntervalFromScaled (966545750369343219/500000000000000000:ℚ) (26155369331637,26191837341299), powerIntervalFromScaled (2011976057634437711/1000000000000000000:ℚ) (27726772941325,27767779576392)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (127708459529/68526592000:ℚ) (38608449023314,38849547152975), powerIntervalFromScaled (256344424911/137053184000:ℚ) (38913330390807,39157751762823)⟩,⟨powerIntervalFromScaled (849437379491270109/500000000000000000:ℚ) (21664066052501,21688349768562), powerIntervalFromScaled (1772453058505750761/1000000000000000000:ℚ) (23046227956031,23074128911079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36080759231764,36294745734715), powerIntervalFromScaled (29819712757/16446382080:ℚ) (36374730479564,36591828759643)⟩,⟨powerIntervalFromScaled (723052889913770109/500000000000000000:ℚ) (17127198410529,17140558759561), powerIntervalFromScaled (1515860758187750761/1000000000000000000:ℚ) (18345542275281,18361681450045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (41103757827409,41372377175003), powerIntervalFromScaled (131942363581/68526592000:ℚ) (41439978661412,41712361184374)⟩,⟨powerIntervalFromScaled (974202819696020109/500000000000000000:ℚ) (26458171456975,26495503613585), powerIntervalFromScaled (2027914000660850761/1000000000000000000:ℚ) (28047744558775,28089694409784)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (256344424911/137053184000:ℚ) (38913330390807,39157751762823), powerIntervalFromScaled (64317982691/34263296000:ℚ) (39219505148287,39467275059731)⟩,⟨powerIntervalFromScaled (1711029014850029311/1000000000000000000:ℚ) (21890524611610,21915392423736), powerIntervalFromScaled (892584699424712467/500000000000000000:ℚ) (23287813536331,23316359318252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (36374730479564,36591828759643), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36669988299695,36890223112888)⟩,⟨powerIntervalFromScaled (1457169023725729311/1000000000000000000:ℚ) (17318667957531,17332456898555), powerIntervalFromScaled (763732102082562467/500000000000000000:ℚ) (18550748066187,18567367063512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (41439978661412,41712361184374), powerIntervalFromScaled (99327576107/51394944000:ℚ) (41777676770816,42053851799490)⟩,⟨powerIntervalFromScaled (1963693841910529311/1000000000000000000:ℚ) (26761551690262,26799754694460), powerIntervalFromScaled (1021913536412662467/500000000000000000:ℚ) (28369371852651,28412272201424)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (64317982691/34263296000:ℚ) (39219505148287,39467275059731), powerIntervalFromScaled (258199436617/137053184000:ℚ) (39526974090122,39778117901258)⟩,⟨powerIntervalFromScaled (1723138801202677449/1000000000000000000:ℚ) (22116889683103,22142344751864), powerIntervalFromScaled (1797841904101257823/1000000000000000000:ℚ) (23529352951843,23558547078000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36669988299695,36890223112888), powerIntervalFromScaled (751057854043/411159552000:ℚ) (36966533507248,37189929674113)⟩,⟨powerIntervalFromScaled (1468187116343477449/1000000000000000000:ℚ) (17510019997937,17524240339648), powerIntervalFromScaled (1539023081386757823/1000000000000000000:ℚ) (18755877868485,18772979806159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (41777676770816,42053851799490), powerIntervalFromScaled (398793518113/205579776000:ℚ) (42116853095203,42396850034975)⟩,⟨powerIntervalFromScaled (1978955963455577449/1000000000000000000:ℚ) (27065497004282,27104577490496), powerIntervalFromScaled (2059715117472957823/1000000000000000000:ℚ) (28691641353477,28735499413609)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (258199436617/137053184000:ℚ) (39526974090122,39778117901258), powerIntervalFromScaled (25912694247/13705318400:ℚ) (39835738008303,40090281142433)⟩,⟨powerIntervalFromScaled (108450247498941511/62500000000000000:ℚ) (22343147434767,22369192845586), powerIntervalFromScaled (905235201681200909/500000000000000000:ℚ) (23770831795214,23800677704583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (36966533507248,37189929674113), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37264366914803,37490949320301)⟩,⟨powerIntervalFromScaled (92447493855979011/62500000000000000:ℚ) (17701240983837,17715895464928), powerIntervalFromScaled (775268610574600909/500000000000000000:ℚ) (18960917572165,18978505494792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (42116853095203,42396850034975), powerIntervalFromScaled (66712788633/34263296000:ℚ) (42457508571249,42741356902351)⟩,⟨powerIntervalFromScaled (124636991280697761/62500000000000000:ℚ) (27369994467723,27409959004297), powerIntervalFromScaled (1037788989677100909/500000000000000000:ℚ) (29014539687411,29059362604375)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (25912694247/13705318400:ℚ) (39835738008303,40090281142433), powerIntervalFromScaled (260054448323/137053184000:ℚ) (40145797692466,40403765635770)⟩,⟨powerIntervalFromScaled (87361216723380891/50000000000000000:ℚ) (22569284142367,22595922905789), powerIntervalFromScaled (364610945434448001/200000000000000000:ℚ) (24012235767077,24042736820495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37264366914803,37490949320301), powerIntervalFromScaled (756622889161/411159552000:ℚ) (37563489332447,37793282925775)⟩,⟨powerIntervalFromScaled (74504361255880891/50000000000000000:ℚ) (17892317483253,17907408772683), powerIntervalFromScaled (312401291234548001/200000000000000000:ℚ) (19165853182910,19183930062167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (42457508571249,42741356902351), powerIntervalFromScaled (401759945483/205579776000:ℚ) (42799644132744,43087373410061)⟩,⟨powerIntervalFromScaled (100470069538110891/50000000000000000:ℚ) (27675031243615,27715886332935), powerIntervalFromScaled (418283100920268001/200000000000000000:ℚ) (29338053574706,29383848425962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (260054448323/137053184000:ℚ) (40145797692466,40403765635770), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40457153929904,40718572231283)⟩,⟨powerIntervalFromScaled (879599884623187231/500000000000000000:ℚ) (22795286188197,22822521240150), powerIntervalFromScaled (917797353742764031/500000000000000000:ℚ) (24253550674601,24284710155015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (37563489332447,37793282925775), powerIntervalFromScaled (296642737/160609200:ℚ) (37863901567786,38096931362215)⟩,⟨powerIntervalFromScaled (750484466622237231/500000000000000000:ℚ) (18083236178425,18098766875692), powerIntervalFromScaled (786715310289364031/500000000000000000:ℚ) (19370670820403,19389239555293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (42799644132744,43087373410061), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43143260710609,43434900563487)⟩,⟨powerIntervalFromScaled (1012292206637087231/500000000000000000:ℚ) (27980594587829,28022346666449), powerIntervalFromScaled (1053613770352964031/500000000000000000:ℚ) (29662169828217,29708943623319)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T5Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T5Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T5Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T5Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T5Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T5Pack4Fast.wy smallRowParametersB7T5Pack4Fast.wz smallRowParametersB7T5Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5453333273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4517037273129/8000000000000:ℚ)):ℝ)*|v|^p+(((39337/250000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5818296273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3519944273129/8000000000000:ℚ)):ℝ)*|v|^p+(((11309/50000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB7T4Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB7T5Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
