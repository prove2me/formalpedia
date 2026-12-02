-- Prove2me | solution 1 for Hlawka310.small_row_band_6_packet_6_7_8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:22:16.772685+00:00
-- url     : https://prove2.me/submissions/b9967c85-fccb-48ad-9ff8-721f9ef313b0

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

def smallRowParametersB6T6Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(5745791273129/8000000000000:ℚ),(4871623273129/8000000000000:ℚ),(10393/125000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (747574441/6424368000:ℚ) (93937317676,95979816364)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106582072298699511/200000000000000000:ℚ) (3982035857455,3987386567934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (361578993766,367153283709)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (93937317676,95979816364), powerIntervalFromScaled (2978362567/12848736000:ℚ) (419087044191,425258559276)⟩,⟨powerIntervalFromScaled (95874840477412221/200000000000000000:ℚ) (3410663335063,3416017788195), powerIntervalFromScaled (14232389939305139/20000000000000000:ℚ) (6079166802107,6083580856994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (361578993766,367153283709), powerIntervalFromScaled (2782517559/8565824000:ℚ) (871608032611,881463911522)⟩,⟨powerIntervalFromScaled (86750733432492221/200000000000000000:ℚ) (2946457477542,2951712868328), powerIntervalFromScaled (13697106587125139/20000000000000000:ℚ) (5747608671958,5752252430800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943), powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770)⟩,⟨powerIntervalFromScaled (84137077027532221/200000000000000000:ℚ) (2817498151157,2822707747351), powerIntervalFromScaled (13589362035093139/20000000000000000:ℚ) (5681585806869,5686272028348)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/12848736000:ℚ) (419087044191,425258559276), powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403)⟩,⟨powerIntervalFromScaled (61729533804814209/100000000000000000:ℚ) (4937407975829,4942492183364), powerIntervalFromScaled (167039308959975673/200000000000000000:ℚ) (7683865401506,7686818207760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (871608032611,881463911522), powerIntervalFromScaled (927505853/2141456000:ℚ) (1627190059291,1640862566351)⟩,⟨powerIntervalFromScaled (55501107765334209/100000000000000000:ℚ) (4225934742843,4231246347028), powerIntervalFromScaled (157988889191575673/200000000000000000:ℚ) (7082515689976,7086079492080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770), powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000)⟩,⟨powerIntervalFromScaled (53068421128844209/100000000000000000:ℚ) (3957723989603,3963077425639), powerIntervalFromScaled (155391641601375673/200000000000000000:ℚ) (6912829326444,6916552341484)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403), powerIntervalFromScaled (19329518693/51394944000:ℚ) (1197849884423,1209621197614)⟩,⟨powerIntervalFromScaled (754400174679788151/1000000000000000000:ℚ) (6621188282789,6625170673038), powerIntervalFromScaled (404560900546845103/500000000000000000:ℚ) (7335466651003,7338782160464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1627190059291,1640862566351), powerIntervalFromScaled (927505853/2015488000:ℚ) (1855974818302,1870435407100)⟩,⟨powerIntervalFromScaled (688318753731188151/1000000000000000000:ℚ) (5790181748767,5794797539766), powerIntervalFromScaled (373566831238195103/500000000000000000:ℚ) (6528094130344,6532155412775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000), powerIntervalFromScaled (296642737/604646400:ℚ) (2132499697830,2147739753764)⟩,⟨powerIntervalFromScaled (660588319064788151/1000000000000000000:ℚ) (5452121948834,5456946968453), powerIntervalFromScaled (361444938993795103/500000000000000000:ℚ) (6220535398704,6224843413209)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (19329518693/51394944000:ℚ) (1197849884423,1209621197614), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410)⟩,⟨powerIntervalFromScaled (191572302760400783/250000000000000000:ℚ) (6774399712072,6778248124135), powerIntervalFromScaled (102544643906996823/125000000000000000:ℚ) (7484960756656,7488123521716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1855974818302,1870435407100), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2101063877079,2116224099828)⟩,⟨powerIntervalFromScaled (174143366849950783/250000000000000000:ℚ) (5892050111491,5896597135903), powerIntervalFromScaled (94318082233509323/125000000000000000:ℚ) (6623043539701,6627024338249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2132499697830,2147739753764), powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178)⟩,⟨powerIntervalFromScaled (166299763441200783/250000000000000000:ℚ) (5507883953506,5512676516316), powerIntervalFromScaled (90861521239409323/125000000000000000:ℚ) (6270984496352,6275253529998)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410), powerIntervalFromScaled (43108678441/102789888000:ℚ) (1517305619659,1530547890646)⟩,⟨powerIntervalFromScaled (785530506475409201/1000000000000000000:ℚ) (7024694364873,7028313091944), powerIntervalFromScaled (813744394839608349/1000000000000000000:ℚ) (7396857873613,7400111189088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2101063877079,2116224099828), powerIntervalFromScaled (34317716561/68526592000:ℚ) (2229772580800,2245246242256)⟩,⟨powerIntervalFromScaled (714060671314409201/1000000000000000000:ℚ) (6109700040573,6114091594351), powerIntervalFromScaled (744267653537308349/1000000000000000000:ℚ) (6491491448985,6495583221892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2561990231708,2578118759503)⟩,⟨powerIntervalFromScaled (680773419589709201/1000000000000000000:ℚ) (5697560889755,5702236938904), powerIntervalFromScaled (712963541554808349/1000000000000000000:ℚ) (6095971588585,6100373286963)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (43108678441/102789888000:ℚ) (1517305619659,1530547890646), powerIntervalFromScaled (437175413/1007744000:ℚ) (1632875046189,1646568857391)⟩,⟨powerIntervalFromScaled (788214885361508079/1000000000000000000:ℚ) (7059841078354,7063426501545), powerIntervalFromScaled (816271780293164319/1000000000000000000:ℚ) (7430491680655,7433710607387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34317716561/68526592000:ℚ) (2229772580800,2245246242256), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2362616508025,2378377692904)⟩,⟨powerIntervalFromScaled (715034001810208079/1000000000000000000:ℚ) (6121887562645,6126270072818), powerIntervalFromScaled (745025084179064319/1000000000000000000:ℚ) (6501158495874,6505242245169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2561990231708,2578118759503), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010)⟩,⟨powerIntervalFromScaled (679772988799608079/1000000000000000000:ℚ) (5685315884780,5689999736937), powerIntervalFromScaled (711803319088264319/1000000000000000000:ℚ) (6081464290348,6085876659890)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1632875046189,1646568857391), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1753031048181,1767154205265)⟩,⟨powerIntervalFromScaled (394920989320349379/500000000000000000:ℚ) (7081171698075,7084736784677), powerIntervalFromScaled (16354867981947881/20000000000000000:ℚ) (7450097842189,7453296620294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2362616508025,2378377692904), powerIntervalFromScaled (36172728267/68526592000:ℚ) (2499614450625,2515636025077)⟩,⟨powerIntervalFromScaled (357496898329749379/500000000000000000:ℚ) (6121383983162,6125766867711), powerIntervalFromScaled (14895385058275881/20000000000000000:ℚ) (6497892825964,6501979288097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2872036305711,2888595605359)⟩,⟨powerIntervalFromScaled (338848919315649379/500000000000000000:ℚ) (5659943202070,5664643100290), powerIntervalFromScaled (14191364466173881/20000000000000000:ℚ) (6053547746062,6057980508233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1753031048181,1767154205265), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527)⟩,⟨powerIntervalFromScaled (790413008063591451/1000000000000000000:ℚ) (7088662518671,7092220441309), powerIntervalFromScaled (163632121423891719/200000000000000000:ℚ) (7455659217363,7458852266526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36172728267/68526592000:ℚ) (2499614450625,2515636025077), powerIntervalFromScaled (927505853/1713164800:ℚ) (2640784794318,2657038427732)⟩,⟨powerIntervalFromScaled (713941954943091451/1000000000000000000:ℚ) (6108214063854,6112606717862), powerIntervalFromScaled (148700453375011719/200000000000000000:ℚ) (6481727485401,6485827341068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2872036305711,2888595605359), powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888)⟩,⟨powerIntervalFromScaled (674549613327491451/1000000000000000000:ℚ) (5621518770278,5626242652828), powerIntervalFromScaled (141252016273291719/200000000000000000:ℚ) (6012303445757,6016765992699)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2007204454923,2022113253807)⟩,⟨powerIntervalFromScaled (789929378238082913/1000000000000000000:ℚ) (7082318052206,7085882043222), powerIntervalFromScaled (817524966582250771/1000000000000000000:ℚ) (7447186664652,7450388439237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2640784794318,2657038427732), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2786145537534,2802601723436)⟩,⟨powerIntervalFromScaled (711880531275182913/1000000000000000000:ℚ) (6082429403518,6086841064713), powerIntervalFromScaled (741226408498050771/1000000000000000000:ℚ) (6452722073854,6456845814123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3201258151949,3218105855215)⟩,⟨powerIntervalFromScaled (670330118097282913/1000000000000000000:ℚ) (5570149477526,5574904826126), powerIntervalFromScaled (701880901764450771/1000000000000000000:ℚ) (5957843421233,5962344664618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2007204454923,2022113253807), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366)⟩,⟨powerIntervalFromScaled (394196340957012257/500000000000000000:ℚ) (7062170937334,7065754143802), powerIntervalFromScaled (815838252357579593/1000000000000000000:ℚ) (7424718970030,7427943814840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2786145537534,2802601723436), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2935714308959,2952342385045)⟩,⟨powerIntervalFromScaled (354405871523062257/500000000000000000:ℚ) (6044108451575,6048548066615), powerIntervalFromScaled (737944144096479593/1000000000000000000:ℚ) (6410962772853,6415120566082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3201258151949,3218105855215), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408)⟩,⟨powerIntervalFromScaled (332520663054912257/500000000000000000:ℚ) (5505973438305,5510767126808), powerIntervalFromScaled (696432882654979593/1000000000000000000:ℚ) (5890310506114,5894858726521)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2280022667827,2295609273269)⟩,⟨powerIntervalFromScaled (392902353326090517/500000000000000000:ℚ) (7028281936062,7031897275387), powerIntervalFromScaled (813102459938954017/1000000000000000000:ℚ) (7388322859189,7391584865850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2935714308959,2952342385045), powerIntervalFromScaled (39882751679/68526592000:ℚ) (3089508383883,3106276551250)⟩,⟨powerIntervalFromScaled (352368989427040517/500000000000000000:ℚ) (5993356610999,5997832702449), powerIntervalFromScaled (733658133886554017/1000000000000000000:ℚ) (6356562458924,6360764018447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3549819550408,3566802472825)⟩,⟨powerIntervalFromScaled (329342693348290517/500000000000000000:ℚ) (5429160382327,5433998525818), powerIntervalFromScaled (689918421601254017/1000000000000000000:ℚ) (5809878709710,5814481406480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2280022667827,2295609273269), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836)⟩,⟨powerIntervalFromScaled (782167443022876577/1000000000000000000:ℚ) (6980740018510,6984400034582), powerIntervalFromScaled (101164976910264613/125000000000000000:ℚ) (7338093094647,7341405958603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39882751679/68526592000:ℚ) (3089508383883,3106276551250), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3247544699450,3264420041077)⟩,⟨powerIntervalFromScaled (699661808298776577/1000000000000000000:ℚ) (5930306432537,5934826966530), powerIntervalFromScaled (91046405459564613/125000000000000000:ℚ) (6289660903709,6293915356274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3549819550408,3566802472825), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766)⟩,⟨powerIntervalFromScaled (651264634929876577/1000000000000000000:ℚ) (5339912172240,5344799976520), powerIntervalFromScaled (85292515878002113/125000000000000000:ℚ) (5716753711165,5721417452739)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339)⟩,⟨powerIntervalFromScaled (381082871531871109/500000000000000000:ℚ) (6721135900925,6725031468770), powerIntervalFromScaled (81344314377646269/100000000000000000:ℚ) (7392852122495,7396109518805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3247544699450,3264420041077), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3576410195016,3593396749822)⟩,⟨powerIntervalFromScaled (338462577557721109/500000000000000000:ℚ) (5650504847440,5655210672355), powerIntervalFromScaled (73103691551096269/100000000000000000:ℚ) (6323364945127,6327592879861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4109265699609,4126141443508)⟩,⟨powerIntervalFromScaled (311825342873421109/500000000000000000:ℚ) (5011951608482,5017002939320), powerIntervalFromScaled (68265118861856269/100000000000000000:ℚ) (5720566775380,5725228060600)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859)⟩,⟨powerIntervalFromScaled (149743154497087291/200000000000000000:ℚ) (6548327623302,6552371922540), powerIntervalFromScaled (799545790373230903/1000000000000000000:ℚ) (7208807132006,7212248584878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3576410195016,3593396749822), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3922440049655,3939393164066)⟩,⟨powerIntervalFromScaled (132186843552947291/200000000000000000:ℚ) (5456298997784,5461121614806), powerIntervalFromScaled (714366375062630903/1000000000000000000:ℚ) (6113527070902,6117915788691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4109265699609,4126141443508), powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988)⟩,⟨powerIntervalFromScaled (120506024814507291/200000000000000000:ℚ) (4765594455104,4770748148878), powerIntervalFromScaled (661080824603330903/1000000000000000000:ℚ) (5458069717336,5462891314452)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3743258742038,3760247559644)⟩,⟨powerIntervalFromScaled (139041067678848469/200000000000000000:ℚ) (5875127697338,5879686324262), powerIntervalFromScaled (9917235564722463/12500000000000000:ℚ) (7127608948399,7131129438424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3922440049655,3939393164066), powerIntervalFromScaled (12057576089/17131648000:ℚ) (4666487267137,4682906390334)⟩,⟨powerIntervalFromScaled (120587891065048469/200000000000000000:ℚ) (4770331580004,4775483477533), powerIntervalFromScaled (8820243519918713/12500000000000000:ℚ) (6004327078645,6008795338266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988), powerIntervalFromScaled (3856355581/5139494400:ℚ) (5361755229093,5377178051430)⟩,⟨powerIntervalFromScaled (106702457843128469/200000000000000000:ℚ) (3988617619731,3993967555057), powerIntervalFromScaled (8089729660374963/12500000000000000:ℚ) (5290967634377,5295881752297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3743258742038,3760247559644), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4519977614550,4536548075959)⟩,⟨powerIntervalFromScaled (128741037550406097/200000000000000000:ℚ) (5249478727215,5254414633909), powerIntervalFromScaled (185247714179702149/250000000000000000:ℚ) (6449722359882,6453848559450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/17131648000:ℚ) (4666487267137,4682906390334), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5480634599180,5495843947043)⟩,⟨powerIntervalFromScaled (109555120128726097/200000000000000000:ℚ) (4145581023862,4150907838783), powerIntervalFromScaled (162167001052227149/250000000000000000:ℚ) (5308793658571,5313698268922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/5139494400:ℚ) (5361755229093,5377178051430), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6297203772064,6310638945746)⟩,⟨powerIntervalFromScaled (93259220154666097/200000000000000000:ℚ) (3275400881349,3280736584911), powerIntervalFromScaled (144785302003327149/250000000000000000:ℚ) (4497409800674,4502653778647)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4519977614550,4536548075959), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (337846119272612769/500000000000000000:ℚ) (5635455058166,5640170285860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5480634599180,5495843947043), powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905)⟩,⟨powerIntervalFromScaled (381730885946527943/1000000000000000000:ℚ) (2444141925440,2449168859917), powerIntervalFromScaled (289813270041112769/500000000000000000:ℚ) (4502924661296,4508167012851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6297203772064,6310638945746), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (248984811396912769/500000000000000000:ℚ) (3605944061209,3611311857374)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874)⟩,⟨powerIntervalFromScaled (195886748063/5000000000000:ℚ) (87430385071,88036771674), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905), powerIntervalFromScaled (927505853/856582400:ℚ) (11874699442666,11884149356347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90375262535631531/200000000000000000:ℚ) (3128285755197,3133591802618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (498512344160730903/1000000000000000000:ℚ) (3611694962543,3617062913651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11874699442666,11884149356347), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17605733256075,17651897834199)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (581817177984130903/1000000000000000000:ℚ) (4527843618902,4533078498878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745), powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (844815839059830903/1000000000000000000:ℚ) (7813679406160,7816491126442)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (34137785149/25697472000:ℚ) (18468221250314,18520747810808)⟩,⟨powerIntervalFromScaled (112371252240328563/500000000000000000:ℚ) (1126002832531,1129594692324), powerIntervalFromScaled (94760006059955673/200000000000000000:ℚ) (3352799809291,3358147217689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17605733256075,17651897834199), powerIntervalFromScaled (927505853/685265920:ℚ) (19228626079952,19286917796995)⟩,⟨powerIntervalFromScaled (153727861383528563/500000000000000000:ℚ) (1780921952148,1785408868253), powerIntervalFromScaled (110083405783695673/200000000000000000:ℚ) (4174858859023,4180180392409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956), powerIntervalFromScaled (296642737/205579776:ℚ) (22079396318855,22160508843426)⟩,⟨powerIntervalFromScaled (284236146769578563/500000000000000000:ℚ) (4376720313514,4381997394544), powerIntervalFromScaled (167555226712315673/200000000000000000:ℚ) (7718609823056,7721525178868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (34137785149/25697472000:ℚ) (18468221250314,18520747810808), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412)⟩,⟨powerIntervalFromScaled (31053945931984209/100000000000000000:ℚ) (1807114530454,1811628863800), powerIntervalFromScaled (579890312220259183/1000000000000000000:ℚ) (4505922818576,4511164281796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19228626079952,19286917796995), powerIntervalFromScaled (12057576089/8565824000:ℚ) (20928604314858,21000284374346)⟩,⟨powerIntervalFromScaled (38657994228364209/100000000000000000:ℚ) (2489696495777,2494749938122), powerIntervalFromScaled (648777852113659183/1000000000000000000:ℚ) (5310108930348,5315012835735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22079396318855,22160508843426), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272)⟩,⟨powerIntervalFromScaled (67165696617394209/100000000000000000:ℚ) (5586286801669,5591032339499), powerIntervalFromScaled (961664700006259183/1000000000000000000:ℚ) (9444180192581,9444967833499)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22110109084831,22191477248877)⟩,⟨powerIntervalFromScaled (394834894738282113/1000000000000000000:ℚ) (2567857176524,2572953278454), powerIntervalFromScaled (13695619072411139/20000000000000000:ℚ) (5746695522134,5751339875836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (20928604314858,21000284374346), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22706153321865,22792521801336)⟩,⟨powerIntervalFromScaled (463176153697282113/1000000000000000000:ℚ) (3243389142838,3248719229070), powerIntervalFromScaled (14897708177329139/20000000000000000:ℚ) (6499375484991,6503460715754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261)⟩,⟨powerIntervalFromScaled (773456472605682113/1000000000000000000:ℚ) (6867296863924,6871061574481), powerIntervalFromScaled (21689502207179139/20000000000000000:ℚ) (11257703711414,11259651643778)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22110109084831,22191477248877), powerIntervalFromScaled (25230546241/17131648000:ℚ) (23075728625635,23165234348230)⟩,⟨powerIntervalFromScaled (265368711215812461/500000000000000000:ℚ) (3958304560601,3963657934083), powerIntervalFromScaled (688716577228437637/1000000000000000000:ℚ) (5795078234006,5799690779006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22706153321865,22792521801336), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23624164288567,23718376368688)⟩,⟨powerIntervalFromScaled (295170923067512461/500000000000000000:ℚ) (4625226435945,4630430209849), powerIntervalFromScaled (744030779274237637/1000000000000000000:ℚ) (6488469169982,6492563447067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609)⟩,⟨powerIntervalFromScaled (463487748879212461/500000000000000000:ℚ) (8949980240685,8951428259341), powerIntervalFromScaled (1097414947166337637/1000000000000000000:ℚ) (11454468947667,11456740843161)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (25230546241/17131648000:ℚ) (23075728625635,23165234348230), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757)⟩,⟨powerIntervalFromScaled (114818584175632221/200000000000000000:ℚ) (4440172809008,4445433082655), powerIntervalFromScaled (5901646908308221/8000000000000000:ℚ) (6407934540188,6412094787432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23624164288567,23718376368688), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24561743019524,24664137829156)⟩,⟨powerIntervalFromScaled (125787297434272221/200000000000000000:ℚ) (5074218843158,5079241471828), powerIntervalFromScaled (6303697183827421/8000000000000000:ℚ) (7056529608006,7060118179935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309)⟩,⟨powerIntervalFromScaled (195836050988252221/200000000000000000:ℚ) (9696888269221,9697323545229), powerIntervalFromScaled (9243499027949821/8000000000000000:ℚ) (12349853634481,12353660958627)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25073640425145,25180573788754)⟩,⟨powerIntervalFromScaled (154258351694801307/250000000000000000:ℚ) (4934343303601,4939428827836), powerIntervalFromScaled (157263536372619511/200000000000000000:ℚ) (7034995140507,7038604133383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24561743019524,24664137829156), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25518946011802,25629867256693)⟩,⟨powerIntervalFromScaled (166713192410526307/250000000000000000:ℚ) (5527927618175,5532708312910), powerIntervalFromScaled (166249405731399511/200000000000000000:ℚ) (7630765682341,7633775281393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828)⟩,⟨powerIntervalFromScaled (257749189632201307/250000000000000000:ℚ) (10456026003289,10456706989129), powerIntervalFromScaled (242622165594099511/200000000000000000:ℚ) (13260634182225,13266100821815)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25073640425145,25180573788754), powerIntervalFromScaled (158799345871/102789888000:ℚ) (25587058566105,25698593001398)⟩,⟨powerIntervalFromScaled (13782562380577443/20000000000000000:ℚ) (5800144944772,5804754124579), powerIntervalFromScaled (39108452880801549/50000000000000000:ℚ) (6980761099858,6984421096223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25518946011802,25629867256693), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26004924030487,26120238797197)⟩,⟨powerIntervalFromScaled (14673173553891443/20000000000000000:ℚ) (6356569351913,6360770905934), powerIntervalFromScaled (41216681859796549/50000000000000000:ℚ) (7538098847634,7541206266872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29860324992720,30011938089345)⟩,⟨powerIntervalFromScaled (22239876605491443/20000000000000000:ℚ) (11677441840290,11680086820463), powerIntervalFromScaled (60675178320536549/50000000000000000:ℚ) (13266906082553,13272384473456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (158799345871/102789888000:ℚ) (25587058566105,25698593001398), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252)⟩,⟨powerIntervalFromScaled (710890326872701519/1000000000000000000:ℚ) (6070056026324,6074476752050), powerIntervalFromScaled (402780327348993731/500000000000000000:ℚ) (7288282736817,7291645538777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26004924030487,26120238797197), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26495828921193,26615624826572)⟩,⟨powerIntervalFromScaled (752676873310901519/1000000000000000000:ℚ) (6599072672896,6603073978639), powerIntervalFromScaled (422446358214993731/500000000000000000:ℚ) (7814719648529,7817530225484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29860324992720,30011938089345), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053)⟩,⟨powerIntervalFromScaled (1138216969534201519/1000000000000000000:ℚ) (12081899540199,12085237086513), powerIntervalFromScaled (620721743639043731/500000000000000000:ℚ) (13715488025129,13721818028030)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252), powerIntervalFromScaled (161765773241/102789888000:ℚ) (26630682053619,26751716415508)⟩,⟨powerIntervalFromScaled (732544545557643977/1000000000000000000:ℚ) (6342452234421,6346665035374), powerIntervalFromScaled (12950778509129973/15625000000000000:ℚ) (7598593080419,7601636828042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26495828921193,26615624826572), powerIntervalFromScaled (108518184801/68526592000:ℚ) (26991667513867,27116032731008)⟩,⟨powerIntervalFromScaled (771520470976543977/1000000000000000000:ℚ) (6842164278173,6845951815219), powerIntervalFromScaled (13520022752098723/15625000000000000:ℚ) (8092143926253,8094642470302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30993359685058,31156097073623)⟩,⟨powerIntervalFromScaled (1164338554960043977/1000000000000000000:ℚ) (12489083206128,12493137997810), powerIntervalFromScaled (39665246574869321/31250000000000000:ℚ) (14167189465387,14174398697305)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (161765773241/102789888000:ℚ) (26630682053619,26751716415508), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27160903987254,27286838554471)⟩,⟨powerIntervalFromScaled (377044785381496059/500000000000000000:ℚ) (6617200485984,6621186294963), powerIntervalFromScaled (5325220230369493/6250000000000000:ℚ) (7911557337183,7914260600305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (26991667513867,27116032731008), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27492446589176,27621469844033)⟩,⟨powerIntervalFromScaled (395094058393896059/500000000000000000:ℚ) (7085712073452,7089272819172), powerIntervalFromScaled (5534364786345743/6250000000000000:ℚ) (8370235067850,8372406922474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30993359685058,31156097073623), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216)⟩,⟨powerIntervalFromScaled (595178666953446059/500000000000000000:ℚ) (12898871247697,12903667483973), powerIntervalFromScaled (4053235607917559/3125000000000000:ℚ) (14621884905558,14630000481062)⟩⟩])

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27160903987254,27286838554471), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27696743665829,27827679492710)⟩,⟨powerIntervalFromScaled (38776211187785249/50000000000000000:ℚ) (6894171964211,6897912117392), powerIntervalFromScaled (437557794777013263/500000000000000000:ℚ) (8227044681635,8229386459632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27492446589176,27621469844033), powerIntervalFromScaled (6492540971/4030976000:ℚ) (27998172879277,28131943447331)⟩,⟨powerIntervalFromScaled (40433924197395249/50000000000000000:ℚ) (7329587608309,7332909034514), powerIntervalFromScaled (452770992508063263/500000000000000000:ℚ) (8648859947688,8650690987268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428)⟩,⟨powerIntervalFromScaled (60813604005300249/50000000000000000:ℚ) (13311144842607,13316706244333), powerIntervalFromScaled (662342323862913263/500000000000000000:ℚ) (15079451543985,15088500076511)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27696743665829,27827679492710), powerIntervalFromScaled (330947614907/205579776000:ℚ) (27966772704247,28100247264114)⟩,⟨powerIntervalFromScaled (203265513951604751/250000000000000000:ℚ) (7387785759732,7391048312840), powerIntervalFromScaled (435344765723483191/500000000000000000:ℚ) (8166242429807,8168655267184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (27998172879277,28131943447331), powerIntervalFromScaled (221673898867/137053184000:ℚ) (28252893320596,28389071194381)⟩,⟨powerIntervalFromScaled (210801244287804751/250000000000000000:ℚ) (7791892609131,7794728228817), powerIntervalFromScaled (449785962236833191/500000000000000000:ℚ) (8565568911164,8567503222068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32441570509822,32618807726642)⟩,⟨powerIntervalFromScaled (314574074515054751/250000000000000000:ℚ) (13988328763024,13995187287376), powerIntervalFromScaled (661272788849883191/500000000000000000:ℚ) (15043893659953,15052868955410)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (330947614907/205579776000:ℚ) (27966772704247,28100247264114), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176)⟩,⟨powerIntervalFromScaled (82385025425683411/100000000000000000:ℚ) (7531633014462,7534747197407), powerIntervalFromScaled (881992865836992647/1000000000000000000:ℚ) (8321802806807,8324032538168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (28252893320596,28389071194381), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28508853068572,28647460771546)⟩,⟨powerIntervalFromScaled (85246231589173411/100000000000000000:ℚ) (7917359586541,7920056364674), powerIntervalFromScaled (909314139973992647/1000000000000000000:ℚ) (8701618320508,8703383340661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32441570509822,32618807726642), powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210)⟩,⟨powerIntervalFromScaled (127133003481433411/100000000000000000:ℚ) (14200499145900,14207774057222), powerIntervalFromScaled (1336137583940392647/1000000000000000000:ℚ) (15270284061822,15279727733280)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176), powerIntervalFromScaled (111304680759/68526592000:ℚ) (28511054235265,28649682880660)⟩,⟨powerIntervalFromScaled (33384415571103913/40000000000000000:ℚ) (7675977405482,7678938682238), powerIntervalFromScaled (44663452099728587/50000000000000000:ℚ) (8477911825481,8479953546833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28508853068572,28647460771546), powerIntervalFromScaled (223528910573/137053184000:ℚ) (28766052951416,28907113074810)⟩,⟨powerIntervalFromScaled (34466990945659913/40000000000000000:ℚ) (8042846085935,8045401103801), powerIntervalFromScaled (45950603070478587/50000000000000000:ℚ) (8837721069610,8839313632559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33030809429785,33214033557610)⟩,⟨powerIntervalFromScaled (51373490564555913/40000000000000000:ℚ) (14413239739102,14420936814104), powerIntervalFromScaled (67485205484478587/50000000000000000:ℚ) (15497310858367,15507229155295)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (111304680759/68526592000:ℚ) (28511054235265,28649682880660), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28785308738853,28926552901302)⟩,⟨powerIntervalFromScaled (105667790167990439/125000000000000000:ℚ) (7820804215919,7823608101304), powerIntervalFromScaled (904517908233503023/1000000000000000000:ℚ) (8634554468934,8636403329076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (28766052951416,28907113074810), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29024493794442,29168028997064)⟩,⟨powerIntervalFromScaled (108855274119877939/125000000000000000:ℚ) (8168337214841,8170747614990), powerIntervalFromScaled (928665517809703023/1000000000000000000:ℚ) (8973861773376,8975278776886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33030809429785,33214033557610), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766)⟩,⟨powerIntervalFromScaled (162164730099490439/125000000000000000:ℚ) (14626536573268,14634661528970), powerIntervalFromScaled (1363244997279903023/1000000000000000000:ℚ) (15724959680299,15735358790639)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28785308738853,28926552901302), powerIntervalFromScaled (336880469647/205579776000:ℚ) (29060973735569,29204859173845)⟩,⟨powerIntervalFromScaled (107005739041686727/125000000000000000:ℚ) (7966098932879,7968740992490), powerIntervalFromScaled (915739314389756849/1000000000000000000:ℚ) (8791715918322,8793367118789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29024493794442,29168028997064), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29284176420096,29430209428128)⟩,⟨powerIntervalFromScaled (109995552236549227/125000000000000000:ℚ) (8293818266084,8296081252079), powerIntervalFromScaled (938274339818056849/1000000000000000000:ℚ) (9110025228971,9111263634787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33625748109206,33815066936073)⟩,⟨powerIntervalFromScaled (163783952643061727/125000000000000000:ℚ) (14840375822195,14848934316048), powerIntervalFromScaled (1376760090612556849/1000000000000000000:ℚ) (15953216299935,15964102350202)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (336880469647/205579776000:ℚ) (29060973735569,29204859173845), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29338050221578,29484602776066)⟩,⟨powerIntervalFromScaled (173344205100231129/200000000000000000:ℚ) (8111847241312,8114323091443), powerIntervalFromScaled (926933111793839701/1000000000000000000:ℚ) (8949381547069,8950830342062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29284176420096,29430209428128), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29545101647969,29693655254775)⟩,⟨powerIntervalFromScaled (177808258790771129/200000000000000000:ℚ) (8419274713445,8421387549612), powerIntervalFromScaled (947838359664739701/1000000000000000000:ℚ) (9246196411650,9247253245264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33625748109206,33815066936073), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428)⟩,⟨powerIntervalFromScaled (264639692572971129/200000000000000000:ℚ) (15054743799612,15063741429617), powerIntervalFromScaled (1390249235130039701/1000000000000000000:ℚ) (16182066628073,16193445683460)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29338050221578,29484602776066), powerIntervalFromScaled (339846897017/205579776000:ℚ) (29616539189367,29765784781812)⟩,⟨powerIntervalFromScaled (877367525453940689/1000000000000000000:ℚ) (8258035018153,8260340325719), powerIntervalFromScaled (938099153243157179/1000000000000000000:ℚ) (9107536915319,9108778611636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29545101647969,29693655254775), powerIntervalFromScaled (45447786797/27410636800:ℚ) (29807270294829,29958367360757)⟩,⟨powerIntervalFromScaled (898072668093040689/1000000000000000000:ℚ) (8544692207477,8546652218650), powerIntervalFromScaled (957357411137657179/1000000000000000000:ℚ) (9382360470754,9383232821159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34226394090057,34421916027253)⟩,⟨powerIntervalFromScaled (1336098225057940689/1000000000000000000:ℚ) (15269626956061,15279069260898), powerIntervalFromScaled (1403712277787257179/1000000000000000000:ℚ) (16411496710941,16423374775422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (339846897017/205579776000:ℚ) (29616539189367,29765784781812), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29896441627776,30048406261029)⟩,⟨powerIntervalFromScaled (887985278126788091/1000000000000000000:ℚ) (8404648326738,8406778809186), powerIntervalFromScaled (474618646488135337/500000000000000000:ℚ) (9266167764665,9267197721625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (29807270294829,29958367360757), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30070683174634,30224346626822)⟩,⟨powerIntervalFromScaled (907058388672988091/1000000000000000000:ℚ) (8670056571521,8671861142781), powerIntervalFromScaled (483415664777785337/500000000000000000:ℚ) (9518502725868,9519187745313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34226394090057,34421916027253), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520)⟩,⟨powerIntervalFromScaled (1348970768195788091/1000000000000000000:ℚ) (15485011875898,15494904335051), powerIntervalFromScaled (708574533512685337/500000000000000000:ℚ) (16641492727286,16653875743728)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29896441627776,30048406261029), powerIntervalFromScaled (114271108129/68526592000:ℚ) (30177758522026,30332468279796)⟩,⟨powerIntervalFromScaled (898574150759030963/1000000000000000000:ℚ) (8551673411477,8553624836696), powerIntervalFromScaled (240086846661744357/250000000000000000:ℚ) (9425260013098,9426073642462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30070683174634,30224346626822), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30335341098556,30491593930741)⟩,⟨powerIntervalFromScaled (915998305444830963/1000000000000000000:ℚ) (8795353797853,8797000374273), powerIntervalFromScaled (244064987935369357/250000000000000000:ℚ) (9654608663133,9655103566876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34832754862346,35034588940781)⟩,⟨powerIntervalFromScaled (1361815954096930963/1000000000000000000:ℚ) (15700885274392,15711233308273), powerIntervalFromScaled (357639863186369357/250000000000000000:ℚ) (16872040985554,16884934835823)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (114271108129/68526592000:ℚ) (30177758522026,30332468279796), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351)⟩,⟨powerIntervalFromScaled (454567005935742527/500000000000000000:ℚ) (8699096692757,8700864878984), powerIntervalFromScaled (12142866141239617/12500000000000000:ℚ) (9584799750179,9585392516065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30335341098556,30491593930741), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30601244875004,30760110147327)⟩,⟨powerIntervalFromScaled (462446134762242527/500000000000000000:ℚ) (8920570044014,8922056130387), powerIntervalFromScaled (12320538949959617/12500000000000000:ℚ) (9790663931704,9790965997759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34832754862346,35034588940781), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190)⟩,⟨powerIntervalFromScaled (687316822951742527/500000000000000000:ℚ) (15917233994933,15928042965016), powerIntervalFromScaled (18049291078538367/12500000000000000:ℚ) (17103127921164,17116538426237)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351), powerIntervalFromScaled (345779751757/205579776000:ℚ) (30744639601012,30904918181128)⟩,⟨powerIntervalFromScaled (459832365621818709/500000000000000000:ℚ) (8846904762075,8848485577797), powerIntervalFromScaled (245620716335697973/250000000000000000:ℚ) (9744773232422,9745140651216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30601244875004,30760110147327), powerIntervalFromScaled (230948957397/137053184000:ℚ) (30868395309639,31029896148459)⟩,⟨powerIntervalFromScaled (466870066684618709/500000000000000000:ℚ) (9045691629265,9047014789842), powerIntervalFromScaled (248745165518972973/250000000000000000:ℚ) (9926654340343,9926760909226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35444837864897,35653093731527)⟩,⟨powerIntervalFromScaled (693711854028968709/500000000000000000:ℚ) (16134045006338,16145320215286), powerIntervalFromScaled (364325105095672973/250000000000000000:ℚ) (17334740093873,17348673013954)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (243/256:ℚ) (8930687418867,8935342949059)⟩ ![
    ⟨⟨powerIntervalFromScaled (345779751757/205579776000:ℚ) (30744639601012,30904918181128), powerIntervalFromScaled (693042717199/411159552000:ℚ) (30887245435152,31048932648825)⟩,⟨powerIntervalFromScaled (939144271078765629/1000000000000000000:ℚ) (9122384737237,9123606784402), powerIntervalFromScaled (489535207867071617/500000000000000000:ℚ) (9695296979756,9695734504859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (30868395309639,31029896148459), powerIntervalFromScaled (462825420647/274106368000:ℚ) (31002438274802,31165265589894)⟩,⟨powerIntervalFromScaled (951519841941465629/1000000000000000000:ℚ) (9298782988873,9299768918838), powerIntervalFromScaled (495351854920521617/500000000000000000:ℚ) (9864291870573,9864488429585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35444837864897,35653093731527), powerIntervalFromScaled (148024725763/82231910400:ℚ) (35598753580937,35808632098810)⟩,⟨powerIntervalFromScaled (1409164097467265629/1000000000000000000:ℚ) (16504693147662,16516775258364), powerIntervalFromScaled (727520180366321617/500000000000000000:ℚ) (17295481710409,17309325760378)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8930687418867,8935342949059), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (693042717199/411159552000:ℚ) (30887245435152,31048932648825), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31030205738355,31193308176779)⟩,⟨powerIntervalFromScaled (94442676330618831/100000000000000000:ℚ) (9197549242087,9198671279967), powerIntervalFromScaled (984536128139687277/1000000000000000000:ℚ) (9774581352690,9774906357600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (462825420647/274106368000:ℚ) (31002438274802,31165265589894), powerIntervalFromScaled (927505853/548212736:ℚ) (31136793205401,31300952803102)⟩,⟨powerIntervalFromScaled (95594604727118831/100000000000000000:ℚ) (9362132045896,9363031986011), powerIntervalFromScaled (995300590771987277/1000000000000000000:ℚ) (9931324235267,9931424042406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (35598753580937,35808632098810), powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228)⟩,⟨powerIntervalFromScaled (141557757788468831/100000000000000000:ℚ) (16614541617413,16626865221299), powerIntervalFromScaled (1461658868784587277/1000000000000000000:ℚ) (17410527788710,17424632639017)⟩⟩]))

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (245/256:ℚ) (9090958565276,9094952121544)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31030205738355,31193308176779), powerIntervalFromScaled (696009144569/411159552000:ℚ) (31173520631890,31338044896237)⟩,⟨powerIntervalFromScaled (118712739755138083/125000000000000000:ℚ) (9272803828163,9273824840690), powerIntervalFromScaled (197998931546624949/200000000000000000:ℚ) (9853965168619,9854176573932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31136793205401,31300952803102), powerIntervalFromScaled (464680432353/274106368000:ℚ) (31271460201383,31436957896252)⟩,⟨powerIntervalFromScaled (120045083093213083/125000000000000000:ℚ) (9425450662565,9426264030332), powerIntervalFromScaled (199977191546924949/200000000000000000:ℚ) (9998331647938,9998334080732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228), powerIntervalFromScaled (49539337079/27410636800:ℚ) (35907659776875,36120804309067)⟩,⟨powerIntervalFromScaled (177748011942475583/125000000000000000:ℚ) (16724500045082,16737066448508), powerIntervalFromScaled (293654119803224949/200000000000000000:ℚ) (17525695997655,17540063039704)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9090958565276,9094952121544), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (696009144569/411159552000:ℚ) (31173520631890,31338044896237), powerIntervalFromScaled (348746179127/205579776000:ℚ) (31317190236810,31483142938212)⟩,⟨powerIntervalFromScaled (477484859701496541/500000000000000000:ℚ) (9348146877748,9349065855139), powerIntervalFromScaled (248861496843397689/250000000000000000:ℚ) (9933446771788,9933543504556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (464680432353/274106368000:ℚ) (31271460201383,31436957896252), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31406439362525,31573280977332)⟩,⟨powerIntervalFromScaled (482381838176146541/500000000000000000:ℚ) (9488737181923,9489463402226), powerIntervalFromScaled (251114947821397689/250000000000000000:ℚ) (10065216841054,10065312397419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (35907659776875,36120804309067), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36062650486103,36277438400405)⟩,⟨powerIntervalFromScaled (714191816950746541/500000000000000000:ℚ) (16834566842942,16847377344931), powerIntervalFromScaled (368718883398222689/250000000000000000:ℚ) (17640984706095,17655615323774)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (247/256:ℚ) (9252767805254,9256079880952)⟩ ![
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (31317190236810,31483142938212), powerIntervalFromScaled (232991857313/137053184000:ℚ) (31461214673950,31628602433487)⟩,⟨powerIntervalFromScaled (120028768948240489/125000000000000000:ℚ) (9423576782747,9424392721491), powerIntervalFromScaled (40035604000007141/40000000000000000:ℚ) (10013005509674,10013024515950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31406439362525,31573280977332), powerIntervalFromScaled (466535444059/274106368000:ℚ) (31541730788436,31709922154154)⟩,⟨powerIntervalFromScaled (121144383019677989/125000000000000000:ℚ) (9551989956329,9552628461418), powerIntervalFromScaled (40360882882675141/40000000000000000:ℚ) (10132070629140,10132264781820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36062650486103,36277438400405), powerIntervalFromScaled (149211296711/82231910400:ℚ) (36217999755407,36434437981116)⟩,⟨powerIntervalFromScaled (179347022064402989/125000000000000000:ℚ) (16944740430512,16957796322758), powerIntervalFromScaled (59258946190523141/40000000000000000:ℚ) (17756392290101,17771287859787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9252767805254,9256079880952), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (232991857313/137053184000:ℚ) (31461214673950,31628602433487), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613)⟩,⟨powerIntervalFromScaled (965483198857006231/1000000000000000000:ℚ) (9499091944544,9499803847398), powerIntervalFromScaled (503163489315305837/500000000000000000:ℚ) (10092560958871,10092696764233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (466535444059/274106368000:ℚ) (31541730788436,31709922154154), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31677334578560,31846881534351)⟩,⟨powerIntervalFromScaled (973534810305606231/1000000000000000000:ℚ) (9615207347366,9615757576837), powerIntervalFromScaled (506786390402205837/500000000000000000:ℚ) (10198893759915,10199187108440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (36217999755407,36434437981116), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870)⟩,⟨powerIntervalFromScaled (1441161707002706231/1000000000000000000:ℚ) (17055019234487,17068321801362), powerIntervalFromScaled (744032472428155837/500000000000000000:ℚ) (17871917132888,17887079023452)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (249/256:ℚ) (9416117266122,9418728203996)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613), powerIntervalFromScaled (701941999309/411159552000:ℚ) (31750328527158,31920606305912)⟩,⟨powerIntervalFromScaled (242682211389168769/250000000000000000:ℚ) (9574690773896,9575297649879), powerIntervalFromScaled (505878303180433809/500000000000000000:ℚ) (10172208230980,10172461889035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31677334578560,31846881534351), powerIntervalFromScaled (93678091153/54821273600:ℚ) (31813250832174,31984159225378)⟩,⟨powerIntervalFromScaled (244475724254893769/250000000000000000:ℚ) (9678387725758,9678849126538), powerIntervalFromScaled (509055949153733809/500000000000000000:ℚ) (10265684557388,10266077693677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870), powerIntervalFromScaled (29960916437/16446382080:ℚ) (36529774430794,36749534105132)⟩,⟨powerIntervalFromScaled (361885052265168769/250000000000000000:ℚ) (17165401688659,17178952207226), powerIntervalFromScaled (747324693141433809/500000000000000000:ℚ) (17987557624738,18002987197557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9416117266122,9418728203996), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (701941999309/411159552000:ℚ) (31750328527158,31920606305912), powerIntervalFromScaled (117237535499/68526592000:ℚ) (31895418183822,32067150943479)⟩,⟨powerIntervalFromScaled (195193415219450197/200000000000000000:ℚ) (9650371690806,9650872555187), powerIntervalFromScaled (508589483182294091/500000000000000000:ℚ) (10251945713987,10252318271907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93678091153/54821273600:ℚ) (31813250832174,31984159225378), powerIntervalFromScaled (234658980809/137053184000:ℚ) (31949479648391,32121755334513)⟩,⟨powerIntervalFromScaled (196451861319770197/200000000000000000:ℚ) (9741529471273,9741901497602), powerIntervalFromScaled (511319702733994091/500000000000000000:ℚ) (10332441354563,10332934862935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (36529774430794,36749534105132), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36686200064679,36907630895164)⟩,⟨powerIntervalFromScaled (290782333292170197/200000000000000000:ℚ) (17275886233855,17289685973873), powerIntervalFromScaled (750613480766544091/500000000000000000:ℚ) (18103312162937,18119010771900)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (251/256:ℚ) (9581009060952,9582899053989)⟩ ![
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (31895418183822,32067150943479), powerIntervalFromScaled (704908426679/411159552000:ℚ) (32040863153902,32214057555177)⟩,⟨powerIntervalFromScaled (981197874962914459/1000000000000000000:ℚ) (9726133124410,9726526998705), powerIntervalFromScaled (255648510473003939/250000000000000000:ℚ) (10331771804897,10332264303431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (31949479648391,32121755334513), powerIntervalFromScaled (470245467471/274106368000:ℚ) (32086021126159,32259669968859)⟩,⟨powerIntervalFromScaled (986604021419814459/1000000000000000000:ℚ) (9804630972646,9804913086057), powerIntervalFromScaled (256788820815053939/250000000000000000:ℚ) (10399162493353,10399756950550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36686200064679,36907630895164), powerIntervalFromScaled (50132622553/27410636800:ℚ) (36842984714246,37066093668026)⟩,⟨powerIntervalFromScaled (1460276063048614459/1000000000000000000:ℚ) (17386471317860,17400521541795), powerIntervalFromScaled (376949413294228939/250000000000000000:ℚ) (18219179151713,18235148143227)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9581009060952,9582899053989), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (704908426679/411159552000:ℚ) (32040863153902,32214057555177), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32186663557164,32361326270645)⟩,⟨powerIntervalFromScaled (30825663334649321/31250000000000000:ℚ) (9801973512861,9802259424825), powerIntervalFromScaled (128500227033750489/125000000000000000:ℚ) (10411684909646,10412298383117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (470245467471/274106368000:ℚ) (32086021126159,32259669968859), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32222875364260,32397903235343)⟩,⟨powerIntervalFromScaled (15483390998976223/15625000000000000:ℚ) (9867690627481,9867882296787), powerIntervalFromScaled (128957439092475489/125000000000000000:ℚ) (10465846324500,10466542299698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (36842984714246,37066093668026), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575)⟩,⟨powerIntervalFromScaled (45832293210724321/31250000000000000:ℚ) (17497155395361,17511457358392), powerIntervalFromScaled (189295180482875489/125000000000000000:ℚ) (18335157002158,18351397715157)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (253/256:ℚ) (9747445288775,9748594381041)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32186663557164,32361326270645), powerIntervalFromScaled (13879899099/8061952000:ℚ) (32332819513161,32508957219295)⟩,⟨powerIntervalFromScaled (991637115960787471/1000000000000000000:ℚ) (9877891303227,9878068286844), powerIntervalFromScaled (1033402272900702483/1000000000000000000:ℚ) (10491683442970,10492418919293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32222875364260,32397903235343), powerIntervalFromScaled (472100479177/274106368000:ℚ) (32360042461315,32536455240716)⟩,⟨powerIntervalFromScaled (995258296670387471/1000000000000000000:ℚ) (9930706842180,9930807543452), powerIntervalFromScaled (1036152075042802483/1000000000000000000:ℚ) (10532491207482,10533289262314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575), powerIntervalFromScaled (150991153133/82231910400:ℚ) (37157631513949,37384117653469)⟩,⟨powerIntervalFromScaled (1472983609536587471/1000000000000000000:ℚ) (17607936927875,17622491877905), powerIntervalFromScaled (1520918316318102483/1000000000000000000:ℚ) (18451244132171,18467757898124)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9747445288775,9748594381041), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (13879899099/8061952000:ℚ) (32332819513161,32508957219295), powerIntervalFromScaled (354679033867/205579776000:ℚ) (32479331141239,32656950530313)⟩,⟨powerIntervalFromScaled (996845527414027841/1000000000000000000:ℚ) (9953884951361,9953952046841), powerIntervalFromScaled (41551815810457281/40000000000000000:ℚ) (10571765828316,10572624328994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (472100479177/274106368000:ℚ) (32360042461315,32536455240716), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32497522515781,32675326091556)⟩,⟨powerIntervalFromScaled (999567822229427841/1000000000000000000:ℚ) (9993678031850,9993687248402), powerIntervalFromScaled (41625318055429281/40000000000000000:ℚ) (10599095510447,10599996199014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (37157631513949,37384117653469), powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164)⟩,⟨powerIntervalFromScaled (1479326727492827841/1000000000000000000:ℚ) (17718814383678,17733623561342), powerIntervalFromScaled (61098730133861281/40000000000000000:ℚ) (18567438966393,18584227109312)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (255/256:ℚ) (9915428034785,9915816122253)⟩ ![
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (32479331141239,32656950530313), powerIntervalFromScaled (710841281419/411159552000:ℚ) (32626198560530,32805306332662)⟩,⟨powerIntervalFromScaled (1002046445833551443/1000000000000000000:ℚ) (10029909175582,10029952921824), powerIntervalFromScaled (1044181166903856127/1000000000000000000:ℚ) (10651930497726,10652913037866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32497522515781,32675326091556), powerIntervalFromScaled (473955490883/274106368000:ℚ) (32635315625951,32814515894267)⟩,⟨powerIntervalFromScaled (1003865583287751443/1000000000000000000:ℚ) (10056519842598,10056602620234), powerIntervalFromScaled (1045102123064356127/1000000000000000000:ℚ) (10665657610122,10666661479015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164), powerIntervalFromScaled (151584438607/82231910400:ℚ) (37473715735082,37703607041918)⟩,⟨powerIntervalFromScaled (1485662720747651443/1000000000000000000:ℚ) (17829786237748,17844850876421), powerIntervalFromScaled (1534011237829456127/1000000000000000000:ℚ) (18683739936142,18700803772586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915428034785,9915816122253), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (710841281419/411159552000:ℚ) (32626198560530,32805306332662), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (503619928026387231/500000000000000000:ℚ) (10105938152421,10106093687746), powerIntervalFromScaled (209911914290686067/200000000000000000:ℚ) (10732175891743,10733283480057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473955490883/274106368000:ℚ) (32635315625951,32814515894267), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (504075781297437231/500000000000000000:ℚ) (10119303765540,10119479039613), powerIntervalFromScaled (209911914290686067/200000000000000000:ℚ) (10732175891743,10733283480057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (37473715735082,37703607041918), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (745995786753987231/500000000000000000:ℚ) (17940850971705,17956172297511), powerIntervalFromScaled (308109450544846067/200000000000000000:ℚ) (18800145479348,18817486318437)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T6Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T6Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (361578993766,367153283709)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432), powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117)⟩,⟨powerIntervalFromScaled (74006536300592221/200000000000000000:ℚ) (2335345992261,2340304561853), powerIntervalFromScaled (12769837117001139/20000000000000000:ℚ) (5187397294541,5192364910778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (361578993766,367153283709), powerIntervalFromScaled (2782517559/8565824000:ℚ) (871608032611,881463911522)⟩,⟨powerIntervalFromScaled (86750733432492221/200000000000000000:ℚ) (2946457477542,2951712868328), powerIntervalFromScaled (13697106587125139/20000000000000000:ℚ) (5747608671958,5752252430800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943), powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770)⟩,⟨powerIntervalFromScaled (84137077027532221/200000000000000000:ℚ) (2817498151157,2822707747351), powerIntervalFromScaled (13589362035093139/20000000000000000:ℚ) (5681585806869,5686272028348)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1928927979369,1943611621701)⟩,⟨powerIntervalFromScaled (52473617211834209/100000000000000000:ℚ) (3892996916443,3898356543562), powerIntervalFromScaled (653581419922259183/1000000000000000000:ℚ) (5367725498642,5372598058130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (871608032611,881463911522), powerIntervalFromScaled (6492540971/17131648000:ℚ) (1217855487906,1229729529629)⟩,⟨powerIntervalFromScaled (59612438132554209/100000000000000000:ℚ) (4691656235301,4696837071266), powerIntervalFromScaled (716968611417959183/1000000000000000000:ℚ) (6146134512188,6150498925128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1399305871152,1412045017505)⟩,⟨powerIntervalFromScaled (57789283253794209/100000000000000000:ℚ) (4483234257305,4488482370596), powerIntervalFromScaled (703982373466959183/1000000000000000000:ℚ) (5983958014638,5988440792484)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1928927979369,1943611621701), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (279867308155078563/500000000000000000:ℚ) (4278654741833,4283955153306), powerIntervalFromScaled (136842490256415673/200000000000000000:ℚ) (5739717238443,5744366131075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/17131648000:ℚ) (1217855487906,1229729529629), powerIntervalFromScaled (927505853/2141456000:ℚ) (1627190059291,1640862566351)⟩,⟨powerIntervalFromScaled (319088070262228563/500000000000000000:ℚ) (5183645202980,5188614701111), powerIntervalFromScaled (151063940085675673/200000000000000000:ℚ) (6632998390964,6636970635912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1399305871152,1412045017505), powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000)⟩,⟨powerIntervalFromScaled (306924637079778563/500000000000000000:ℚ) (4897136223189,4902237511170), powerIntervalFromScaled (147434932420755673/200000000000000000:ℚ) (6401185298242,6405351007422)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2671381372478,2687680642455)⟩,⟨powerIntervalFromScaled (606594230195688151/1000000000000000000:ℚ) (4812693644568,4817829174985), powerIntervalFromScaled (334455152359545103/500000000000000000:ℚ) (5552897866941,5557663628386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1627190059291,1640862566351), powerIntervalFromScaled (927505853/2015488000:ℚ) (1855974818302,1870435407100)⟩,⟨powerIntervalFromScaled (688318753731188151/1000000000000000000:ℚ) (5790181748767,5794797539766), powerIntervalFromScaled (373566831238195103/500000000000000000:ℚ) (6528094130344,6532155412775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000), powerIntervalFromScaled (296642737/604646400:ℚ) (2132499697830,2147739753764)⟩,⟨powerIntervalFromScaled (660588319064788151/1000000000000000000:ℚ) (5452121948834,5456946968453), powerIntervalFromScaled (361444938993795103/500000000000000000:ℚ) (6220535398704,6224843413209)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2671381372478,2687680642455), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083)⟩,⟨powerIntervalFromScaled (152933675943575783/250000000000000000:ℚ) (4872476439859,4877587948726), powerIntervalFromScaled (84125500306309323/125000000000000000:ℚ) (5602684761899,5607420260910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1855974818302,1870435407100), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2101063877079,2116224099828)⟩,⟨powerIntervalFromScaled (174143366849950783/250000000000000000:ℚ) (5892050111491,5896597135903), powerIntervalFromScaled (94318082233509323/125000000000000000:ℚ) (6623043539701,6627024338249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2132499697830,2147739753764), powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178)⟩,⟨powerIntervalFromScaled (166299763441200783/250000000000000000:ℚ) (5507883953506,5512676516316), powerIntervalFromScaled (90861521239409323/125000000000000000:ℚ) (6270984496352,6275253529998)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3091788671202,3108558645576)⟩,⟨powerIntervalFromScaled (627729430982409201/1000000000000000000:ℚ) (5059978181346,5065007473000), powerIntervalFromScaled (659576925507308349/1000000000000000000:ℚ) (5439914239000,5444746253621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2101063877079,2116224099828), powerIntervalFromScaled (34317716561/68526592000:ℚ) (2229772580800,2245246242256)⟩,⟨powerIntervalFromScaled (714060671314409201/1000000000000000000:ℚ) (6109700040573,6114091594351), powerIntervalFromScaled (744267653537308349/1000000000000000000:ℚ) (6491491448985,6495583221892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2561990231708,2578118759503)⟩,⟨powerIntervalFromScaled (680773419589709201/1000000000000000000:ℚ) (5697560889755,5702236938904), powerIntervalFromScaled (712963541554808349/1000000000000000000:ℚ) (6095971588585,6100373286963)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3091788671202,3108558645576), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359)⟩,⟨powerIntervalFromScaled (627254066964708079/1000000000000000000:ℚ) (5054373387502,5059405285540), powerIntervalFromScaled (658823475138864319/1000000000000000000:ℚ) (5430825582239,5435662778723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34317716561/68526592000:ℚ) (2229772580800,2245246242256), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2362616508025,2378377692904)⟩,⟨powerIntervalFromScaled (715034001810208079/1000000000000000000:ℚ) (6121887562645,6126270072818), powerIntervalFromScaled (745025084179064319/1000000000000000000:ℚ) (6501158495874,6505242245169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2561990231708,2578118759503), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010)⟩,⟨powerIntervalFromScaled (679772988799608079/1000000000000000000:ℚ) (5685315884780,5689999736937), powerIntervalFromScaled (711803319088264319/1000000000000000000:ℚ) (6081464290348,6085876659890)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3390537865877,3407479563539)⟩,⟨powerIntervalFromScaled (312904721406649379/500000000000000000:ℚ) (5037352572600,5042392330215), powerIntervalFromScaled (13142005284007881/20000000000000000:ℚ) (5410057068755,5414906023064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2362616508025,2378377692904), powerIntervalFromScaled (36172728267/68526592000:ℚ) (2499614450625,2515636025077)⟩,⟨powerIntervalFromScaled (357496898329749379/500000000000000000:ℚ) (6121383983162,6125766867711), powerIntervalFromScaled (14895385058275881/20000000000000000:ℚ) (6497892825964,6501979288097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2872036305711,2888595605359)⟩,⟨powerIntervalFromScaled (338848919315649379/500000000000000000:ℚ) (5659943202070,5664643100290), powerIntervalFromScaled (14191364466173881/20000000000000000:ℚ) (6053547746062,6057980508233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3390537865877,3407479563539), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543)⟩,⟨powerIntervalFromScaled (623397934861991451/1000000000000000000:ℚ) (5008980279539,5014032951938), powerIntervalFromScaled (130881985069971719/200000000000000000:ℚ) (5377682915289,5382549965888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36172728267/68526592000:ℚ) (2499614450625,2515636025077), powerIntervalFromScaled (927505853/1713164800:ℚ) (2640784794318,2657038427732)⟩,⟨powerIntervalFromScaled (713941954943091451/1000000000000000000:ℚ) (6108214063854,6112606717862), powerIntervalFromScaled (148700453375011719/200000000000000000:ℚ) (6481727485401,6485827341068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2872036305711,2888595605359), powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888)⟩,⟨powerIntervalFromScaled (674549613327491451/1000000000000000000:ℚ) (5621518770278,5626242652828), powerIntervalFromScaled (141252016273291719/200000000000000000:ℚ) (6012303445757,6016765992699)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3704195019464,3721186437614)⟩,⟨powerIntervalFromScaled (620022059857382913/1000000000000000000:ℚ) (4969347149085,4974417469615), powerIntervalFromScaled (650755249603050771/1000000000000000000:ℚ) (5333803065235,5338694189740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2640784794318,2657038427732), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2786145537534,2802601723436)⟩,⟨powerIntervalFromScaled (711880531275182913/1000000000000000000:ℚ) (6082429403518,6086841064713), powerIntervalFromScaled (741226408498050771/1000000000000000000:ℚ) (6452722073854,6456845814123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3201258151949,3218105855215)⟩,⟨powerIntervalFromScaled (670330118097282913/1000000000000000000:ℚ) (5570149477526,5574904826126), powerIntervalFromScaled (701880901764450771/1000000000000000000:ℚ) (5957843421233,5962344664618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3704195019464,3721186437614), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812)⟩,⟨powerIntervalFromScaled (307842241534712257/500000000000000000:ℚ) (4918570042711,4923662299815), powerIntervalFromScaled (646139195903479593/1000000000000000000:ℚ) (5278543319879,5283464012599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2786145537534,2802601723436), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2935714308959,2952342385045)⟩,⟨powerIntervalFromScaled (354405871523062257/500000000000000000:ℚ) (6044108451575,6048548066615), powerIntervalFromScaled (737944144096479593/1000000000000000000:ℚ) (6410962772853,6415120566082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3201258151949,3218105855215), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408)⟩,⟨powerIntervalFromScaled (332520663054912257/500000000000000000:ℚ) (5505973438305,5510767126808), powerIntervalFromScaled (696432882654979593/1000000000000000000:ℚ) (5890310506114,5894858726521)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4032863848025,4049776064569)⟩,⟨powerIntervalFromScaled (305194013761090517/500000000000000000:ℚ) (4856792263803,4861910178789), powerIntervalFromScaled (640564902057154017/1000000000000000000:ℚ) (5212055561727,5217010712104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2935714308959,2952342385045), powerIntervalFromScaled (39882751679/68526592000:ℚ) (3089508383883,3106276551250)⟩,⟨powerIntervalFromScaled (352368989427040517/500000000000000000:ℚ) (5993356610999,5997832702449), powerIntervalFromScaled (733658133886554017/1000000000000000000:ℚ) (6356562458924,6360764018447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3549819550408,3566802472825)⟩,⟨powerIntervalFromScaled (329342693348290517/500000000000000000:ℚ) (5429160382327,5433998525818), powerIntervalFromScaled (689918421601254017/1000000000000000000:ℚ) (5809878709710,5814481406480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (890851521407,900834339167), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4032863848025,4049776064569), powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832)⟩,⟨powerIntervalFromScaled (604135684523276577/1000000000000000000:ℚ) (4784183881326,4789330486952), powerIntervalFromScaled (79254462157789613/125000000000000000:ℚ) (5134518073999,5139511845959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39882751679/68526592000:ℚ) (3089508383883,3106276551250), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3247544699450,3264420041077)⟩,⟨powerIntervalFromScaled (699661808298776577/1000000000000000000:ℚ) (5930306432537,5934826966530), powerIntervalFromScaled (91046405459564613/125000000000000000:ℚ) (6289660903709,6293915356274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3549819550408,3566802472825), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766)⟩,⟨powerIntervalFromScaled (651264634929876577/1000000000000000000:ℚ) (5339912172240,5344799976520), powerIntervalFromScaled (85292515878002113/125000000000000000:ℚ) (5716753711165,5721417452739)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4554232586319,4570769596344)⟩,⟨powerIntervalFromScaled (289593935231621109/500000000000000000:ℚ) (4497939936266,4503183758322), powerIntervalFromScaled (63550547352626269/100000000000000000:ℚ) (5151940291164,5156925532833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3247544699450,3264420041077), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3576410195016,3593396749822)⟩,⟨powerIntervalFromScaled (338462577557721109/500000000000000000:ℚ) (5650504847440,5655210672355), powerIntervalFromScaled (73103691551096269/100000000000000000:ℚ) (6323364945127,6327592879861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4109265699609,4126141443508)⟩,⟨powerIntervalFromScaled (311825342873421109/500000000000000000:ℚ) (5011951608482,5017002939320), powerIntervalFromScaled (68265118861856269/100000000000000000:ℚ) (5720566775380,5725228060600)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4554232586319,4570769596344), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873)⟩,⟨powerIntervalFromScaled (112235323816807291/200000000000000000:ℚ) (4294790274195,4300087070175), powerIntervalFromScaled (616584135932330903/1000000000000000000:ℚ) (4929088106129,4934175881739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3576410195016,3593396749822), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3922440049655,3939393164066)⟩,⟨powerIntervalFromScaled (132186843552947291/200000000000000000:ℚ) (5456298997784,5461121614806), powerIntervalFromScaled (714366375062630903/1000000000000000000:ℚ) (6113527070902,6117915788691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4109265699609,4126141443508), powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988)⟩,⟨powerIntervalFromScaled (120506024814507291/200000000000000000:ℚ) (4765594455104,4770748148878), powerIntervalFromScaled (661080824603330903/1000000000000000000:ℚ) (5458069717336,5462891314452)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6541767604576,6554573579747)⟩,⟨powerIntervalFromScaled (83154547276788469/200000000000000000:ℚ) (2769494173609,2774684544366), powerIntervalFromScaled (155807614931127149/250000000000000000:ℚ) (5007011755932,5012065315708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3922440049655,3939393164066), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5480634599180,5495843947043)⟩,⟨powerIntervalFromScaled (104329139930868469/200000000000000000:ℚ) (3859499743866,3864861960376), powerIntervalFromScaled (180768181489277149/250000000000000000:ℚ) (6222837394478,6227143643229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6297203772064,6310638945746)⟩,⟨powerIntervalFromScaled (88033239956808469/200000000000000000:ℚ) (3010401468045,3015676489131), powerIntervalFromScaled (166157904298402149/250000000000000000:ℚ) (5501011717988,5505808325470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6541767604576,6554573579747), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (236756619771312769/500000000000000000:ℚ) (3349831219711,3355178227625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5480634599180,5495843947043), powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905)⟩,⟨powerIntervalFromScaled (381730885946527943/1000000000000000000:ℚ) (2444141925440,2449168859917), powerIntervalFromScaled (289813270041112769/500000000000000000:ℚ) (4502924661296,4508167012851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6297203772064,6310638945746), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (248984811396912769/500000000000000000:ℚ) (3605944061209,3611311857374)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905), powerIntervalFromScaled (927505853/856582400:ℚ) (11874699442666,11884149356347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90375262535631531/200000000000000000:ℚ) (3128285755197,3133591802618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15552437200816,15584268147497)⟩,⟨powerIntervalFromScaled (28292401877482913/1000000000000000000:ℚ) (54306309427,54720947121), powerIntervalFromScaled (375054209313930903/1000000000000000000:ℚ) (2381855226151,2386843906600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11874699442666,11884149356347), powerIntervalFromScaled (10202564383/8565824000:ℚ) (14589178100634,14614710874096)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (278098481973830903/1000000000000000000:ℚ) (1537740893148,1541945234967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16752119673600,16792181777225)⟩,⟨powerIntervalFromScaled (100280874387882913/1000000000000000000:ℚ) (345795303018,347496120941), powerIntervalFromScaled (495845572286730903/1000000000000000000:ℚ) (3583464648659,3588831710651)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15552437200816,15584268147497), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (175226014522788151/1000000000000000000:ℚ) (782370996097,785283552937), powerIntervalFromScaled (117750732669731719/200000000000000000:ℚ) (4607033927930,4612243741853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/8565824000:ℚ) (14589178100634,14614710874096), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17605733256075,17651897834199)⟩,⟨powerIntervalFromScaled (78900104504588151/1000000000000000000:ℚ) (243481151069,244803937020), powerIntervalFromScaled (100654699071491719/200000000000000000:ℚ) (3662270196939,3667638937888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16752119673600,16792181777225), powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956)⟩,⟨powerIntervalFromScaled (295194261801188151/1000000000000000000:ℚ) (1677982779737,1682356414535), powerIntervalFromScaled (153254431286631719/200000000000000000:ℚ) (6774179139781,6778027748384)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242)⟩,⟨powerIntervalFromScaled (196155064909928563/500000000000000000:ℚ) (2543870749785,2548954134245), powerIntervalFromScaled (125742223768635673/200000000000000000:ℚ) (5071559021058,5076582898646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17605733256075,17651897834199), powerIntervalFromScaled (927505853/685265920:ℚ) (19228626079952,19286917796995)⟩,⟨powerIntervalFromScaled (153727861383528563/500000000000000000:ℚ) (1780921952148,1785408868253), powerIntervalFromScaled (110083405783695673/200000000000000000:ℚ) (4174858859023,4180180392409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956), powerIntervalFromScaled (296642737/205579776:ℚ) (22079396318855,22160508843426)⟩,⟨powerIntervalFromScaled (284236146769578563/500000000000000000:ℚ) (4376720313514,4381997394544), powerIntervalFromScaled (167555226712315673/200000000000000000:ℚ) (7718609823056,7721525178868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242), powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719)⟩,⟨powerIntervalFromScaled (46427051801284209/100000000000000000:ℚ) (3254606369227,3259938476044), powerIntervalFromScaled (718905785150959183/1000000000000000000:ℚ) (6170443967588,6174790096710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19228626079952,19286917796995), powerIntervalFromScaled (12057576089/8565824000:ℚ) (20928604314858,21000284374346)⟩,⟨powerIntervalFromScaled (38657994228364209/100000000000000000:ℚ) (2489696495777,2494749938122), powerIntervalFromScaled (648777852113659183/1000000000000000000:ℚ) (5310108930348,5315012835735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22079396318855,22160508843426), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272)⟩,⟨powerIntervalFromScaled (67165696617394209/100000000000000000:ℚ) (5586286801669,5591032339499), powerIntervalFromScaled (961664700006259183/1000000000000000000:ℚ) (9444180192581,9444967833499)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231)⟩,⟨powerIntervalFromScaled (290363936673934777/500000000000000000:ℚ) (4515447114469,4520685736414), powerIntervalFromScaled (14399170525119139/20000000000000000:ℚ) (6183667469958,6188003594675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (20928604314858,21000284374346), powerIntervalFromScaled (49157810209/34263296000:ℚ) (21807652752705,21886512124329)⟩,⟨powerIntervalFromScaled (255583334135184777/500000000000000000:ℚ) (3746603814284,3751971613853), powerIntervalFromScaled (13085688823315139/20000000000000000:ℚ) (5376174404716,5381042291620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25040780652184,25147421199592)⟩,⟨powerIntervalFromScaled (410723493589384777/500000000000000000:ℚ) (7499512482769,7502660146000), powerIntervalFromScaled (19607506973841139/20000000000000000:ℚ) (9714207464364,9714618237208)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345)⟩,⟨powerIntervalFromScaled (616212438051482113/1000000000000000000:ℚ) (4924741632623,4929831264131), powerIntervalFromScaled (380219052282823427/500000000000000000:ℚ) (6698859171723,6702774279590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (21807652752705,21886512124329), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22706153321865,22792521801336)⟩,⟨powerIntervalFromScaled (551080997481982113/1000000000000000000:ℚ) (4182228596414,4187548753102), powerIntervalFromScaled (349733360032373427/500000000000000000:ℚ) (5927887491167,5932409710821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25040780652184,25147421199592), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261)⟩,⟨powerIntervalFromScaled (874393787429882113/1000000000000000000:ℚ) (8217119305276,8219472727859), powerIntervalFromScaled (519528210778623427/500000000000000000:ℚ) (10575646674684,10576511159802)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527)⟩,⟨powerIntervalFromScaled (325399293297712461/500000000000000000:ℚ) (5334322723801,5339213566274), powerIntervalFromScaled (800049388158137637/1000000000000000000:ℚ) (7215450686722,7218885613678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22706153321865,22792521801336), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23624164288567,23718376368688)⟩,⟨powerIntervalFromScaled (295170923067512461/500000000000000000:ℚ) (4625226435945,4630430209849), powerIntervalFromScaled (744030779274237637/1000000000000000000:ℚ) (6488469169982,6492563447067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609)⟩,⟨powerIntervalFromScaled (463487748879212461/500000000000000000:ℚ) (8949980240685,8951428259341), powerIntervalFromScaled (1097414947166337637/1000000000000000000:ℚ) (11454468947667,11456740843161)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735)⟩,⟨powerIntervalFromScaled (711403976827863117/1000000000000000000:ℚ) (6076473488292,6080889517275), powerIntervalFromScaled (6350983381090621/8000000000000000:ℚ) (7134103575410,7137617793042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23624164288567,23718376368688), powerIntervalFromScaled (102953149683/68526592000:ℚ) (24090504132404,24188764898752)⟩,⟨powerIntervalFromScaled (655868003878063117/1000000000000000000:ℚ) (5395221050109,5400078332509), powerIntervalFromScaled (5923398839504221/8000000000000000:ℚ) (6442516223247,6446648322417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27662079757999,27792690573601)⟩,⟨powerIntervalFromScaled (1006111771647963117/1000000000000000000:ℚ) (10089408156482,10089539315565), powerIntervalFromScaled (8806539379383421/8000000000000000:ℚ) (11506385825096,11508744026806)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680)⟩,⟨powerIntervalFromScaled (145710687622612221/200000000000000000:ℚ) (6291962706054,6296215355953), powerIntervalFromScaled (812464303803321829/1000000000000000000:ℚ) (7379841177851,7383111807160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102953149683/68526592000:ℚ) (24090504132404,24188764898752), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24561743019524,24664137829156)⟩,⟨powerIntervalFromScaled (135114094311012221/200000000000000000:ℚ) (5633969379642,5638685532382), powerIntervalFromScaled (761649743350921829/1000000000000000000:ℚ) (6714479982836,6718381400203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27662079757999,27792690573601), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309)⟩,⟨powerIntervalFromScaled (206545606822912221/200000000000000000:ℚ) (10481685199110,10482405378549), powerIntervalFromScaled (1129124973866221829/1000000000000000000:ℚ) (11941175696748,11944269995616)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404)⟩,⟨powerIntervalFromScaled (745472079481596977/1000000000000000000:ℚ) (6506865608654,6510944611232), powerIntervalFromScaled (166165704125619511/200000000000000000:ℚ) (7625145835035,7628161413361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24561743019524,24664137829156), powerIntervalFromScaled (104808161389/68526592000:ℚ) (25037887985116,25144502765366)⟩,⟨powerIntervalFromScaled (695104050201396977/1000000000000000000:ℚ) (5873875474216,5878434956881), powerIntervalFromScaled (156542115904859511/200000000000000000:ℚ) (6987832755332,6991486135980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28749919495645,28890825468353)⟩,⟨powerIntervalFromScaled (1059248039088096977/1000000000000000000:ℚ) (10877205451744,10878541264881), powerIntervalFromScaled (231468569964599511/200000000000000000:ℚ) (12379617017255,12383477050917)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959)⟩,⟨powerIntervalFromScaled (190539573042676307/250000000000000000:ℚ) (6721039776461,6724935428853), powerIntervalFromScaled (424481902591017951/500000000000000000:ℚ) (7869868879086,7872618553531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (25037887985116,25144502765366), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25518946011802,25629867256693)⟩,⟨powerIntervalFromScaled (178616816550326307/250000000000000000:ℚ) (6114790268782,6119178049721), powerIntervalFromScaled (401802870077717951/500000000000000000:ℚ) (7262421819039,7265810352817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28749919495645,28890825468353), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828)⟩,⟨powerIntervalFromScaled (271417604313551307/250000000000000000:ℚ) (11275834614534,11277812189331), powerIntervalFromScaled (592734769734467951/500000000000000000:ℚ) (12821571972072,12826226871647)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036)⟩,⟨powerIntervalFromScaled (15572210009987443/20000000000000000:ℚ) (6934346840427,6938049998980), powerIntervalFromScaled (43343421308991549/50000000000000000:ℚ) (8113865562792,8116339084319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25518946011802,25629867256693), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26004924030487,26120238797197)⟩,⟨powerIntervalFromScaled (14673173553891443/20000000000000000:ℚ) (6356569351913,6360770905934), powerIntervalFromScaled (41216681859796549/50000000000000000:ℚ) (7538098847634,7541206266872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29860324992720,30011938089345)⟩,⟨powerIntervalFromScaled (22239876605491443/20000000000000000:ℚ) (11677441840290,11680086820463), powerIntervalFromScaled (60675178320536549/50000000000000000:ℚ) (13266906082553,13272384473456)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26657021226736,26778297853766)⟩,⟨powerIntervalFromScaled (80970024575910759/100000000000000000:ℚ) (7343139927553,7346447704203), powerIntervalFromScaled (430580009574693731/500000000000000000:ℚ) (8035817955886,8038380989138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26004924030487,26120238797197), powerIntervalFromScaled (214253852043/137053184000:ℚ) (26249760188802,26367304537895)⟩,⟨powerIntervalFromScaled (76754995849280759/100000000000000000:ℚ) (6790711623600,6794545472050), powerIntervalFromScaled (410030343781143731/500000000000000000:ℚ) (7481003856682,7484170721102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29860324992720,30011938089345), powerIntervalFromScaled (22841490749/13705318400:ℚ) (30141459721230,30295814579579)⟩,⟨powerIntervalFromScaled (115309005471610759/100000000000000000:ℚ) (12313219620254,12316962211432), powerIntervalFromScaled (606455845865343731/500000000000000000:ℚ) (13257454401162,13262915084629)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26657021226736,26778297853766), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579)⟩,⟨powerIntervalFromScaled (817886592935801519/1000000000000000000:ℚ) (7452006465371,7455203278026), powerIntervalFromScaled (869798867871046313/1000000000000000000:ℚ) (8154024345968,8156451383166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (214253852043/137053184000:ℚ) (26249760188802,26367304537895), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26495828921193,26615624826572)⟩,⟨powerIntervalFromScaled (777160489142401519/1000000000000000000:ℚ) (6915462461052,6919183051454), powerIntervalFromScaled (830150896770346313/1000000000000000000:ℚ) (7616049283916,7619074527787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (30141459721230,30295814579579), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053)⟩,⟨powerIntervalFromScaled (1166330442385201519/1000000000000000000:ℚ) (12520307074185,12524417676015), powerIntervalFromScaled (1226701667618446313/1000000000000000000:ℚ) (13478218221852,13484095059123)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27121439319850,27247007484825)⟩,⟨powerIntervalFromScaled (826013743501496973/1000000000000000000:ℚ) (7560585959118,7563669792421), powerIntervalFromScaled (27449341609875571/31250000000000000:ℚ) (8271965620607,8274254478962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26495828921193,26615624826572), powerIntervalFromScaled (216108863749/137053184000:ℚ) (26743131079847,26865200584838)⟩,⟨powerIntervalFromScaled (786727455393196973/1000000000000000000:ℚ) (7040359222089,7043963137223), powerIntervalFromScaled (6564048761854049/7812500000000000:ℚ) (7751278258156,7754158193359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30707976090640,30867893014688)⟩,⟨powerIntervalFromScaled (1179545539376696973/1000000000000000000:ℚ) (12728082078594,12732566949394), powerIntervalFromScaled (19382304445348723/15625000000000000:ℚ) (13699738908395,13706038644537)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27121439319850,27247007484825), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380)⟩,⟨powerIntervalFromScaled (834081510842243977/1000000000000000000:ℚ) (7668862397770,7671831304826), powerIntervalFromScaled (443450003810594557/500000000000000000:ℚ) (8389625135293,8391773704156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (216108863749/137053184000:ℚ) (26743131079847,26865200584838), powerIntervalFromScaled (108518184801/68526592000:ℚ) (26991667513867,27116032731008)⟩,⟨powerIntervalFromScaled (796250686841943977/1000000000000000000:ℚ) (7165385349637,7168869235369), powerIntervalFromScaled (425101268391994557/500000000000000000:ℚ) (7886673762095,7889404766445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30707976090640,30867893014688), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30993359685058,31156097073623)⟩,⟨powerIntervalFromScaled (1192735187921243977/1000000000000000000:ℚ) (12936529386320,12941394723832), powerIntervalFromScaled (627104485522744557/500000000000000000:ℚ) (13922000830016,13928730147842)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27590167929865,27720105142666)⟩,⟨powerIntervalFromScaled (210522427537412943/250000000000000000:ℚ) (7776819981803,7779672083750), powerIntervalFromScaled (699501480998921/781250000000000:ℚ) (8506986454653,8508992695107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (26991667513867,27116032731008), powerIntervalFromScaled (43592775091/27410636800:ℚ) (27241439069305,27368122180136)⟩,⟨powerIntervalFromScaled (201432503703512943/250000000000000000:ℚ) (7290524514669,7293885079739), powerIntervalFromScaled (2688011248205059/3125000000000000:ℚ) (8022219001499,8024797518547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30993359685058,31156097073623), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31280161515764,31445745763244)⟩,⟨powerIntervalFromScaled (301474807983287943/250000000000000000:ℚ) (13145633924223,13150885865717), powerIntervalFromScaled (3962268617926309/3125000000000000:ℚ) (14144988527469,14152154047623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27590167929865,27720105142666), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669)⟩,⟨powerIntervalFromScaled (425019079193796059/500000000000000000:ℚ) (7884443118874,7887176604456), powerIntervalFromScaled (451882198549782131/500000000000000000:ℚ) (8624033348285,8625895292728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43592775091/27410636800:ℚ) (27241439069305,27368122180136), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27492446589176,27621469844033)⟩,⟨powerIntervalFromScaled (407582636165796059/500000000000000000:ℚ) (7415760609966,7418994625776), powerIntervalFromScaled (435040624067982131/500000000000000000:ℚ) (8157897399261,8160319938093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31280161515764,31445745763244), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216)⟩,⟨powerIntervalFromScaled (609518758488746059/500000000000000000:ℚ) (13355380788764,13361025411141), powerIntervalFromScaled (640809138427132131/500000000000000000:ℚ) (14368686708781,14376294989819)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28063212531449,28197596748953)⟩,⟨powerIntervalFromScaled (857926674259204749/1000000000000000000:ℚ) (7991716419678,7994329544808), powerIntervalFromScaled (456053657589163263/500000000000000000:ℚ) (8740749786749,8742465538473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27492446589176,27621469844033), powerIntervalFromScaled (219818887161/137053184000:ℚ) (27744690913492,27876076631295)⟩,⟨powerIntervalFromScaled (824556294080304749/1000000000000000000:ℚ) (7541077744155,7544182044544), powerIntervalFromScaled (439977651706263263/500000000000000000:ℚ) (8293692589727,8295955724756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31858023754585,32029381221509)⟩,⟨powerIntervalFromScaled (1232149890238404749/1000000000000000000:ℚ) (13565755241768,13571798561664), powerIntervalFromScaled (647642881216963263/500000000000000000:ℚ) (14593080245132,14601137783607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28063212531449,28197596748953), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684)⟩,⟨powerIntervalFromScaled (43287753908760249/50000000000000000:ℚ) (8098624693980,8101115781303), powerIntervalFromScaled (92039045505879097/100000000000000000:ℚ) (8857119937736,8858687670510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (219818887161/137053184000:ℚ) (27744690913492,27876076631295), powerIntervalFromScaled (6492540971/4030976000:ℚ) (27998172879277,28131943447331)⟩,⟨powerIntervalFromScaled (41695145818975249/50000000000000000:ℚ) (7666460236033,7669431717053), powerIntervalFromScaled (88978558752349097/100000000000000000:ℚ) (8429588413283,8431688784038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31858023754585,32029381221509), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428)⟩,⟨powerIntervalFromScaled (62261810024440249/50000000000000000:ℚ) (13776742706355,13783190680257), powerIntervalFromScaled (130892825023319097/100000000000000000:ℚ) (14818154166918,14826667397473)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28540578563050,28679488186640)⟩,⟨powerIntervalFromScaled (218380798055754751/250000000000000000:ℚ) (8205152946803,8207520385256), powerIntervalFromScaled (464306811849783191/500000000000000000:ℚ) (8973128162370,8974546120006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (27998172879277,28131943447331), powerIntervalFromScaled (221673898867/137053184000:ℚ) (28252893320596,28389071194381)⟩,⟨powerIntervalFromScaled (210801244287804751/250000000000000000:ℚ) (7791892609131,7794728228817), powerIntervalFromScaled (449785962236833191/500000000000000000:ℚ) (8565568911164,8567503222068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32441570509822,32618807726642)⟩,⟨powerIntervalFromScaled (314574074515054751/250000000000000000:ℚ) (13988328763024,13995187287376), powerIntervalFromScaled (661272788849883191/500000000000000000:ℚ) (15043893659953,15052868955410)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28540578563050,28679488186640), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233)⟩,⟨powerIntervalFromScaled (88123084013713411/100000000000000000:ℚ) (8311286374782,8313528619148), powerIntervalFromScaled (936776629842692647/1000000000000000000:ℚ) (9088759011681,9090025507607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (28252893320596,28389071194381), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28508853068572,28647460771546)⟩,⟨powerIntervalFromScaled (85246231589173411/100000000000000000:ℚ) (7917359586541,7920056364674), powerIntervalFromScaled (909314139973992647/1000000000000000000:ℚ) (8701618320508,8703383340661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32441570509822,32618807726642), powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210)⟩,⟨powerIntervalFromScaled (127133003481433411/100000000000000000:ℚ) (14200499145900,14207774057222), powerIntervalFromScaled (1336137583940392647/1000000000000000000:ℚ) (15270284061822,15279727733280)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (225/256:ℚ) (7557102966475,7566863749579)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233), powerIntervalFromScaled (67204607501/41115955200:ℚ) (28901442276621,29043797671691)⟩,⟨powerIntervalFromScaled (897090722308525749/1000000000000000000:ℚ) (8531027641868,8533004434588), powerIntervalFromScaled (46634026054883587/50000000000000000:ℚ) (9030678129479,9032020973505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28508853068572,28647460771546), powerIntervalFromScaled (446130315293/274106368000:ℚ) (28637297941486,28777129026538)⟩,⟨powerIntervalFromScaled (869887648680925749/1000000000000000000:ℚ) (8155241977429,8157667600695), powerIntervalFromScaled (45300682829118587/50000000000000000:ℚ) (8655451317177,8657274134182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210), powerIntervalFromScaled (142685156497/82231910400:ℚ) (32882965643106,33064682962478)⟩,⟨powerIntervalFromScaled (1292550139153325749/1000000000000000000:ℚ) (14548078876254,14556045910380), powerIntervalFromScaled (66738452508818587/50000000000000000:ℚ) (15247441308200,15256837496572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7557102966475,7566863749579), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (67204607501/41115955200:ℚ) (28901442276621,29043797671691), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29022271427421,29165785300523)⟩,⟨powerIntervalFromScaled (36037347777855913/40000000000000000:ℚ) (8584545123084,8586456009017), powerIntervalFromScaled (37467263425035229/40000000000000000:ℚ) (9087409994850,9088678270221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (446130315293/274106368000:ℚ) (28637297941486,28777129026538), powerIntervalFromScaled (223528910573/137053184000:ℚ) (28766052951416,28907113074810)⟩,⟨powerIntervalFromScaled (34980770437315913/40000000000000000:ℚ) (8218844397467,8221195797401), powerIntervalFromScaled (36432574522183229/40000000000000000:ℚ) (8722629045546,8724367643959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142685156497/82231910400:ℚ) (32882965643106,33064682962478), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33030809429785,33214033557610)⟩,⟨powerIntervalFromScaled (51963441243795913/40000000000000000:ℚ) (14655667880687,14663851629565), powerIntervalFromScaled (53660256453383229/40000000000000000:ℚ) (15360001428858,15369632078448)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (227/256:ℚ) (7703629461241,7712896906620)⟩ ![
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29022271427421,29165785300523), powerIntervalFromScaled (337322341379/205579776000:ℚ) (29143371340912,29288048647248)⟩,⟨powerIntervalFromScaled (45238073573973461/50000000000000000:ℚ) (8637956160371,8639800786098), powerIntervalFromScaled (940667482828103023/1000000000000000000:ℚ) (9144038464310,9145231792521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (28766052951416,28907113074810), powerIntervalFromScaled (447985326999/274106368000:ℚ) (28895118201437,29037413027878)⟩,⟨powerIntervalFromScaled (43956981193948461/50000000000000000:ℚ) (8282447912223,8284724370587), powerIntervalFromScaled (915603920891103023/1000000000000000000:ℚ) (8789814323156,8791467939836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33030809429785,33214033557610), powerIntervalFromScaled (47759480657/27410636800:ℚ) (33179009451687,33363747124736)⟩,⟨powerIntervalFromScaled (65280763585793461/50000000000000000:ℚ) (14763396750531,14771798653981), powerIntervalFromScaled (1348237330576903023/1000000000000000000:ℚ) (15472714362673,15482581001431)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7703629461241,7712896906620), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (337322341379/205579776000:ℚ) (29143371340912,29288048647248), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238)⟩,⟨powerIntervalFromScaled (113571753988577939/125000000000000000:ℚ) (8691258965650,8693036985877), powerIntervalFromScaled (944638189509113671/1000000000000000000:ℚ) (9200561682615,9201679693632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (447985326999/274106368000:ℚ) (28895118201437,29037413027878), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29024493794442,29168028997064)⟩,⟨powerIntervalFromScaled (110468589745140439/125000000000000000:ℚ) (8346050679036,8348251485270), powerIntervalFromScaled (920382308991713671/1000000000000000000:ℚ) (8857005254261,8858573134009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47759480657/27410636800:ℚ) (33179009451687,33363747124736), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766)⟩,⟨powerIntervalFromScaled (164017230373265439/125000000000000000:ℚ) (14871263753855,14879885244213), powerIntervalFromScaled (1354961788461913671/1000000000000000000:ℚ) (15585578335054,15595682483286)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (229/256:ℚ) (7851674225486,7860430222228)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238), powerIntervalFromScaled (6639640103/4030976000:ℚ) (29386383789939,29533402855722)⟩,⟨powerIntervalFromScaled (228092838582892667/250000000000000000:ℚ) (8744451762006,8746162839534), powerIntervalFromScaled (948593682577456849/1000000000000000000:ℚ) (9256977805662,9258020137899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29024493794442,29168028997064), powerIntervalFromScaled (89968067741/54821273600:ℚ) (29154179833150,29298961093500)⟩,⟨powerIntervalFromScaled (222086630928442667/250000000000000000:ℚ) (8409650866566,8411775317773), powerIntervalFromScaled (925149506355256849/1000000000000000000:ℚ) (8924199954354,8925681349905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766), powerIntervalFromScaled (28774345489/16446382080:ℚ) (33476478673556,33664263686387)⟩,⟨powerIntervalFromScaled (329663431741467667/250000000000000000:ℚ) (14979267167510,14988109669639), powerIntervalFromScaled (1361679765643956849/1000000000000000000:ℚ) (15698591580121,15708934750499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7851674225486,7860430222228), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (6639640103/4030976000:ℚ) (29386383789939,29533402855722), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29508296492127,29656493897785)⟩,⟨powerIntervalFromScaled (114519177180261727/125000000000000000:ℚ) (8797532783592,8799176589290), powerIntervalFromScaled (476266969522334633/500000000000000000:ℚ) (9313285000400,9314251300690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89968067741/54821273600:ℚ) (29154179833150,29298961093500), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29284176420096,29430209428128)⟩,⟨powerIntervalFromScaled (111616627720399227/125000000000000000:ℚ) (8473246654672,8475294055604), powerIntervalFromScaled (464952746039484633/500000000000000000:ℚ) (8991396550043,8992790722045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28774345489/16446382080:ℚ) (33476478673556,33664263686387), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33625748109206,33815066936073)⟩,⟨powerIntervalFromScaled (165645363225474227/125000000000000000:ℚ) (15087405277015,15096470208312), powerIntervalFromScaled (684195621436734633/500000000000000000:ℚ) (15811752340633,15822336038197)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (231/256:ℚ) (8001239525022,8009465803401)⟩ ![
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29508296492127,29656493897785), powerIntervalFromScaled (339920949127/205579776000:ℚ) (29630480290307,29779861018370)⟩,⟨powerIntervalFromScaled (919920200028972631/1000000000000000000:ℚ) (8850500275532,8852076488307), powerIntervalFromScaled (956458936024239701/1000000000000000000:ℚ) (9369481444736,9370371368302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29284176420096,29430209428128), powerIntervalFromScaled (451695350411/274106368000:ℚ) (29414483657641,29561774111699)⟩,⟨powerIntervalFromScaled (897508192825872631/1000000000000000000:ℚ) (8536836234268,8538805897308), powerIntervalFromScaled (934650245357139701/1000000000000000000:ℚ) (9058593178916,9059899395921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33625748109206,33815066936073), powerIntervalFromScaled (144465012919/82231910400:ℚ) (33775374251449,33966233668074)⟩,⟨powerIntervalFromScaled (1331665361736872631/1000000000000000000:ℚ) (15195676376473,15204965146876), powerIntervalFromScaled (1375096200994639701/1000000000000000000:ℚ) (15925058867865,15935884590030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8001239525022,8009465803401), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (339920949127/205579776000:ℚ) (29630480290307,29779861018370), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274)⟩,⟨powerIntervalFromScaled (184734336194991129/200000000000000000:ℚ) (8903352493826,8904860800596), powerIntervalFromScaled (480184325365097041/500000000000000000:ℚ) (9425565327437,9426378537866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (451695350411/274106368000:ℚ) (29414483657641,29561774111699), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29545101647969,29693655254775)⟩,⟨powerIntervalFromScaled (180414403541671129/200000000000000000:ℚ) (8600417807207,8602309052353), powerIntervalFromScaled (469691872740147041/500000000000000000:ℚ) (9125787989421,9127005527866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (33775374251449,33966233668074), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428)⟩,⟨powerIntervalFromScaled (267632215417831129/200000000000000000:ℚ) (15304078768465,15313592780461), powerIntervalFromScaled (690897310472797041/500000000000000000:ℚ) (16038509421532,16049578658096)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (233/256:ℚ) (8152327609298,8160005741739)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274), powerIntervalFromScaled (341220253001/205579776000:ℚ) (29875661506473,30027423854153)⟩,⟨powerIntervalFromScaled (927407839256834709/1000000000000000000:ℚ) (8956087705277,8957527800940), powerIntervalFromScaled (964263060477257179/1000000000000000000:ℚ) (9481534848058,9482271017269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29545101647969,29693655254775), powerIntervalFromScaled (453550362117/274106368000:ℚ) (29676030493088,29825852967733)⟩,⟨powerIntervalFromScaled (906624477306734709/1000000000000000000:ℚ) (8663989586160,8665801741010), powerIntervalFromScaled (944105971835257179/1000000000000000000:ℚ) (9192979140755,9194107284948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428), powerIntervalFromScaled (48352766131/27410636800:ℚ) (34075697124844,34269658086953)⟩,⟨powerIntervalFromScaled (1344650034271634709/1000000000000000000:ℚ) (15412610763973,15422351412606), powerIntervalFromScaled (1388486483757257179/1000000000000000000:ℚ) (16152102269691,16163416502843)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8152327609298,8160005741739), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (341220253001/205579776000:ℚ) (29875661506473,30027423854153), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29998659090042,30151619748524)⟩,⟨powerIntervalFromScaled (931128653943440689/1000000000000000000:ℚ) (9008704187381,9010075774787), powerIntervalFromScaled (484071071339736919/500000000000000000:ℚ) (9537388216845,9538047025065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453550362117/274106368000:ℚ) (29676030493088,29825852967733), powerIntervalFromScaled (45447786797/27410636800:ℚ) (29807270294829,29958367360757)⟩,⟨powerIntervalFromScaled (911165552604940689/1000000000000000000:ℚ) (8727549794482,8729282194218), powerIntervalFromScaled (474408451951386919/500000000000000000:ℚ) (9260164802727,9261202844831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (34075697124844,34269658086953), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34226394090057,34421916027253)⟩,⟨powerIntervalFromScaled (1351132215780540689/1000000000000000000:ℚ) (15521270682266,15531239355146), powerIntervalFromScaled (697585885276186919/500000000000000000:ℚ) (16265835688652,16277396392976)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (235/256:ℚ) (8304940711654,8312052113684)⟩ ![
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29998659090042,30151619748524), powerIntervalFromScaled (913385485/548212736:ℚ) (30121928100767,30276092079759)⟩,⟨powerIntervalFromScaled (233708526049042251/250000000000000000:ℚ) (9061200228260,9062503018183), powerIntervalFromScaled (486002937424635337/500000000000000000:ℚ) (9593123654653,9593704790386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (29807270294829,29958367360757), powerIntervalFromScaled (455405373823/274106368000:ℚ) (29938821154850,30091198543849)⟩,⟨powerIntervalFromScaled (228923806168717251/250000000000000000:ℚ) (8791096666108,8792748653477), powerIntervalFromScaled (476758260629135337/500000000000000000:ℚ) (9327343155659,9328290395676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34226394090057,34421916027253), powerIntervalFromScaled (145651583867/82231910400:ℚ) (34377448229984,34574537956717)⟩,⟨powerIntervalFromScaled (339401901049417251/250000000000000000:ℚ) (15630056850834,15640254928142), powerIntervalFromScaled (700925231272535337/500000000000000000:ℚ) (16379707962890,16391516605374)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8304940711654,8312052113684), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (913385485/548212736:ℚ) (30121928100767,30276092079759), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30245468621111,30400840937090)⟩,⟨powerIntervalFromScaled (938524169266788091/1000000000000000000:ℚ) (9113574126562,9114807837669), powerIntervalFromScaled (487927117298245037/500000000000000000:ℚ) (9648739392857,9649242552857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (455405373823/274106368000:ℚ) (29938821154850,30091198543849), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30070683174634,30224346626822)⟩,⟨powerIntervalFromScaled (920213474675088091/1000000000000000000:ℚ) (8854628445425,8856199370727), powerIntervalFromScaled (479102401784845037/500000000000000000:ℚ) (9394512390259,9395368136016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (34377448229984,34574537956717), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520)⟩,⟨powerIntervalFromScaled (1364076182188488091/1000000000000000000:ℚ) (15738967605276,15749396459776), powerIntervalFromScaled (704261270519745037/500000000000000000:ℚ) (16493717384955,16505775424995)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (237/256:ℚ) (8459081049574,8465606980758)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30245468621111,30400840937090), powerIntervalFromScaled (343818860749/205579776000:ℚ) (30369280733403,30525866409610)⟩,⟨powerIntervalFromScaled (471099414249000549/500000000000000000:ℚ) (9165824191391,9166988550213), powerIntervalFromScaled (244921799907094357/250000000000000000:ℚ) (9704233673285,9704658562526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30070683174634,30224346626822), powerIntervalFromScaled (26897669737/16123904000:ℚ) (30202856455491,30357811719305)⟩,⟨powerIntervalFromScaled (462360141925150549/500000000000000000:ℚ) (8918143387164,8919632608232), powerIntervalFromScaled (240720432649469357/250000000000000000:ℚ) (9461670707521,9462434274654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520), powerIntervalFromScaled (8602639373/4837171200:ℚ) (34680628499898,34880874287625)⟩,⟨powerIntervalFromScaled (685268966251200549/500000000000000000:ℚ) (15848001289235,15858662286278), powerIntervalFromScaled (353796996857469357/250000000000000000:ℚ) (16607862255396,16620171144807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8459081049574,8465606980758), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (343818860749/205579776000:ℚ) (30369280733403,30525866409610), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30493364519840,30651168586270)⟩,⟨powerIntervalFromScaled (945858061321730963/1000000000000000000:ℚ) (9217948742215,9219043483119), powerIntervalFromScaled (491752373873794797/500000000000000000:ℚ) (9759604748117,9759951079765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/16123904000:ℚ) (30202856455491,30357811719305), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30335341098556,30491593930741)⟩,⟨powerIntervalFromScaled (929215633530530963/1000000000000000000:ℚ) (8981639756288,8983046638471), powerIntervalFromScaled (483773641097344797/500000000000000000:ℚ) (9528816318603,9529487030540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (34680628499898,34880874287625), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34832754862346,35034588940781)⟩,⟨powerIntervalFromScaled (1376992837971230963/1000000000000000000:ℚ) (15957156254294,15968050751830), powerIntervalFromScaled (710923391599344797/500000000000000000:ℚ) (16722140882660,16734702065680)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (239/256:ℚ) (8614750824935,8620672389799)⟩ ![
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30493364519840,30651168586270), powerIntervalFromScaled (345118164623/205579776000:ℚ) (30617720062492,30776747555884)⟩,⟨powerIntervalFromScaled (949501847258756569/1000000000000000000:ℚ) (9269946108790,9270970973949), powerIntervalFromScaled (12341335710655867/12500000000000000:ℚ) (9814850879827,9815118375210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30335341098556,30491593930741), powerIntervalFromScaled (91823079447/54821273600:ℚ) (30468137204796,30625693370390)⟩,⟨powerIntervalFromScaled (933699505130356569/1000000000000000000:ℚ) (9045115827877,9046439744028), powerIntervalFromScaled (12152517978788367/12500000000000000:ℚ) (9595947444732,9596524632678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34832754862346,35034588940781), powerIntervalFromScaled (9789210321/5482127360:ℚ) (34985238864432,35188668086527)⟩,⟨powerIntervalFromScaled (1383440881509356569/1000000000000000000:ℚ) (16066430859909,16077560208492), powerIntervalFromScaled (17856236373959617/12500000000000000:ℚ) (16836551583026,16849366496324)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8614750824935,8620672389799), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (345118164623/205579776000:ℚ) (30617720062492,30776747555884), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125)⟩,⟨powerIntervalFromScaled (476565082959042527/500000000000000000:ℚ) (9321814631085,9322769370448), powerIntervalFromScaled (198218700987080997/200000000000000000:ℚ) (9869970341086,9870158729671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91823079447/54821273600:ℚ) (30468137204796,30625693370390), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30601244875004,30760110147327)⟩,⟨powerIntervalFromScaled (469085940074242527/500000000000000000:ℚ) (9108569887032,9109810217487), powerIntervalFromScaled (195368835791120997/200000000000000000:ℚ) (9663062317087,9663545320008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (34985238864432,35188668086527), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190)⟩,⟨powerIntervalFromScaled (694941023056042527/500000000000000000:ℚ) (16175823473315,16187189016113), powerIntervalFromScaled (287028869848380997/200000000000000000:ℚ) (16951092680512,16964162753196)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (241/256:ℚ) (8771952224242,8777250373185)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125), powerIntervalFromScaled (115472489499/68526592000:ℚ) (30867246744062,31028736228529)⟩,⟨powerIntervalFromScaled (191348599399180147/200000000000000000:ℚ) (9373552659197,9374437030462), powerIntervalFromScaled (248716167520722973/250000000000000000:ℚ) (9924961414708,9925070434062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30601244875004,30760110147327), powerIntervalFromScaled (460970408941/274106368000:ℚ) (30734664209801,30894844370446)⟩,⟨powerIntervalFromScaled (188526548033340147/200000000000000000:ℚ) (9172000228760,9173156361320), powerIntervalFromScaled (245368871068647973/250000000000000000:ℚ) (9730159176709,9730547341317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190), powerIntervalFromScaled (147431440289/82231910400:ℚ) (35291280250264,35497920356887)⟩,⟨powerIntervalFromScaled (279263262971080147/200000000000000000:ℚ) (16285332469446,16296935542247), powerIntervalFromScaled (360445770729672973/250000000000000000:ℚ) (17065762506807,17079089160428)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8771952224242,8777250373185), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (115472489499/68526592000:ℚ) (30867246744062,31028736228529), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30992418046469,31155146108494)⟩,⟨powerIntervalFromScaled (480170160137518709/500000000000000000:ℚ) (9425158553283,9425972321862), powerIntervalFromScaled (499310165236926951/500000000000000000:ℚ) (9979822393553,9979851789323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (460970408941/274106368000:ℚ) (30734664209801,30894844370446), powerIntervalFromScaled (230948957397/137053184000:ℚ) (30868395309639,31029896148459)⟩,⟨powerIntervalFromScaled (473541033424468709/500000000000000000:ℚ) (9235405157867,9236476487786), powerIntervalFromScaled (493047667235176951/500000000000000000:ℚ) (9797236274389,9797528955123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (35291280250264,35497920356887), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35444837864897,35653093731527)⟩,⟨powerIntervalFromScaled (701371835447618709/500000000000000000:ℚ) (16394956230859,16406798162082), powerIntervalFromScaled (724207546388576951/500000000000000000:ℚ) (17180559401179,17194144049741)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (243/256:ℚ) (8930687418867,8935342949059)⟩ ![
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30992418046469,31155146108494), powerIntervalFromScaled (347716772371/205579776000:ℚ) (31117861432069,31281833135278)⟩,⟨powerIntervalFromScaled (963922115624465629/1000000000000000000:ℚ) (9476630683483,9477373622478), powerIntervalFromScaled (501180232189721617/500000000000000000:ℚ) (10034501106344,10034551580470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (30868395309639,31029896148459), powerIntervalFromScaled (462825420647/274106368000:ℚ) (31002438274802,31165265589894)⟩,⟨powerIntervalFromScaled (951519841941465629/1000000000000000000:ℚ) (9298782988873,9299768918838), powerIntervalFromScaled (495351854920521617/500000000000000000:ℚ) (9864291870573,9864488429585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35444837864897,35653093731527), powerIntervalFromScaled (148024725763/82231910400:ℚ) (35598753580937,35808632098810)⟩,⟨powerIntervalFromScaled (1409164097467265629/1000000000000000000:ℚ) (16504693147662,16516775258364), powerIntervalFromScaled (727520180366321617/500000000000000000:ℚ) (17295481710409,17309325760378)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8930687418867,8935342949059), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (347716772371/205579776000:ℚ) (31117861432069,31281833135278), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31243576982285,31408797397006)⟩,⟨powerIntervalFromScaled (96748836299788831/100000000000000000:ℚ) (9527967429839,9528639320009), powerIntervalFromScaled (1006085050162387277/1000000000000000000:ℚ) (10089016705911,10089147288215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (462825420647/274106368000:ℚ) (31002438274802,31165265589894), powerIntervalFromScaled (927505853/548212736:ℚ) (31136793205401,31300952803102)⟩,⟨powerIntervalFromScaled (95594604727118831/100000000000000000:ℚ) (9362132045896,9363031986011), powerIntervalFromScaled (995300590771987277/1000000000000000000:ℚ) (9931324235267,9931424042406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (35598753580937,35808632098810), powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228)⟩,⟨powerIntervalFromScaled (141557757788468831/100000000000000000:ℚ) (16614541617413,16626865221299), powerIntervalFromScaled (1461658868784587277/1000000000000000000:ℚ) (17410527788710,17424632639017)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (245/256:ℚ) (9090958565276,9094952121544)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31243576982285,31408797397006), powerIntervalFromScaled (69803215249/41115955200:ℚ) (31369564778412,31536038981664)⟩,⟨powerIntervalFromScaled (121379880304263083/125000000000000000:ℚ) (9579167182241,9579767811975), powerIntervalFromScaled (201958813255164949/200000000000000000:ℚ) (10143396918608,10143607839389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31136793205401,31300952803102), powerIntervalFromScaled (464680432353/274106368000:ℚ) (31271460201383,31436957896252)⟩,⟨powerIntervalFromScaled (120045083093213083/125000000000000000:ℚ) (9425450662565,9426264030332), powerIntervalFromScaled (199977191546924949/200000000000000000:ℚ) (9998331647938,9998334080732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228), powerIntervalFromScaled (49539337079/27410636800:ℚ) (35907659776875,36120804309067)⟩,⟨powerIntervalFromScaled (177748011942475583/125000000000000000:ℚ) (16724500045082,16737066448508), powerIntervalFromScaled (293654119803224949/200000000000000000:ℚ) (17525695997655,17540063039704)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9090958565276,9094952121544), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (69803215249/41115955200:ℚ) (31369564778412,31536038981664), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31495824901619,31663557977101)⟩,⟨powerIntervalFromScaled (487287067027596541/500000000000000000:ℚ) (9630228340338,9630757505621), powerIntervalFromScaled (253371872815622689/250000000000000000:ℚ) (10197640084762,10197931566358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (464680432353/274106368000:ℚ) (31271460201383,31436957896252), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31406439362525,31573280977332)⟩,⟨powerIntervalFromScaled (482381838176146541/500000000000000000:ℚ) (9488737181923,9489463402226), powerIntervalFromScaled (251114947821397689/250000000000000000:ℚ) (10065216841054,10065312397419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (35907659776875,36120804309067), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36062650486103,36277438400405)⟩,⟨powerIntervalFromScaled (714191816950746541/500000000000000000:ℚ) (16834566842942,16847377344931), powerIntervalFromScaled (368718883398222689/250000000000000000:ℚ) (17640984706095,17655615323774)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (247/256:ℚ) (9252767805254,9256079880952)⟩ ![
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31495824901619,31663557977101), powerIntervalFromScaled (116771793373/68526592000:ℚ) (31622357432947,31791354471034)⟩,⟨powerIntervalFromScaled (122261702258352989/125000000000000000:ℚ) (9681149313482,9681606817868), powerIntervalFromScaled (40686612150195141/40000000000000000:ℚ) (10251744554382,10252116811201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31406439362525,31573280977332), powerIntervalFromScaled (466535444059/274106368000:ℚ) (31541730788436,31709922154154)⟩,⟨powerIntervalFromScaled (121144383019677989/125000000000000000:ℚ) (9551989956329,9552628461418), powerIntervalFromScaled (40360882882675141/40000000000000000:ℚ) (10132070629140,10132264781820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36062650486103,36277438400405), powerIntervalFromScaled (149211296711/82231910400:ℚ) (36217999755407,36434437981116)⟩,⟨powerIntervalFromScaled (179347022064402989/125000000000000000:ℚ) (16944740430512,16957796322758), powerIntervalFromScaled (59258946190523141/40000000000000000:ℚ) (17756392290101,17771287859787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9252767805254,9256079880952), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (116771793373/68526592000:ℚ) (31622357432947,31791354471034), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041)⟩,⟨powerIntervalFromScaled (981597474756706231/1000000000000000000:ℚ) (9731928520649,9732314175232), powerIntervalFromScaled (510413741236705837/500000000000000000:ℚ) (10305708687076,10306161925626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (466535444059/274106368000:ℚ) (31541730788436,31709922154154), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31677334578560,31846881534351)⟩,⟨powerIntervalFromScaled (973534810305606231/1000000000000000000:ℚ) (9615207347366,9615757576837), powerIntervalFromScaled (506786390402205837/500000000000000000:ℚ) (10198893759915,10199187108440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (36217999755407,36434437981116), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870)⟩,⟨powerIntervalFromScaled (1441161707002706231/1000000000000000000:ℚ) (17055019234487,17068321801362), powerIntervalFromScaled (744032472428155837/500000000000000000:ℚ) (17871917132888,17887079023452)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (249/256:ℚ) (9416117266122,9418728203996)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041), powerIntervalFromScaled (351614683993/205579776000:ℚ) (31876240043500,32047780304567)⟩,⟨powerIntervalFromScaled (246271421123668769/250000000000000000:ℚ) (9782564390384,9782878013765), powerIntervalFromScaled (512237003113183809/500000000000000000:ℚ) (10359530851995,10360065270912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31677334578560,31846881534351), powerIntervalFromScaled (93678091153/54821273600:ℚ) (31813250832174,31984159225378)⟩,⟨powerIntervalFromScaled (244475724254893769/250000000000000000:ℚ) (9678387725758,9678849126538), powerIntervalFromScaled (509055949153733809/500000000000000000:ℚ) (10265684557388,10266077693677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870), powerIntervalFromScaled (29960916437/16446382080:ℚ) (36529774430794,36749534105132)⟩,⟨powerIntervalFromScaled (361885052265168769/250000000000000000:ℚ) (17165401688659,17178952207226), powerIntervalFromScaled (747324693141433809/500000000000000000:ℚ) (17987557624738,18002987197557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9416117266122,9418728203996), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (351614683993/205579776000:ℚ) (31876240043500,32047780304567), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32003590284178,32176409818923)⟩,⟨powerIntervalFromScaled (197711645546290197/200000000000000000:ℚ) (9833055360726,9833296778984), powerIntervalFromScaled (514052426954494091/500000000000000000:ℚ) (10413209427768,10413825217845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93678091153/54821273600:ℚ) (31813250832174,31984159225378), powerIntervalFromScaled (234658980809/137053184000:ℚ) (31949479648391,32121755334513)⟩,⟨powerIntervalFromScaled (196451861319770197/200000000000000000:ℚ) (9741529471273,9741901497602), powerIntervalFromScaled (511319702733994091/500000000000000000:ℚ) (10332441354563,10332934862935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (36529774430794,36749534105132), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36686200064679,36907630895164)⟩,⟨powerIntervalFromScaled (290782333292170197/200000000000000000:ℚ) (17275886233855,17289685973873), powerIntervalFromScaled (750613480766544091/500000000000000000:ℚ) (18103312162937,18119010771900)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (251/256:ℚ) (9581009060952,9582899053989)⟩ ![
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32003590284178,32176409818923), powerIntervalFromScaled (352913987867/205579776000:ℚ) (32131213255883,32305317181286)⟩,⟨powerIntervalFromScaled (992015084998514459/1000000000000000000:ℚ) (9883399879149,9883568925811), powerIntervalFromScaled (257930001125728939/250000000000000000:ℚ) (10466742802435,10467440146655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (31949479648391,32121755334513), powerIntervalFromScaled (470245467471/274106368000:ℚ) (32086021126159,32259669968859)⟩,⟨powerIntervalFromScaled (986604021419814459/1000000000000000000:ℚ) (9804630972646,9804913086057), powerIntervalFromScaled (256788820815053939/250000000000000000:ℚ) (10399162493353,10399756950550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36686200064679,36907630895164), powerIntervalFromScaled (50132622553/27410636800:ℚ) (36842984714246,37066093668026)⟩,⟨powerIntervalFromScaled (1460276063048614459/1000000000000000000:ℚ) (17386471317860,17400521541795), powerIntervalFromScaled (376949413294228939/250000000000000000:ℚ) (18219179151713,18235148143227)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9581009060952,9582899053989), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (352913987867/205579776000:ℚ) (32131213255883,32305317181286), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32259109039029,32434502478699)⟩,⟨powerIntervalFromScaled (15554003701669973/15625000000000000:ℚ) (9933596402494,9933692918506), powerIntervalFromScaled (129414929634425489/125000000000000000:ℚ) (10520129373389,10520908446950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (470245467471/274106368000:ℚ) (32086021126159,32259669968859), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32222875364260,32397903235343)⟩,⟨powerIntervalFromScaled (15483390998976223/15625000000000000:ℚ) (9867690627481,9867882296787), powerIntervalFromScaled (128957439092475489/125000000000000000:ℚ) (10465846324500,10466542299698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (36842984714246,37066093668026), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575)⟩,⟨powerIntervalFromScaled (45832293210724321/31250000000000000:ℚ) (17497155395361,17511457358392), powerIntervalFromScaled (189295180482875489/125000000000000000:ℚ) (18335157002158,18351397715157)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (253/256:ℚ) (9747445288775,9748594381041)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32259109039029,32434502478699), powerIntervalFromScaled (118071097247/68526592000:ℚ) (32387277713906,32563965798072)⟩,⟨powerIntervalFromScaled (998881664147287471/1000000000000000000:ℚ) (9983643396917,9983667230610), powerIntervalFromScaled (1038903130778402483/1000000000000000000:ℚ) (10573367547307,10574228517656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32222875364260,32397903235343), powerIntervalFromScaled (472100479177/274106368000:ℚ) (32360042461315,32536455240716)⟩,⟨powerIntervalFromScaled (995258296670387471/1000000000000000000:ℚ) (9930706842180,9930807543452), powerIntervalFromScaled (1036152075042802483/1000000000000000000:ℚ) (10532491207482,10533289262314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575), powerIntervalFromScaled (150991153133/82231910400:ℚ) (37157631513949,37384117653469)⟩,⟨powerIntervalFromScaled (1472983609536587471/1000000000000000000:ℚ) (17607936927875,17622491877905), powerIntervalFromScaled (1520918316318102483/1000000000000000000:ℚ) (18451244132171,18467757898124)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9747445288775,9748594381041), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (118071097247/68526592000:ℚ) (32387277713906,32563965798072), powerIntervalFromScaled (177431471839/102789888000:ℚ) (32515719360679,32693707226185)⟩,⟨powerIntervalFromScaled (1002291347488527841/1000000000000000000:ℚ) (10033490344873,10033539337814), powerIntervalFromScaled (41698842593945281/40000000000000000:ℚ) (10626455740103,10627398766963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (472100479177/274106368000:ℚ) (32360042461315,32536455240716), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32497522515781,32675326091556)⟩,⟨powerIntervalFromScaled (999567822229427841/1000000000000000000:ℚ) (9993678031850,9993687248402), powerIntervalFromScaled (41625318055429281/40000000000000000:ℚ) (10599095510447,10599996199014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (37157631513949,37384117653469), powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164)⟩,⟨powerIntervalFromScaled (1479326727492827841/1000000000000000000:ℚ) (17718814383678,17733623561342), powerIntervalFromScaled (61098730133861281/40000000000000000:ℚ) (18567438966393,18584227109312)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (255/256:ℚ) (9915428034785,9915816122253)⟩ ![
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (32515719360679,32693707226185), powerIntervalFromScaled (71102519123/41115955200:ℚ) (32644434059390,32823726849683)⟩,⟨powerIntervalFromScaled (1005685267777551443/1000000000000000000:ℚ) (10083160753211,10083282709764), powerIntervalFromScaled (1046023218605956127/1000000000000000000:ℚ) (10679392376851,10680417612254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32497522515781,32675326091556), powerIntervalFromScaled (473955490883/274106368000:ℚ) (32635315625951,32814515894267)⟩,⟨powerIntervalFromScaled (1003865583287751443/1000000000000000000:ℚ) (10056519842598,10056602620234), powerIntervalFromScaled (1045102123064356127/1000000000000000000:ℚ) (10665657610122,10666661479015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164), powerIntervalFromScaled (151584438607/82231910400:ℚ) (37473715735082,37703607041918)⟩,⟨powerIntervalFromScaled (1485662720747651443/1000000000000000000:ℚ) (17829786237748,17844850876421), powerIntervalFromScaled (1534011237829456127/1000000000000000000:ℚ) (18683739936142,18700803772586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915428034785,9915816122253), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (71102519123/41115955200:ℚ) (32644434059390,32823726849683), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (504531702969387231/500000000000000000:ℚ) (10132676956629,10132872006483), powerIntervalFromScaled (209911914290686067/200000000000000000:ℚ) (10732175891743,10733283480057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473955490883/274106368000:ℚ) (32635315625951,32814515894267), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (504075781297437231/500000000000000000:ℚ) (10119303765540,10119479039613), powerIntervalFromScaled (209911914290686067/200000000000000000:ℚ) (10732175891743,10733283480057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (37473715735082,37703607041918), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (745995786753987231/500000000000000000:ℚ) (17940850971705,17956172297511), powerIntervalFromScaled (308109450544846067/200000000000000000:ℚ) (18800145479348,18817486318437)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T6Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T6Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T6Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T6Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T6Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T6Pack4Fast.wy smallRowParametersB6T6Pack4Fast.wz smallRowParametersB6T6Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T7Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)]⟩,(5989383273129/8000000000000:ℚ),(5584751273129/8000000000000:ℚ),(-24729/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (747574441/6424368000:ℚ) (93937317676,95979816364)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106582072298699511/200000000000000000:ℚ) (3982035857455,3987386567934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (311716866023,316738968460)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (361578993766,367153283709)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (93937317676,95979816364), powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403)⟩,⟨powerIntervalFromScaled (84019612414872221/200000000000000000:ℚ) (2811745392011,2816952747576), powerIntervalFromScaled (173542303490275673/200000000000000000:ℚ) (8125412858643,8127873043613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (311716866023,316738968460), powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343)⟩,⟨powerIntervalFromScaled (76068941616072221/200000000000000000:ℚ) (2431168461105,2436187620757), powerIntervalFromScaled (169186712523335673/200000000000000000:ℚ) (7828807849074,7831602921876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (361578993766,367153283709), powerIntervalFromScaled (927505853/2141456000:ℚ) (1627190059291,1640862566351)⟩,⟨powerIntervalFromScaled (71562760335912221/200000000000000000:ℚ) (2223396160458,2228276655930), powerIntervalFromScaled (168189469968475673/200000000000000000:ℚ) (7761390771854,7764259701916)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410)⟩,⟨powerIntervalFromScaled (733455628100188151/1000000000000000000:ℚ) (6353995779675,6358199387437), powerIntervalFromScaled (104926409048309323/125000000000000000:ℚ) (7740659141298,7743550612276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1811324934161,1825642499066)⟩,⟨powerIntervalFromScaled (692798044534588151/1000000000000000000:ℚ) (5845389257132,5849968101394), powerIntervalFromScaled (99982782215246823/125000000000000000:ℚ) (7212981801438,7216419154603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1627190059291,1640862566351), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2101063877079,2116224099828)⟩,⟨powerIntervalFromScaled (663739884458388151/1000000000000000000:ℚ) (5490217413152,5495020348384), powerIntervalFromScaled (97177891721146823/125000000000000000:ℚ) (6918881832954,6922599272557)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410), powerIntervalFromScaled (437175413/1007744000:ℚ) (1632875046189,1646568857391)⟩,⟨powerIntervalFromScaled (773928409800909201/1000000000000000000:ℚ) (6873427828572,6877186950372), powerIntervalFromScaled (827372695853464319/1000000000000000000:ℚ) (7578790136397,7581854804606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1811324934161,1825642499066), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2036809179165,2051799426794)⟩,⟨powerIntervalFromScaled (733405352860609201/1000000000000000000:ℚ) (6353358612102,6357562728096), powerIntervalFromScaled (786869848842964319/1000000000000000000:ℚ) (7042223505994,7045825654967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2101063877079,2116224099828), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2362616508025,2378377692904)⟩,⟨powerIntervalFromScaled (700747526249609201/1000000000000000000:ℚ) (5943774188768,5948285311362), powerIntervalFromScaled (757895954551164319/1000000000000000000:ℚ) (6666122458363,6670066085259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1632875046189,1646568857391), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527)⟩,⟨powerIntervalFromScaled (388662304757249379/500000000000000000:ℚ) (6917599082426,6921317704315), powerIntervalFromScaled (166035241463731719/200000000000000000:ℚ) (7616388995733,7619413878928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2036809179165,2051799426794), powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257)⟩,⟨powerIntervalFromScaled (368668855670749379/500000000000000000:ℚ) (6403256699988,6407420733954), powerIntervalFromScaled (157956558804211719/200000000000000000:ℚ) (7080395451723,7083961280041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2362616508025,2378377692904), powerIntervalFromScaled (927505853/1713164800:ℚ) (2640784794318,2657038427732)⟩,⟨powerIntervalFromScaled (350426778196999379/500000000000000000:ℚ) (5945089954657,5949600155396), powerIntervalFromScaled (151440412227011719/200000000000000000:ℚ) (6657195618780,6661146981814)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366)⟩,⟨powerIntervalFromScaled (776487403982182913/1000000000000000000:ℚ) (6906702003860,6910430655391), powerIntervalFromScaled (828778776502279593/1000000000000000000:ℚ) (7597640208759,7600684964756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756)⟩,⟨powerIntervalFromScaled (737445478743182913/1000000000000000000:ℚ) (6404625909483,6408788835586), powerIntervalFromScaled (788896921552479593/1000000000000000000:ℚ) (7068779853465,7072356765851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2640784794318,2657038427732), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2935714308959,2952342385045)⟩,⟨powerIntervalFromScaled (696906465114282913/1000000000000000000:ℚ) (5896171296774,5900715484844), powerIntervalFromScaled (752480218418079593/1000000000000000000:ℚ) (6596550434350,6600553890512)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836)⟩,⟨powerIntervalFromScaled (385714632297740517/500000000000000000:ℚ) (6840980984033,6844769592486), powerIntervalFromScaled (102899372152664613/125000000000000000:ℚ) (7522870693233,7525994029264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659)⟩,⟨powerIntervalFromScaled (366873912056590517/500000000000000000:ℚ) (6357699351222,6361900003010), powerIntervalFromScaled (98029307959127113/125000000000000000:ℚ) (7007745090613,7011379786776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2935714308959,2952342385045), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3247544699450,3264420041077)⟩,⟨powerIntervalFromScaled (344461814935690517/500000000000000000:ℚ) (5797627194458,5802238047304), powerIntervalFromScaled (92968831396114613/125000000000000000:ℚ) (6484895590018,6488992825426)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339)⟩,⟨powerIntervalFromScaled (381082871531871109/500000000000000000:ℚ) (6721135900925,6725031468770), powerIntervalFromScaled (81344314377646269/100000000000000000:ℚ) (7392852122495,7396109518805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432)⟩,⟨powerIntervalFromScaled (363133286577221109/500000000000000000:ℚ) (6263090316518,6267365488969), powerIntervalFromScaled (77582090225996269/100000000000000000:ℚ) (6898030696157,6901767310841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3247544699450,3264420041077), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3576410195016,3593396749822)⟩,⟨powerIntervalFromScaled (338462577557721109/500000000000000000:ℚ) (5650504847440,5655210672355), powerIntervalFromScaled (73103691551096269/100000000000000000:ℚ) (6323364945127,6327592879861)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859)⟩,⟨powerIntervalFromScaled (149743154497087291/200000000000000000:ℚ) (6548327623302,6552371922540), powerIntervalFromScaled (799545790373230903/1000000000000000000:ℚ) (7208807132006,7212248584878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432), powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862)⟩,⟨powerIntervalFromScaled (143005311897027291/200000000000000000:ℚ) (6121794344689,6126176924168), powerIntervalFromScaled (763685451966930903/1000000000000000000:ℚ) (6740750856382,6744629129901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3576410195016,3593396749822), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3922440049655,3939393164066)⟩,⟨powerIntervalFromScaled (132186843552947291/200000000000000000:ℚ) (5456298997784,5461121614806), powerIntervalFromScaled (714366375062630903/1000000000000000000:ℚ) (6113527070902,6117915788691)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3743258742038,3760247559644)⟩,⟨powerIntervalFromScaled (139041067678848469/200000000000000000:ℚ) (5875127697338,5879686324262), powerIntervalFromScaled (9917235564722463/12500000000000000:ℚ) (7127608948399,7131129438424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822)⟩,⟨powerIntervalFromScaled (133448215595288469/200000000000000000:ℚ) (5532637401864,5537415292501), powerIntervalFromScaled (9496379337374963/12500000000000000:ℚ) (6689482238878,6693405539458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3922440049655,3939393164066), powerIntervalFromScaled (12057576089/17131648000:ℚ) (4666487267137,4682906390334)⟩,⟨powerIntervalFromScaled (120587891065048469/200000000000000000:ℚ) (4770331580004,4775483477533), powerIntervalFromScaled (8820243519918713/12500000000000000:ℚ) (6004327078645,6008795338266)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3743258742038,3760247559644), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4519977614550,4536548075959)⟩,⟨powerIntervalFromScaled (128741037550406097/200000000000000000:ℚ) (5249478727215,5254414633909), powerIntervalFromScaled (185247714179702149/250000000000000000:ℚ) (6449722359882,6453848559450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270)⟩,⟨powerIntervalFromScaled (124647955824186097/200000000000000000:ℚ) (5007121290844,5012174801272), powerIntervalFromScaled (178254839964102149/250000000000000000:ℚ) (6096669810430,6101070993945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/17131648000:ℚ) (4666487267137,4682906390334), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5480634599180,5495843947043)⟩,⟨powerIntervalFromScaled (109555120128726097/200000000000000000:ℚ) (4145581023862,4150907838783), powerIntervalFromScaled (162167001052227149/250000000000000000:ℚ) (5308793658571,5313698268922)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4519977614550,4536548075959), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (337846119272612769/500000000000000000:ℚ) (5635455058166,5640170285860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (327602537007462769/500000000000000000:ℚ) (5387244922947,5392106658121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5480634599180,5495843947043), powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905)⟩,⟨powerIntervalFromScaled (381730885946527943/1000000000000000000:ℚ) (2444141925440,2449168859917), powerIntervalFromScaled (289813270041112769/500000000000000000:ℚ) (4502924661296,4508167012851)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874)⟩,⟨powerIntervalFromScaled (195886748063/5000000000000:ℚ) (87430385071,88036771674), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517)⟩,⟨powerIntervalFromScaled (1031587477483/10000000000000:ℚ) (360409230204,362160065459), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905), powerIntervalFromScaled (927505853/856582400:ℚ) (11874699442666,11884149356347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90375262535631531/200000000000000000:ℚ) (3128285755197,3133591802618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (498512344160730903/1000000000000000000:ℚ) (3611694962543,3617062913651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (355600869557511849/1000000000000000000:ℚ) (2203308086112,2208173713320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11874699442666,11884149356347), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17605733256075,17651897834199)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (581817177984130903/1000000000000000000:ℚ) (4527843618902,4533078498878)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412)⟩,⟨powerIntervalFromScaled (14157744160954209/100000000000000000:ℚ) (572711303233,575104920265), powerIntervalFromScaled (130573229352035673/200000000000000000:ℚ) (5359133666048,5364010957287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (86431506392755673/200000000000000000:ℚ) (2930608921992,2935859136031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17605733256075,17651897834199), powerIntervalFromScaled (12057576089/8565824000:ℚ) (20928604314858,21000284374346)⟩,⟨powerIntervalFromScaled (22429065989594209/100000000000000000:ℚ) (1122692478502,1126278614371), powerIntervalFromScaled (144350737330715673/200000000000000000:ℚ) (6206237166541,6210556120736)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22110109084831,22191477248877)⟩,⟨powerIntervalFromScaled (394834894738282113/1000000000000000000:ℚ) (2567857176524,2572953278454), powerIntervalFromScaled (13695619072411139/20000000000000000:ℚ) (5746695522134,5751339875836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393)⟩,⟨powerIntervalFromScaled (175802649915682113/1000000000000000000:ℚ) (786140457440,789061516170), powerIntervalFromScaled (8611482189443139/20000000000000000:ℚ) (2914913348889,2920158312927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (20928604314858,21000284374346), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22706153321865,22792521801336)⟩,⟨powerIntervalFromScaled (463176153697282113/1000000000000000000:ℚ) (3243389142838,3248719229070), powerIntervalFromScaled (14897708177329139/20000000000000000:ℚ) (6499375484991,6503460715754)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22110109084831,22191477248877), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757)⟩,⟨powerIntervalFromScaled (95506193359552221/200000000000000000:ℚ) (3391494691461,3396846970658), powerIntervalFromScaled (788350640881137637/1000000000000000000:ℚ) (7061620006614,7065203737361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702)⟩,⟨powerIntervalFromScaled (45070824053492221/200000000000000000:ℚ) (1130488629900,1134088223394), powerIntervalFromScaled (498485841875637637/1000000000000000000:ℚ) (3611414065961,3616782009811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22706153321865,22792521801336), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24561743019524,24664137829156)⟩,⟨powerIntervalFromScaled (107427078100232221/200000000000000000:ℚ) (4028306891494,4033651817742), powerIntervalFromScaled (838606925321037637/1000000000000000000:ℚ) (7729810293885,7732713528282)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25073640425145,25180573788754)⟩,⟨powerIntervalFromScaled (154258351694801307/250000000000000000:ℚ) (4934343303601,4939428827836), powerIntervalFromScaled (157263536372619511/200000000000000000:ℚ) (7034995140507,7038604133383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22014904931042,22095481307226)⟩,⟨powerIntervalFromScaled (82398036412626307/250000000000000000:ℚ) (1971596278170,1976270425305), powerIntervalFromScaled (95561686742059511/200000000000000000:ℚ) (3394378009427,3399730625698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24561743019524,24664137829156), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25518946011802,25629867256693)⟩,⟨powerIntervalFromScaled (166713192410526307/250000000000000000:ℚ) (5527927618175,5532708312910), powerIntervalFromScaled (166249405731399511/200000000000000000:ℚ) (7630765682341,7633775281393)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25073640425145,25180573788754), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252)⟩,⟨powerIntervalFromScaled (659548512776701519/1000000000000000000:ℚ) (5439571417087,5444403627568), powerIntervalFromScaled (41727008920071549/50000000000000000:ℚ) (7675032737561,7677995027954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22014904931042,22095481307226), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966)⟩,⟨powerIntervalFromScaled (353674963366401519/1000000000000000000:ℚ) (2185872540799,2190725046430), powerIntervalFromScaled (25341997173641549/50000000000000000:ℚ) (3700300211865,3705668875045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25518946011802,25629867256693), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26495828921193,26615624826572)⟩,⟨powerIntervalFromScaled (704079071442401519/1000000000000000000:ℚ) (5985160531773,5989642455318), powerIntervalFromScaled (43693612006671549/50000000000000000:ℚ) (8209949958537,8212311781431)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27160903987254,27286838554471)⟩,⟨powerIntervalFromScaled (350814166050746059/500000000000000000:ℚ) (5954707219457,5959210669235), powerIntervalFromScaled (27573813702519321/31250000000000000:ℚ) (8326899133558,8329122794077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904)⟩,⟨powerIntervalFromScaled (188393218874746059/500000000000000000:ℚ) (2397966263139,2402965063767), powerIntervalFromScaled (8358158765998723/15625000000000000:ℚ) (4004047281032,4009395337128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26495828921193,26615624826572), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27492446589176,27621469844033)⟩,⟨powerIntervalFromScaled (370302128760196059/500000000000000000:ℚ) (6444800038189,6448930268890), powerIntervalFromScaled (28619536482400571/31250000000000000:ℚ) (8792921787673,8794571455622)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27160903987254,27286838554471), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27696743665829,27827679492710)⟩,⟨powerIntervalFromScaled (38776211187785249/50000000000000000:ℚ) (6894171964211,6897912117392), powerIntervalFromScaled (437557794777013263/500000000000000000:ℚ) (8227044681635,8229386459632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24153705795494,24252518530470)⟩,⟨powerIntervalFromScaled (21558798591795249/50000000000000000:ℚ) (2920876127994,2926123101004), powerIntervalFromScaled (258799746665013263/500000000000000000:ℚ) (3815782258776,3821147216451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27492446589176,27621469844033), powerIntervalFromScaled (6492540971/4030976000:ℚ) (27998172879277,28131943447331)⟩,⟨powerIntervalFromScaled (40433924197395249/50000000000000000:ℚ) (7329587608309,7332909034514), powerIntervalFromScaled (452770992508063263/500000000000000000:ℚ) (8648859947688,8650690987268)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27696743665829,27827679492710), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176)⟩,⟨powerIntervalFromScaled (79684735041503411/100000000000000000:ℚ) (7173241827714,7176718064236), powerIntervalFromScaled (449044804026583191/500000000000000000:ℚ) (8544928001372,8546887722684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24153705795494,24252518530470), powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475)⟩,⟨powerIntervalFromScaled (44254356338153411/100000000000000000:ℚ) (3034218014098,3039499837981), powerIntervalFromScaled (265179675891533191/500000000000000000:ℚ) (3954180128473,3959533943651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (27998172879277,28131943447331), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28508853068572,28647460771546)⟩,⟨powerIntervalFromScaled (82699027175983411/100000000000000000:ℚ) (7573665880604,7576735950003), powerIntervalFromScaled (462705441095083191/500000000000000000:ℚ) (8927888749482,8929365375912)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28785308738853,28926552901302)⟩,⟨powerIntervalFromScaled (102257227538840439/125000000000000000:ℚ) (7454288949199,7457483410478), powerIntervalFromScaled (46047802202938587/50000000000000000:ℚ) (8865083666711,8866641188142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25039101194099,25145726781123)⟩,⟨powerIntervalFromScaled (56707909671065439/125000000000000000:ℚ) (3146400542355,3151710776862), powerIntervalFromScaled (27143671602043587/50000000000000000:ℚ) (4091418082494,4096753871681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28508853068572,28647460771546), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29024493794442,29168028997064)⟩,⟨powerIntervalFromScaled (105640275584327939/125000000000000000:ℚ) (7817825158411,7820632320909), powerIntervalFromScaled (47255182681748587/50000000000000000:ℚ) (9207194803578,9208303942744)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28785308738853,28926552901302), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29338050221578,29484602776066)⟩,⟨powerIntervalFromScaled (167830905165911129/200000000000000000:ℚ) (7737195679875,7740090908697), powerIntervalFromScaled (943713674611856849/1000000000000000000:ℚ) (9187391321914,9188526927742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25039101194099,25145726781123), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946)⟩,⟨powerIntervalFromScaled (92906754270831129/200000000000000000:ℚ) (3257306542174,3262639126951), powerIntervalFromScaled (555140258899856849/1000000000000000000:ℚ) (4227373797651,4232685108993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29024493794442,29168028997064), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29545101647969,29693655254775)⟩,⟨powerIntervalFromScaled (172614606277691129/200000000000000000:ℚ) (8061946817478,8064480006323), powerIntervalFromScaled (964618922482756849/1000000000000000000:ℚ) (9486654437870,9487383535980)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29338050221578,29484602776066), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29896441627776,30048406261029)⟩,⟨powerIntervalFromScaled (860136381347888091/1000000000000000000:ℚ) (8021847636428,8024426575842), powerIntervalFromScaled (966361301164857179/1000000000000000000:ℚ) (9511733695453,9512428096374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25941636891856,26056377086451)⟩,⟨powerIntervalFromScaled (475153726921088091/1000000000000000000:ℚ) (3366823237704,3372172486190), powerIntervalFromScaled (567158383707057179/1000000000000000000:ℚ) (4361929029714,4367209836628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29545101647969,29693655254775), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30070683174634,30224346626822)⟩,⟨powerIntervalFromScaled (880841523986988091/1000000000000000000:ℚ) (8305915192497,8308163820303), powerIntervalFromScaled (983955337744157179/1000000000000000000:ℚ) (9766146840883,9766483860681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29896441627776,30048406261029), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351)⟩,⟨powerIntervalFromScaled (440501161223242527/500000000000000000:ℚ) (8308133507820,8310379499858), powerIntervalFromScaled (247224437175619357/250000000000000000:ℚ) (9837996427112,9838230759036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25941636891856,26056377086451), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748)⟩,⟨powerIntervalFromScaled (242760924427242527/500000000000000000:ℚ) (3474842018916,3480202611900), powerIntervalFromScaled (144731595860544357/250000000000000000:ℚ) (4494969417710,4500214112244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30070683174634,30224346626822), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30601244875004,30760110147327)⟩,⟨powerIntervalFromScaled (449213238566142527/500000000000000000:ℚ) (8549617440707,8551571395360), powerIntervalFromScaled (250777893350019357/250000000000000000:ℚ) (10045487352638,10045553935773)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31030205738355,31193308176779)⟩,⟨powerIntervalFromScaled (90175130516578831/100000000000000000:ℚ) (8595944879599,8597841663847), powerIntervalFromScaled (252830466226972973/250000000000000000:ℚ) (10165823732759,10166067910059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748), powerIntervalFromScaled (649651937/411159552:ℚ) (26861357908646,26984518126160)⟩,⟨powerIntervalFromScaled (49563686436128831/100000000000000000:ℚ) (3581258236523,3586625215392), powerIntervalFromScaled (147610714961497973/250000000000000000:ℚ) (4626384307244,4631587693192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30601244875004,30760110147327), powerIntervalFromScaled (927505853/548212736:ℚ) (31136793205401,31300952803102)⟩,⟨powerIntervalFromScaled (91582670729138831/100000000000000000:ℚ) (8792943416543,8794593057003), powerIntervalFromScaled (255521581885047973/250000000000000000:ℚ) (10324279062094,10324760264130)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31030205738355,31193308176779), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613)⟩,⟨powerIntervalFromScaled (922382305297506231/1000000000000000000:ℚ) (8885176073691,8886707785722), powerIntervalFromScaled (206726503874144949/200000000000000000:ℚ) (10495098441878,10495839146196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26861357908646,26984518126160), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830)⟩,⟨powerIntervalFromScaled (505497522326606231/1000000000000000000:ℚ) (3685971017715,3691339777437), powerIntervalFromScaled (120341287718484949/200000000000000000:ℚ) (4756066590589,4761223876390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31136793205401,31300952803102), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31677334578560,31846881534351)⟩,⟨powerIntervalFromScaled (933041052002106231/1000000000000000000:ℚ) (9035785556180,9037121708191), powerIntervalFromScaled (208175664308904949/200000000000000000:ℚ) (10602746546300,10603652878656)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32186663557164,32361326270645)⟩,⟨powerIntervalFromScaled (14732723714244973/15625000000000000:ℚ) (9175724001965,9176875171666), powerIntervalFromScaled (527914301417083809/500000000000000000:ℚ) (10825948785164,10827203613439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27798308653536,27930197927299)⟩,⟨powerIntervalFromScaled (16096956018949321/31250000000000000:ℚ) (3788883100195,3794249382061), powerIntervalFromScaled (306357884249783809/500000000000000000:ℚ) (4883912561630,4889019353067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31677334578560,31846881534351), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32222875364260,32397903235343)⟩,⟨powerIntervalFromScaled (29689636536705571/31250000000000000:ℚ) (9278038771006,9279052722724), powerIntervalFromScaled (529743149651983809/500000000000000000:ℚ) (10880779770083,10882121243794)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32186663557164,32361326270645), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (481643177858087231/500000000000000000:ℚ) (9467488032070,9468243581852), powerIntervalFromScaled (1077909026479302483/1000000000000000000:ℚ) (11158271013659,11160057143620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27798308653536,27930197927299), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (262225432676687231/500000000000000000:ℚ) (3889900682347,3895260566495), powerIntervalFromScaled (623469520779802483/1000000000000000000:ℚ) (5009821784025,5014874076743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32222875364260,32397903235343), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (483453768212887231/500000000000000000:ℚ) (9519600349136,9520283846678), powerIntervalFromScaled (1077909026479302483/1000000000000000000:ℚ) (11158271013659,11160057143620)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T7Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T7Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (311716866023,316738968460)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (361578993766,367153283709)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432), powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117)⟩,⟨powerIntervalFromScaled (74006536300592221/200000000000000000:ℚ) (2335345992261,2340304561853), powerIntervalFromScaled (12769837117001139/20000000000000000:ℚ) (5187397294541,5192364910778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (311716866023,316738968460), powerIntervalFromScaled (649651937/2141456000:ℚ) (751412358047,760428906559)⟩,⟨powerIntervalFromScaled (89171433531752221/200000000000000000:ℚ) (3067512768214,3072803645571), powerIntervalFromScaled (13796830842611139/20000000000000000:ℚ) (5808931596623,5813534925248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (361578993766,367153283709), powerIntervalFromScaled (2782517559/8565824000:ℚ) (871608032611,881463911522)⟩,⟨powerIntervalFromScaled (86750733432492221/200000000000000000:ℚ) (2946457477542,2951712868328), powerIntervalFromScaled (13697106587125139/20000000000000000:ℚ) (5747608671958,5752252430800)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (47656955343904209/100000000000000000:ℚ) (3381510093876,3386861178176), powerIntervalFromScaled (145311450892435673/200000000000000000:ℚ) (6266757927692,6271030249876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (751412358047,760428906559), powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343)⟩,⟨powerIntervalFromScaled (57754198405414209/100000000000000000:ℚ) (4479252855450,4484502118458), powerIntervalFromScaled (160392802682855673/200000000000000000:ℚ) (7240726445113,7244136462492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (871608032611,881463911522), powerIntervalFromScaled (927505853/2141456000:ℚ) (1627190059291,1640862566351)⟩,⟨powerIntervalFromScaled (55501107765334209/100000000000000000:ℚ) (4225934742843,4231246347028), powerIntervalFromScaled (157988889191575673/200000000000000000:ℚ) (7082515689976,7086079492080)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083)⟩,⟨powerIntervalFromScaled (578901120832888151/1000000000000000000:ℚ) (4494682464856,4499927243520), powerIntervalFromScaled (87399972001484323/125000000000000000:ℚ) (5924578099975,5929102623478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1811324934161,1825642499066)⟩,⟨powerIntervalFromScaled (692798044534588151/1000000000000000000:ℚ) (5845389257132,5849968101394), powerIntervalFromScaled (99982782215246823/125000000000000000:ℚ) (7212981801438,7216419154603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1627190059291,1640862566351), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2101063877079,2116224099828)⟩,⟨powerIntervalFromScaled (663739884458388151/1000000000000000000:ℚ) (5490217413152,5495020348384), powerIntervalFromScaled (97177891721146823/125000000000000000:ℚ) (6918881832954,6922599272557)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359)⟩,⟨powerIntervalFromScaled (612967591404109201/1000000000000000000:ℚ) (4886849390872,4891954964556), powerIntervalFromScaled (673205226521164319/1000000000000000000:ℚ) (5605135640826,5609869633397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1811324934161,1825642499066), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2036809179165,2051799426794)⟩,⟨powerIntervalFromScaled (733405352860609201/1000000000000000000:ℚ) (6353358612102,6357562728096), powerIntervalFromScaled (786869848842964319/1000000000000000000:ℚ) (7042223505994,7045825654967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2101063877079,2116224099828), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2362616508025,2378377692904)⟩,⟨powerIntervalFromScaled (700747526249609201/1000000000000000000:ℚ) (5943774188768,5948285311362), powerIntervalFromScaled (757895954551164319/1000000000000000000:ℚ) (6666122458363,6670066085259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543)⟩,⟨powerIntervalFromScaled (305154768156449379/500000000000000000:ℚ) (4855878603102,4860996888994), powerIntervalFromScaled (133906614484331719/200000000000000000:ℚ) (5560462794661,5565223999618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2036809179165,2051799426794), powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257)⟩,⟨powerIntervalFromScaled (368668855670749379/500000000000000000:ℚ) (6403256699988,6407420733954), powerIntervalFromScaled (157956558804211719/200000000000000000:ℚ) (7080395451723,7083961280041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2362616508025,2378377692904), powerIntervalFromScaled (927505853/1713164800:ℚ) (2640784794318,2657038427732)⟩,⟨powerIntervalFromScaled (350426778196999379/500000000000000000:ℚ) (5945089954657,5949600155396), powerIntervalFromScaled (151440412227011719/200000000000000000:ℚ) (6657195618780,6661146981814)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812)⟩,⟨powerIntervalFromScaled (603779205137582913/1000000000000000000:ℚ) (4780054530360,4785202719619), powerIntervalFromScaled (662009059523079593/1000000000000000000:ℚ) (5469285171156,5474100288912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2276617762974,2292196878257), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756)⟩,⟨powerIntervalFromScaled (737445478743182913/1000000000000000000:ℚ) (6404625909483,6408788835586), powerIntervalFromScaled (788896921552479593/1000000000000000000:ℚ) (7068779853465,7072356765851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2640784794318,2657038427732), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2935714308959,2952342385045)⟩,⟨powerIntervalFromScaled (696906465114282913/1000000000000000000:ℚ) (5896171296774,5900715484844), powerIntervalFromScaled (752480218418079593/1000000000000000000:ℚ) (6596550434350,6600553890512)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812), powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832)⟩,⟨powerIntervalFromScaled (296698753047940517/500000000000000000:ℚ) (4660292526564,4665484364354), powerIntervalFromScaled (81332177417439613/125000000000000000:ℚ) (5332630030864,5337521791732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2530876183918,2546952248756), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659)⟩,⟨powerIntervalFromScaled (366873912056590517/500000000000000000:ℚ) (6357699351222,6361900003010), powerIntervalFromScaled (98029307959127113/125000000000000000:ℚ) (7007745090613,7011379786776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2935714308959,2952342385045), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3247544699450,3264420041077)⟩,⟨powerIntervalFromScaled (344461814935690517/500000000000000000:ℚ) (5797627194458,5802238047304), powerIntervalFromScaled (92968831396114613/125000000000000000:ℚ) (6484895590018,6488992825426)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4554232586319,4570769596344)⟩,⟨powerIntervalFromScaled (289593935231621109/500000000000000000:ℚ) (4497939936266,4503183758322), powerIntervalFromScaled (63550547352626269/100000000000000000:ℚ) (5151940291164,5156925532833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2799704831960,2816178098659), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432)⟩,⟨powerIntervalFromScaled (363133286577221109/500000000000000000:ℚ) (6263090316518,6267365488969), powerIntervalFromScaled (77582090225996269/100000000000000000:ℚ) (6898030696157,6901767310841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3247544699450,3264420041077), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3576410195016,3593396749822)⟩,⟨powerIntervalFromScaled (338462577557721109/500000000000000000:ℚ) (5650504847440,5655210672355), powerIntervalFromScaled (73103691551096269/100000000000000000:ℚ) (6323364945127,6327592879861)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4554232586319,4570769596344), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873)⟩,⟨powerIntervalFromScaled (112235323816807291/200000000000000000:ℚ) (4294790274195,4300087070175), powerIntervalFromScaled (616584135932330903/1000000000000000000:ℚ) (4929088106129,4934175881739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3083219425973,3099982569432), powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862)⟩,⟨powerIntervalFromScaled (143005311897027291/200000000000000000:ℚ) (6121794344689,6126176924168), powerIntervalFromScaled (763685451966930903/1000000000000000000:ℚ) (6740750856382,6744629129901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3576410195016,3593396749822), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3922440049655,3939393164066)⟩,⟨powerIntervalFromScaled (132186843552947291/200000000000000000:ℚ) (5456298997784,5461121614806), powerIntervalFromScaled (714366375062630903/1000000000000000000:ℚ) (6113527070902,6117915788691)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5700261635004,5715045581078)⟩,⟨powerIntervalFromScaled (99945107250168469/200000000000000000:ℚ) (3624560932353,3629929181772), powerIntervalFromScaled (7572215192011213/12500000000000000:ℚ) (4803213438930,4808352679524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3381531395690,3398469746862), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822)⟩,⟨powerIntervalFromScaled (133448215595288469/200000000000000000:ℚ) (5532637401864,5537415292501), powerIntervalFromScaled (9496379337374963/12500000000000000:ℚ) (6689482238878,6693405539458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3922440049655,3939393164066), powerIntervalFromScaled (12057576089/17131648000:ℚ) (4666487267137,4682906390334)⟩,⟨powerIntervalFromScaled (120587891065048469/200000000000000000:ℚ) (4770331580004,4775483477533), powerIntervalFromScaled (8820243519918713/12500000000000000:ℚ) (6004327078645,6008795338266)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5700261635004,5715045581078), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6541767604576,6554573579747)⟩,⟨powerIntervalFromScaled (88380527474646097/200000000000000000:ℚ) (3027791339342,3033071354508), powerIntervalFromScaled (136322641855552149/250000000000000000:ℚ) (4118096287539,4123427786211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4022973710662,4039890163822), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270)⟩,⟨powerIntervalFromScaled (124647955824186097/200000000000000000:ℚ) (5007121290844,5012174801272), powerIntervalFromScaled (178254839964102149/250000000000000000:ℚ) (6096669810430,6101070993945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/17131648000:ℚ) (4666487267137,4682906390334), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5480634599180,5495843947043)⟩,⟨powerIntervalFromScaled (109555120128726097/200000000000000000:ℚ) (4145581023862,4150907838783), powerIntervalFromScaled (162167001052227149/250000000000000000:ℚ) (5308793658571,5313698268922)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6541767604576,6554573579747), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (236756619771312769/500000000000000000:ℚ) (3349831219711,3355178227625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4724849259853,4741202162270), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (327602537007462769/500000000000000000:ℚ) (5387244922947,5392106658121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5480634599180,5495843947043), powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905)⟩,⟨powerIntervalFromScaled (381730885946527943/1000000000000000000:ℚ) (2444141925440,2449168859917), powerIntervalFromScaled (289813270041112769/500000000000000000:ℚ) (4502924661296,4508167012851)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517)⟩,⟨powerIntervalFromScaled (1031587477483/10000000000000:ℚ) (360409230204,362160065459), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905), powerIntervalFromScaled (927505853/856582400:ℚ) (11874699442666,11884149356347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90375262535631531/200000000000000000:ℚ) (3128285755197,3133591802618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (667297345975330903/1000000000000000000:ℚ) (5533319980533,5538097464293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10244168360013,10245312522517), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (355600869557511849/1000000000000000000:ℚ) (2203308086112,2208173713320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11874699442666,11884149356347), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17605733256075,17651897834199)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (581817177984130903/1000000000000000000:ℚ) (4527843618902,4533078498878)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242)⟩,⟨powerIntervalFromScaled (196155064909928563/500000000000000000:ℚ) (2543870749785,2548954134245), powerIntervalFromScaled (125742223768635673/200000000000000000:ℚ) (5071559021058,5076582898646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (649651937/513949440:ℚ) (16588317358754,16627231323105)⟩,⟨powerIntervalFromScaled (32854506038678563/500000000000000000:ℚ) (186306958319,187392254896), powerIntervalFromScaled (56889676305895673/200000000000000000:ℚ) (1589378355371,1593647117422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17605733256075,17651897834199), powerIntervalFromScaled (927505853/685265920:ℚ) (19228626079952,19286917796995)⟩,⟨powerIntervalFromScaled (153727861383528563/500000000000000000:ℚ) (1780921952148,1785408868253), powerIntervalFromScaled (110083405783695673/200000000000000000:ℚ) (4174858859023,4180180392409)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242), powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719)⟩,⟨powerIntervalFromScaled (46427051801284209/100000000000000000:ℚ) (3254606369227,3259938476044), powerIntervalFromScaled (718905785150959183/1000000000000000000:ℚ) (6170443967588,6174790096710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16588317358754,16627231323105), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448)⟩,⟨powerIntervalFromScaled (12254907016384209/100000000000000000:ℚ) (463693839635,465775230320), powerIntervalFromScaled (359181697423859183/1000000000000000000:ℚ) (2235842165819,2240731740204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19228626079952,19286917796995), powerIntervalFromScaled (12057576089/8565824000:ℚ) (20928604314858,21000284374346)⟩,⟨powerIntervalFromScaled (38657994228364209/100000000000000000:ℚ) (2489696495777,2494749938122), powerIntervalFromScaled (648777852113659183/1000000000000000000:ℚ) (5310108930348,5315012835735)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231)⟩,⟨powerIntervalFromScaled (290363936673934777/500000000000000000:ℚ) (4515447114469,4520685736414), powerIntervalFromScaled (14399170525119139/20000000000000000:ℚ) (6183667469958,6188003594675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18054869277042,18104322827448), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18813214381892,18868338828294)⟩,⟨powerIntervalFromScaled (111896582244384777/500000000000000000:ℚ) (1119051241903,1122631065251), powerIntervalFromScaled (7049342231245139/20000000000000000:ℚ) (2174960051612,2179804241595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (20928604314858,21000284374346), powerIntervalFromScaled (49157810209/34263296000:ℚ) (21807652752705,21886512124329)⟩,⟨powerIntervalFromScaled (255583334135184777/500000000000000000:ℚ) (3746603814284,3751971613853), powerIntervalFromScaled (13085688823315139/20000000000000000:ℚ) (5376174404716,5381042291620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345)⟩,⟨powerIntervalFromScaled (616212438051482113/1000000000000000000:ℚ) (4924741632623,4929831264131), powerIntervalFromScaled (380219052282823427/500000000000000000:ℚ) (6698859171723,6702774279590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18813214381892,18868338828294), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393)⟩,⟨powerIntervalFromScaled (251637160400682113/1000000000000000000:ℚ) (1328482049068,1332398451868), powerIntervalFromScaled (192577710335223427/500000000000000000:ℚ) (2476286192122,2481331958437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (21807652752705,21886512124329), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22706153321865,22792521801336)⟩,⟨powerIntervalFromScaled (551080997481982113/1000000000000000000:ℚ) (4182228596414,4187548753102), powerIntervalFromScaled (349733360032373427/500000000000000000:ℚ) (5927887491167,5932409710821)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527)⟩,⟨powerIntervalFromScaled (325399293297712461/500000000000000000:ℚ) (5334322723801,5339213566274), powerIntervalFromScaled (800049388158137637/1000000000000000000:ℚ) (7215450686722,7218885613678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19588340619528,19649408807393), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20380298255563,20447587045354)⟩,⟨powerIntervalFromScaled (139280287950662461/500000000000000000:ℚ) (1541480406611,1545689497688), powerIntervalFromScaled (416951846940837637/1000000000000000000:ℚ) (2780992037690,2786187123075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22706153321865,22792521801336), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23624164288567,23718376368688)⟩,⟨powerIntervalFromScaled (295170923067512461/500000000000000000:ℚ) (4625226435945,4630430209849), powerIntervalFromScaled (744030779274237637/1000000000000000000:ℚ) (6488469169982,6492563447067)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735)⟩,⟨powerIntervalFromScaled (711403976827863117/1000000000000000000:ℚ) (6076473488292,6080889517275), powerIntervalFromScaled (6350983381090621/8000000000000000:ℚ) (7134103575410,7137617793042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20380298255563,20447587045354), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20782604343082,20853108496911)⟩,⟨powerIntervalFromScaled (331481400577663117/1000000000000000000:ℚ) (1988151702409,1992840796656), powerIntervalFromScaled (3254873718031421/8000000000000000:ℚ) (2683065445167,2688218126640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23624164288567,23718376368688), powerIntervalFromScaled (102953149683/68526592000:ℚ) (24090504132404,24188764898752)⟩,⟨powerIntervalFromScaled (655868003878063117/1000000000000000000:ℚ) (5395221050109,5400078332509), powerIntervalFromScaled (5923398839504221/8000000000000000:ℚ) (6442516223247,6446648322417)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680)⟩,⟨powerIntervalFromScaled (145710687622612221/200000000000000000:ℚ) (6291962706054,6296215355953), powerIntervalFromScaled (812464303803321829/1000000000000000000:ℚ) (7379841177851,7383111807160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20782604343082,20853108496911), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702)⟩,⟨powerIntervalFromScaled (68956098524572221/200000000000000000:ℚ) (2105921010175,2110710721582), powerIntervalFromScaled (421528659905521829/1000000000000000000:ℚ) (2825764429991,2830977215805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102953149683/68526592000:ℚ) (24090504132404,24188764898752), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24561743019524,24664137829156)⟩,⟨powerIntervalFromScaled (135114094311012221/200000000000000000:ℚ) (5633969379642,5638685532382), powerIntervalFromScaled (761649743350921829/1000000000000000000:ℚ) (6714479982836,6718381400203)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404)⟩,⟨powerIntervalFromScaled (745472079481596977/1000000000000000000:ℚ) (6506865608654,6510944611232), powerIntervalFromScaled (166165704125619511/200000000000000000:ℚ) (7625145835035,7628161413361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21189136779608,21262926994702), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21599901634318,21677049095389)⟩,⟨powerIntervalFromScaled (357843426209796977/1000000000000000000:ℚ) (2223665470713,2228546163710), powerIntervalFromScaled (87193042505319511/200000000000000000:ℚ) (2968461293484,2973723665519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24561743019524,24664137829156), powerIntervalFromScaled (104808161389/68526592000:ℚ) (25037887985116,25144502765366)⟩,⟨powerIntervalFromScaled (695104050201396977/1000000000000000000:ℚ) (5873875474216,5878434956881), powerIntervalFromScaled (156542115904859511/200000000000000000:ℚ) (6987832755332,6991486135980)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959)⟩,⟨powerIntervalFromScaled (190539573042676307/250000000000000000:ℚ) (6721039776461,6724935428853), powerIntervalFromScaled (424481902591017951/500000000000000000:ℚ) (7869868879086,7872618553531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21599901634318,21677049095389), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22014904931042,22095481307226)⟩,⟨powerIntervalFromScaled (92667157780376307/250000000000000000:ℚ) (2341220072580,2346182519174), powerIntervalFromScaled (225083572604367951/500000000000000000:ℚ) (3110990613712,3116292520733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (25037887985116,25144502765366), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25518946011802,25629867256693)⟩,⟨powerIntervalFromScaled (178616816550326307/250000000000000000:ℚ) (6114790268782,6119178049721), powerIntervalFromScaled (401802870077717951/500000000000000000:ℚ) (7262421819039,7265810352817)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036)⟩,⟨powerIntervalFromScaled (15572210009987443/20000000000000000:ℚ) (6934346840427,6938049998980), powerIntervalFromScaled (43343421308991549/50000000000000000:ℚ) (8113865562792,8116339084319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22014904931042,22095481307226), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22434152648992,22518230090834)⟩,⟨powerIntervalFromScaled (7665091392371443/20000000000000000:ℚ) (2458427511624,2463462891040), powerIntervalFromScaled (23206638327981549/50000000000000000:ℚ) (3253193743688,3258525599152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25518946011802,25629867256693), powerIntervalFromScaled (21332634619/13705318400:ℚ) (26004924030487,26120238797197)⟩,⟨powerIntervalFromScaled (14673173553891443/20000000000000000:ℚ) (6356569351913,6360770905934), powerIntervalFromScaled (41216681859796549/50000000000000000:ℚ) (7538098847634,7541206266872)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579)⟩,⟨powerIntervalFromScaled (794827160577201519/1000000000000000000:ℚ) (7146652289623,7150154363538), powerIntervalFromScaled (442270343765343731/500000000000000000:ℚ) (8356994881377,8359182598717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22434152648992,22518230090834), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966)⟩,⟨powerIntervalFromScaled (395599735161401519/1000000000000000000:ℚ) (2575137557911,2580237455046), powerIntervalFromScaled (238930209884693731/500000000000000000:ℚ) (3394918312651,3400270991689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (26004924030487,26120238797197), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26495828921193,26615624826572)⟩,⟨powerIntervalFromScaled (752676873310901519/1000000000000000000:ℚ) (6599072672896,6603073978639), powerIntervalFromScaled (422446358214993731/500000000000000000:ℚ) (7814719648529,7817530225484)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380)⟩,⟨powerIntervalFromScaled (810806759084843977/1000000000000000000:ℚ) (7357825295776,7361118240559), powerIntervalFromScaled (14093420733929973/15625000000000000:ℚ) (8599119409430,8601012262811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22857650723484,22945301859966), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23285405046637,23376702982247)⟩,⟨powerIntervalFromScaled (407702651205643977/1000000000000000000:ℚ) (2691206507604,2696362910460), powerIntervalFromScaled (15354640039319321/31250000000000000:ℚ) (3536017788618,3541382624296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26495828921193,26615624826572), powerIntervalFromScaled (108518184801/68526592000:ℚ) (26991667513867,27116032731008)⟩,⟨powerIntervalFromScaled (771520470976543977/1000000000000000000:ℚ) (6842164278173,6845951815219), powerIntervalFromScaled (13520022752098723/15625000000000000:ℚ) (8092143926253,8094642470302)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669)⟩,⟨powerIntervalFromScaled (413273906061696059/500000000000000000:ℚ) (7567738552942,7570814863705), powerIntervalFromScaled (5744884467368243/6250000000000000:ℚ) (8840105151424,8841694666135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23285405046637,23376702982247), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904)⟩,⟨powerIntervalFromScaled (209780935032396059/500000000000000000:ℚ) (2806496705650,2811702001936), powerIntervalFromScaled (1576860498132559/3125000000000000:ℚ) (3676351092879,3681719871859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (26991667513867,27116032731008), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27492446589176,27621469844033)⟩,⟨powerIntervalFromScaled (395094058393896059/500000000000000000:ℚ) (7085712073452,7089272819172), powerIntervalFromScaled (5534364786345743/6250000000000000:ℚ) (8370235067850,8372406922474)⟩⟩])

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28063212531449,28197596748953)⟩,⟨powerIntervalFromScaled (857926674259204749/1000000000000000000:ℚ) (7991716419678,7994329544808), powerIntervalFromScaled (456053657589163263/500000000000000000:ℚ) (8740749786749,8742465538473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23717421468056,23812439779904), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23935029782154,24031936020455)⟩,⟨powerIntervalFromScaled (447053781968304749/1000000000000000000:ℚ) (3079564452530,3084858476726), powerIntervalFromScaled (247770621164263263/500000000000000000:ℚ) (3580247486071,3585614426199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27492446589176,27621469844033), powerIntervalFromScaled (219818887161/137053184000:ℚ) (27744690913492,27876076631295)⟩,⟨powerIntervalFromScaled (824556294080304749/1000000000000000000:ℚ) (7541077744155,7544182044544), powerIntervalFromScaled (439977651706263263/500000000000000000:ℚ) (8293692589727,8295955724756)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28063212531449,28197596748953), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684)⟩,⟨powerIntervalFromScaled (43287753908760249/50000000000000000:ℚ) (8098624693980,8101115781303), powerIntervalFromScaled (92039045505879097/100000000000000000:ℚ) (8857119937736,8858687670510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23935029782154,24031936020455), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24153705795494,24252518530470)⟩,⟨powerIntervalFromScaled (22646840162285249/50000000000000000:ℚ) (3139032149014,3144340698781), powerIntervalFromScaled (50184309583739097/100000000000000000:ℚ) (3647052426008,3652421037075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (219818887161/137053184000:ℚ) (27744690913492,27876076631295), powerIntervalFromScaled (6492540971/4030976000:ℚ) (27998172879277,28131943447331)⟩,⟨powerIntervalFromScaled (41695145818975249/50000000000000000:ℚ) (7666460236033,7669431717053), powerIntervalFromScaled (88978558752349097/100000000000000000:ℚ) (8429588413283,8431688784038)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28540578563050,28679488186640)⟩,⟨powerIntervalFromScaled (218380798055754751/250000000000000000:ℚ) (8205152946803,8207520385256), powerIntervalFromScaled (464306811849783191/500000000000000000:ℚ) (8973128162370,8974546120006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24153705795494,24252518530470), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24373450227612,24474188087772)⟩,⟨powerIntervalFromScaled (114689567193229751/250000000000000000:ℚ) (3198230695601,3203552072881), powerIntervalFromScaled (254041806906383191/500000000000000000:ℚ) (3713591015381,3718959516671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (27998172879277,28131943447331), powerIntervalFromScaled (221673898867/137053184000:ℚ) (28252893320596,28389071194381)⟩,⟨powerIntervalFromScaled (210801244287804751/250000000000000000:ℚ) (7791892609131,7794728228817), powerIntervalFromScaled (449785962236833191/500000000000000000:ℚ) (8565568911164,8567503222068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28540578563050,28679488186640), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233)⟩,⟨powerIntervalFromScaled (88123084013713411/100000000000000000:ℚ) (8311286374782,8313528619148), powerIntervalFromScaled (936776629842692647/1000000000000000000:ℚ) (9088759011681,9090025507607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24373450227612,24474188087772), powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475)⟩,⟨powerIntervalFromScaled (46451800659333411/100000000000000000:ℚ) (3257144824069,3262477380311), powerIntervalFromScaled (514262609566892647/1000000000000000000:ℚ) (3779847493827,3785214158112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (28252893320596,28389071194381), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28508853068572,28647460771546)⟩,⟨powerIntervalFromScaled (85246231589173411/100000000000000000:ℚ) (7917359586541,7920056364674), powerIntervalFromScaled (909314139973992647/1000000000000000000:ℚ) (8701618320508,8703383340661)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29022271427421,29165785300523)⟩,⟨powerIntervalFromScaled (35555113890763913/40000000000000000:ℚ) (8417010362638,8419125933097), powerIntervalFromScaled (47243964199043587/50000000000000000:ℚ) (9203997223189,9205110640013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24594263795511,24696945467475), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24816147213676,24920791442006)⟩,⟨powerIntervalFromScaled (18808633853415913/40000000000000000:ℚ) (3315759554312,3321101690115), powerIntervalFromScaled (26018994906458587/50000000000000000:ℚ) (3845806377995,3851169531160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28508853068572,28647460771546), powerIntervalFromScaled (223528910573/137053184000:ℚ) (28766052951416,28907113074810)⟩,⟨powerIntervalFromScaled (34466990945659913/40000000000000000:ℚ) (8042846085935,8045401103801), powerIntervalFromScaled (45950603070478587/50000000000000000:ℚ) (8837721069610,8839313632559)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29022271427421,29165785300523), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238)⟩,⟨powerIntervalFromScaled (112058005069940439/125000000000000000:ℚ) (8522310479816,8524297961492), powerIntervalFromScaled (952921398327103023/1000000000000000000:ℚ) (9318827717640,9319786506712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24816147213676,24920791442006), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25039101194099,25145726781123)⟩,⟨powerIntervalFromScaled (59481452398127939/125000000000000000:ℚ) (3374060186253,3379410350989), powerIntervalFromScaled (526435296215603023/1000000000000000000:ℚ) (3911452454128,3916810474797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (28766052951416,28907113074810), powerIntervalFromScaled (112228208213/68526592000:ℚ) (29024493794442,29168028997064)⟩,⟨powerIntervalFromScaled (108855274119877939/125000000000000000:ℚ) (8168337214841,8170747614990), powerIntervalFromScaled (928665517809703023/1000000000000000000:ℚ) (8973861773376,8975278776886)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29508296492127,29656493897785)⟩,⟨powerIntervalFromScaled (112998656063774227/125000000000000000:ℚ) (8627172477236,8629030519743), powerIntervalFromScaled (960902786783756849/1000000000000000000:ℚ) (9433235595847,9434038276820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25039101194099,25145726781123), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25263126446292,25371752251941)⟩,⟨powerIntervalFromScaled (60178144732261727/125000000000000000:ℚ) (3432032292195,3437388983629), powerIntervalFromScaled (532428622199356849/1000000000000000000:ℚ) (3976770771044,3982122090188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (29024493794442,29168028997064), powerIntervalFromScaled (225383922279/137053184000:ℚ) (29284176420096,29430209428128)⟩,⟨powerIntervalFromScaled (109995552236549227/125000000000000000:ℚ) (8293818266084,8296081252079), powerIntervalFromScaled (938274339818056849/1000000000000000000:ℚ) (9110025228971,9111263634787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29508296492127,29656493897785), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274)⟩,⟨powerIntervalFromScaled (182290660231391129/200000000000000000:ℚ) (8731582284177,8733309601164), powerIntervalFromScaled (968823264914639701/1000000000000000000:ℚ) (9547206135686,9547851296068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25263126446292,25371752251941), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946)⟩,⟨powerIntervalFromScaled (97387259314691129/200000000000000000:ℚ) (3489661709585,3495023473477), powerIntervalFromScaled (538359696081839701/1000000000000000000:ℚ) (4041746633479,4047089734018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (29284176420096,29430209428128), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29545101647969,29693655254775)⟩,⟨powerIntervalFromScaled (177808258790771129/200000000000000000:ℚ) (8419274713445,8421387549612), powerIntervalFromScaled (947838359664739701/1000000000000000000:ℚ) (9246196411650,9247253245264)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29998659090042,30151619748524)⟩,⟨powerIntervalFromScaled (918856030043140689/1000000000000000000:ℚ) (8835526005276,8837121373962), powerIntervalFromScaled (976682649914357179/1000000000000000000:ℚ) (9660724789151,9661211083857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25488223677310,25598868618946), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25714393591767,25827076644018)⟩,⟨powerIntervalFromScaled (492384871027140689/1000000000000000000:ℚ) (3546934534170,3552299963876), powerIntervalFromScaled (544228339463757179/1000000000000000000:ℚ) (4106365595766,4111699012162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29545101647969,29693655254775), powerIntervalFromScaled (45447786797/27410636800:ℚ) (29807270294829,29958367360757)⟩,⟨powerIntervalFromScaled (898072668093040689/1000000000000000000:ℚ) (8544692207477,8546652218650), powerIntervalFromScaled (957357411137657179/1000000000000000000:ℚ) (9382360470754,9383232821159)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29998659090042,30151619748524), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30245468621111,30400840937090)⟩,⟨powerIntervalFromScaled (926197268194288091/1000000000000000000:ℚ) (8938989917645,8940452178357), powerIntervalFromScaled (492240380291185337/500000000000000000:ℚ) (9773777179575,9774103330480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25714393591767,25827076644018), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25941636891856,26056377086451)⟩,⟨powerIntervalFromScaled (497770718366788091/1000000000000000000:ℚ) (3603837113509,3609204849561), powerIntervalFromScaled (275017187759235337/500000000000000000:ℚ) (4170613455854,4175935773691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (29807270294829,29958367360757), powerIntervalFromScaled (114083219919/68526592000:ℚ) (30070683174634,30224346626822)⟩,⟨powerIntervalFromScaled (907058388672988091/1000000000000000000:ℚ) (8670056571521,8671861142781), powerIntervalFromScaled (483415664777785337/500000000000000000:ℚ) (9518502725868,9519187745313)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30245468621111,30400840937090), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30493364519840,30651168586270)⟩,⟨powerIntervalFromScaled (933476850092530963/1000000000000000000:ℚ) (9041960468089,9043288523796), powerIntervalFromScaled (248054354323594357/250000000000000000:ℚ) (9886349098909,9886513894391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25941636891856,26056377086451), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26169954277367,26286770702969)⟩,⟨powerIntervalFromScaled (503093677167030963/1000000000000000000:ℚ) (3660356040825,3665724770515), powerIntervalFromScaled (138944407241069357/250000000000000000:ℚ) (4234476249600,4239786105164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (30070683174634,30224346626822), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30335341098556,30491593930741)⟩,⟨powerIntervalFromScaled (915998305444830963/1000000000000000000:ℚ) (8795353797853,8797000374273), powerIntervalFromScaled (244064987935369357/250000000000000000:ℚ) (9654608663133,9655103566876)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30493364519840,30651168586270), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125)⟩,⟨powerIntervalFromScaled (470347305826442527/500000000000000000:ℚ) (9144424270441,9145617086285), powerIntervalFromScaled (12498655524707117/12500000000000000:ℚ) (9998426505130,9998428799614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26169954277367,26286770702969), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748)⟩,⟨powerIntervalFromScaled (254176793702792527/500000000000000000:ℚ) (3716478149179,3721846606123), powerIntervalFromScaled (7018224075485867/12500000000000000:ℚ) (4297940245376,4303236325220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30335341098556,30491593930741), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30601244875004,30760110147327)⟩,⟨powerIntervalFromScaled (462446134762242527/500000000000000000:ℚ) (8920570044014,8922056130387), powerIntervalFromScaled (12320538949959617/12500000000000000:ℚ) (9790663931704,9790965997759)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30992418046469,31155146108494)⟩,⟨powerIntervalFromScaled (473925195099218709/500000000000000000:ℚ) (9246368102968,9247424705795), powerIntervalFromScaled (251876414519847973/250000000000000000:ℚ) (10109834233221,10109995519729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26399346445703,26518258247748), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26629814091900,26750840472433)⟩,⟨powerIntervalFromScaled (256775145219568709/500000000000000000:ℚ) (3772190505922,3777557469625), powerIntervalFromScaled (141768773618322973/250000000000000000:ℚ) (4360991938916,4366272979420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30601244875004,30760110147327), powerIntervalFromScaled (230948957397/137053184000:ℚ) (30868395309639,31029896148459)⟩,⟨powerIntervalFromScaled (466870066684618709/500000000000000000:ℚ) (9045691629265,9047014789842), powerIntervalFromScaled (248745165518972973/250000000000000000:ℚ) (9926654340343,9926760909226)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30992418046469,31155146108494), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31243576982285,31408797397006)⟩,⟨powerIntervalFromScaled (95494402443788831/100000000000000000:ℚ) (9347778905908,9348698383788), powerIntervalFromScaled (507528445276121617/500000000000000000:ℚ) (10220716542923,10221042425278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26629814091900,26750840472433), powerIntervalFromScaled (649651937/411159552:ℚ) (26861357908646,26984518126160)⟩,⟨powerIntervalFromScaled (51868362898098831/100000000000000000:ℚ) (3827480407451,3832844702858), powerIntervalFromScaled (286314481733821617/500000000000000000:ℚ) (4423618048425,4428882835354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (30868395309639,31029896148459), powerIntervalFromScaled (927505853/548212736:ℚ) (31136793205401,31300952803102)⟩,⟨powerIntervalFromScaled (94254175075488831/100000000000000000:ℚ) (9170705031187,9171862889406), powerIntervalFromScaled (502136215580921617/500000000000000000:ℚ) (10062474328618,10062565854151)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31243576982285,31408797397006), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041)⟩,⟨powerIntervalFromScaled (943719429690506231/1000000000000000000:ℚ) (9187473288562,9188608784973), powerIntervalFromScaled (209626604642704949/200000000000000000:ℚ) (10710873389811,10711947696126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26861357908646,26984518126160), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830)⟩,⟨powerIntervalFromScaled (505497522326606231/1000000000000000000:ℚ) (3685971017715,3691339777437), powerIntervalFromScaled (120341287718484949/200000000000000000:ℚ) (4756066590589,4761223876390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (31136793205401,31300952803102), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31677334578560,31846881534351)⟩,⟨powerIntervalFromScaled (933041052002106231/1000000000000000000:ℚ) (9035785556180,9037121708191), powerIntervalFromScaled (208175664308904949/200000000000000000:ℚ) (10602746546300,10603652878656)⟩⟩])

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32259109039029,32434502478699)⟩,⟨powerIntervalFromScaled (14957049322651223/15625000000000000:ℚ) (9380837093499,9381711523863), powerIntervalFromScaled (531573111819783809/500000000000000000:ℚ) (10935731533867,10937160249381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27327676812878,27455162704830), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27798308653536,27930197927299)⟩,⟨powerIntervalFromScaled (16096956018949321/31250000000000000:ℚ) (3788883100195,3794249382061), powerIntervalFromScaled (306357884249783809/500000000000000000:ℚ) (4883912561630,4889019353067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31677334578560,31846881534351), powerIntervalFromScaled (117793243331/68526592000:ℚ) (32222875364260,32397903235343)⟩,⟨powerIntervalFromScaled (29689636536705571/31250000000000000:ℚ) (9278038771006,9279052722724), powerIntervalFromScaled (529743149651983809/500000000000000000:ℚ) (10880779770083,10882121243794)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32259109039029,32434502478699), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (485265451951337231/500000000000000000:ℚ) (9571834651284,9572445511023), powerIntervalFromScaled (1077909026479302483/1000000000000000000:ℚ) (11158271013659,11160057143620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27798308653536,27930197927299), powerIntervalFromScaled (649651937/401523000:ℚ) (28273258889247,28409629698086)⟩,⟨powerIntervalFromScaled (262225432676687231/500000000000000000:ℚ) (3889900682347,3895260566495), powerIntervalFromScaled (623469520779802483/1000000000000000000:ℚ) (5009821784025,5014874076743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (32222875364260,32397903235343), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (483453768212887231/500000000000000000:ℚ) (9519600349136,9520283846678), powerIntervalFromScaled (1077909026479302483/1000000000000000000:ℚ) (11158271013659,11160057143620)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T7Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T7Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T7Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T7Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T7Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T7Pack4Fast.wy smallRowParametersB6T7Pack4Fast.wz smallRowParametersB6T7Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T8Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(5866737273129/8000000000000:ℚ),(4567673273129/8000000000000:ℚ),(48231/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (559686231/4282912000:ℚ) (120827523324,123311567630)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106582072298699511/200000000000000000:ℚ) (3982035857455,3987386567934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (747574441/6424368000:ℚ) (93937317676,95979816364)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106582072298699511/200000000000000000:ℚ) (3982035857455,3987386567934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (120827523324,123311567630), powerIntervalFromScaled (6508454567/25697472000:ℚ) (507907730523,514930893421)⟩,⟨powerIntervalFromScaled (94081393794512221/200000000000000000:ℚ) (3317731396192,3323073827831), powerIntervalFromScaled (14178609528009139/20000000000000000:ℚ) (6045589687553,6050028228645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (93937317676,95979816364), powerIntervalFromScaled (2978362567/12848736000:ℚ) (419087044191,425258559276)⟩,⟨powerIntervalFromScaled (95874840477412221/200000000000000000:ℚ) (3410663335063,3416017788195), powerIntervalFromScaled (14232389939305139/20000000000000000:ℚ) (6079166802107,6083580856994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943), powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770)⟩,⟨powerIntervalFromScaled (84137077027532221/200000000000000000:ℚ) (2817498151157,2822707747351), powerIntervalFromScaled (13589362035093139/20000000000000000:ℚ) (5681585806869,5686272028348)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (507907730523,514930893421), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1196245480243,1208008488143)⟩,⟨powerIntervalFromScaled (59829648547414209/100000000000000000:ℚ) (4716686715906,4721858552224), powerIntervalFromScaled (165262895233335673/200000000000000000:ℚ) (7564613302996,7567692901866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/12848736000:ℚ) (419087044191,425258559276), powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403)⟩,⟨powerIntervalFromScaled (61729533804814209/100000000000000000:ℚ) (4937407975829,4942492183364), powerIntervalFromScaled (167039308959975673/200000000000000000:ℚ) (7683865401506,7686818207760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770), powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000)⟩,⟨powerIntervalFromScaled (53068421128844209/100000000000000000:ℚ) (3957723989603,3963077425639), powerIntervalFromScaled (155391641601375673/200000000000000000:ℚ) (6912829326444,6916552341484)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1196245480243,1208008488143), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1660329146621,1674124557468)⟩,⟨powerIntervalFromScaled (707949838694388151/1000000000000000000:ℚ) (6033359367464,6037806760110), powerIntervalFromScaled (102564698959246823/125000000000000000:ℚ) (7487102430515,7490262975523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1007308673118,1018019962403), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410)⟩,⟨powerIntervalFromScaled (733455628100188151/1000000000000000000:ℚ) (6353995779675,6358199387437), powerIntervalFromScaled (104926409048309323/125000000000000000:ℚ) (7740659141298,7743550612276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000), powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178)⟩,⟨powerIntervalFromScaled (632365470823388151/1000000000000000000:ℚ) (5114742475795,5119745825881), powerIntervalFromScaled (94147418660046823/125000000000000000:ℚ) (6605518669421,6609514473036)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1660329146621,1674124557468), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1923320327156,1937987282892)⟩,⟨powerIntervalFromScaled (744786567250809201/1000000000000000000:ℚ) (6498113825998,6502200104618), powerIntervalFromScaled (801969427596964319/1000000000000000000:ℚ) (7240797959624,7244207906342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1406296464056,1419066663410), powerIntervalFromScaled (437175413/1007744000:ℚ) (1632875046189,1646568857391)⟩,⟨powerIntervalFromScaled (773928409800909201/1000000000000000000:ℚ) (6873427828572,6877186950372), powerIntervalFromScaled (827372695853464319/1000000000000000000:ℚ) (7578790136397,7581854804606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010)⟩,⟨powerIntervalFromScaled (665486513239009201/1000000000000000000:ℚ) (5511366416861,5516156925285), powerIntervalFromScaled (726591842568664319/1000000000000000000:ℚ) (6267194381192,6271466363980)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1923320327156,1937987282892), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2207269459186,2222690853064)⟩,⟨powerIntervalFromScaled (372144156930399379/500000000000000000:ℚ) (6491755075194,6495846629570), powerIntervalFromScaled (160226335844391719/200000000000000000:ℚ) (7229735021231,7233155886617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1632875046189,1646568857391), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527)⟩,⟨powerIntervalFromScaled (388662304757249379/500000000000000000:ℚ) (6917599082426,6921317704315), powerIntervalFromScaled (166035241463731719/200000000000000000:ℚ) (7616388995733,7619413878928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010), powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888)⟩,⟨powerIntervalFromScaled (330730607389199379/500000000000000000:ℚ) (5462664923256,5467483869700), powerIntervalFromScaled (144400206305991719/200000000000000000:ℚ) (6209348954927,6213665532351)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2207269459186,2222690853064), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2512403984574,2528448068552)⟩,⟨powerIntervalFromScaled (739295896763582913/1000000000000000000:ℚ) (6428150339001,6432294164339), powerIntervalFromScaled (795831751931279593/1000000000000000000:ℚ) (7159870715380,7163359962765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1877799213476,1892327896527), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366)⟩,⟨powerIntervalFromScaled (776487403982182913/1000000000000000000:ℚ) (6906702003860,6910430655391), powerIntervalFromScaled (828778776502279593/1000000000000000000:ℚ) (7597640208759,7600684964756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408)⟩,⟨powerIntervalFromScaled (653136048177982913/1000000000000000000:ℚ) (5362375199387,5367250707783), powerIntervalFromScaled (713134711684479593/1000000000000000000:ℚ) (6098112807432,6102512926525)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2512403984574,2528448068552), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2838940006569,2855460996577)⟩,⟨powerIntervalFromScaled (364909767160690517/500000000000000000:ℚ) (6307965631546,6312205714791), powerIntervalFromScaled (98260210450927113/125000000000000000:ℚ) (7031906426417,7035518340424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2141271048435,2156532996366), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836)⟩,⟨powerIntervalFromScaled (385714632297740517/500000000000000000:ℚ) (6840980984033,6844769592486), powerIntervalFromScaled (102899372152664613/125000000000000000:ℚ) (7522870693233,7525994029264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766)⟩,⟨powerIntervalFromScaled (320263228251240517/500000000000000000:ℚ) (5211597926627,5216553309911), powerIntervalFromScaled (87501367360452113/125000000000000000:ℚ) (5934636157920,5939153671115)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2838940006569,2855460996577), powerIntervalFromScaled (20229175753/34263296000:ℚ) (3187083466483,3203922090659)⟩,⟨powerIntervalFromScaled (357936310515871109/500000000000000000:ℚ) (6132394464235,6136769149506), powerIntervalFromScaled (77189738479906269/100000000000000000:ℚ) (6847054972786,6850838078420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2423482416795,2439363693836), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339)⟩,⟨powerIntervalFromScaled (381082871531871109/500000000000000000:ℚ) (6721135900925,6725031468770), powerIntervalFromScaled (81344314377646269/100000000000000000:ℚ) (7392852122495,7396109518805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4109265699609,4126141443508)⟩,⟨powerIntervalFromScaled (311825342873421109/500000000000000000:ℚ) (5011951608482,5017002939320), powerIntervalFromScaled (68265118861856269/100000000000000000:ℚ) (5720566775380,5725228060600)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (20229175753/34263296000:ℚ) (3187083466483,3203922090659), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3557031141540,3574015139528)⟩,⟨powerIntervalFromScaled (139494404043707291/200000000000000000:ℚ) (5903172705320,5907712065160), powerIntervalFromScaled (753299047915930903/1000000000000000000:ℚ) (6607054513147,6611049004454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2724616041910,2740990870339), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859)⟩,⟨powerIntervalFromScaled (149743154497087291/200000000000000000:ℚ) (6548327623302,6552371922540), powerIntervalFromScaled (799545790373230903/1000000000000000000:ℚ) (7208807132006,7212248584878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4109265699609,4126141443508), powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988)⟩,⟨powerIntervalFromScaled (120506024814507291/200000000000000000:ℚ) (4765594455104,4770748148878), powerIntervalFromScaled (661080824603330903/1000000000000000000:ℚ) (5458069717336,5462891314452)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3557031141540,3574015139528), powerIntervalFromScaled (19109803291/25697472000:ℚ) (5258523495864,5274121866524)⟩,⟨powerIntervalFromScaled (108763581541248469/200000000000000000:ℚ) (4101835838653,4107169982501), powerIntervalFromScaled (189903404192152149/250000000000000000:ℚ) (6688236212672,6692160600476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3044846413812,3061577616859), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4519977614550,4536548075959)⟩,⟨powerIntervalFromScaled (123515057352548469/200000000000000000:ℚ) (4940684123069,4945766919979), powerIntervalFromScaled (202708022385352149/250000000000000000:ℚ) (7358161583954,7361454188595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6297203772064,6310638945746)⟩,⟨powerIntervalFromScaled (88033239956808469/200000000000000000:ℚ) (3010401468045,3015676489131), powerIntervalFromScaled (166157904298402149/250000000000000000:ℚ) (5501011717988,5505808325470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (19109803291/25697472000:ℚ) (5258523495864,5274121866524), powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905)⟩,⟨powerIntervalFromScaled (381730885946527943/1000000000000000000:ℚ) (2444141925440,2449168859917), powerIntervalFromScaled (300918825206912769/500000000000000000:ℚ) (4757583960559,4762740676169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4519977614550,4536548075959), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (482424853669027943/1000000000000000000:ℚ) (3442463447619,3447821161111), powerIntervalFromScaled (337846119272612769/500000000000000000:ℚ) (5635455058166,5640170285860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6297203772064,6310638945746), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (248984811396912769/500000000000000000:ℚ) (3605944061209,3611311857374)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12563227230475,12576506419480)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90375262535631531/200000000000000000:ℚ) (3128285755197,3133591802618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874)⟩,⟨powerIntervalFromScaled (195886748063/5000000000000:ℚ) (87430385071,88036771674), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12563227230475,12576506419480), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19324308078704,19383335280247)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (754960922588930903/1000000000000000000:ℚ) (6628389565494,6632365773234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (498512344160730903/1000000000000000000:ℚ) (3611694962543,3617062913651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745), powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (844815839059830903/1000000000000000000:ℚ) (7813679406160,7816491126442)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19324308078704,19383335280247), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23294918987081,23386298452952)⟩,⟨powerIntervalFromScaled (39614814215884209/100000000000000000:ℚ) (2580361761173,2585464363131), powerIntervalFromScaled (192071018902835673/200000000000000000:ℚ) (9425370683973,9426184161482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16778601073211,16818849495965), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412)⟩,⟨powerIntervalFromScaled (14157744160954209/100000000000000000:ℚ) (572711303233,575104920265), powerIntervalFromScaled (130573229352035673/200000000000000000:ℚ) (5359133666048,5364010957287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272)⟩,⟨powerIntervalFromScaled (48530723066804209/100000000000000000:ℚ) (3472595129522,3477955536941), powerIntervalFromScaled (206928106909235673/200000000000000000:ℚ) (10510053376222,10510816994070)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23294918987081,23386298452952), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25430225439717,25540349242231)⟩,⟨powerIntervalFromScaled (699807620919582113/1000000000000000000:ℚ) (5932114598809,5936633871826), powerIntervalFromScaled (20393363059119139/20000000000000000:ℚ) (10288615688847,10289043231818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20245191725268,20311408975412), powerIntervalFromScaled (37104212519/25697472000:ℚ) (22110109084831,22191477248877)⟩,⟨powerIntervalFromScaled (394834894738282113/1000000000000000000:ℚ) (2567857176524,2572953278454), powerIntervalFromScaled (13695619072411139/20000000000000000:ℚ) (5746695522134,5751339875836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261)⟩,⟨powerIntervalFromScaled (773456472605682113/1000000000000000000:ℚ) (6867296863924,6871061574481), powerIntervalFromScaled (21689502207179139/20000000000000000:ℚ) (11257703711414,11259651643778)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25430225439717,25540349242231), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26535668529108,26655829978198)⟩,⟨powerIntervalFromScaled (431374528960112461/500000000000000000:ℚ) (8057519940854,8060058194771), powerIntervalFromScaled (1037776140225237637/1000000000000000000:ℚ) (10556616209720,10557451368957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (22110109084831,22191477248877), powerIntervalFromScaled (25230546241/17131648000:ℚ) (23075728625635,23165234348230)⟩,⟨powerIntervalFromScaled (265368711215812461/500000000000000000:ℚ) (3958304560601,3963657934083), powerIntervalFromScaled (688716577228437637/1000000000000000000:ℚ) (5795078234006,5799690779006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609)⟩,⟨powerIntervalFromScaled (463487748879212461/500000000000000000:ℚ) (8949980240685,8951428259341), powerIntervalFromScaled (1097414947166337637/1000000000000000000:ℚ) (11454468947667,11456740843161)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26535668529108,26655829978198), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27666411471550,27797062890515)⟩,⟨powerIntervalFromScaled (184017382245092221/200000000000000000:ℚ) (8852846848060,8854420055625), powerIntervalFromScaled (8810037232914621/8000000000000000:ℚ) (11513062720000,11515432046231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25230546241/17131648000:ℚ) (23075728625635,23165234348230), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757)⟩,⟨powerIntervalFromScaled (114818584175632221/200000000000000000:ℚ) (4440172809008,4445433082655), powerIntervalFromScaled (5901646908308221/8000000000000000:ℚ) (6407934540188,6412094787432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309)⟩,⟨powerIntervalFromScaled (195836050988252221/200000000000000000:ℚ) (9696888269221,9697323545229), powerIntervalFromScaled (9243499027949821/8000000000000000:ℚ) (12349853634481,12353660958627)⟩⟩])))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27666411471550,27797062890515), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28822532595453,28964132699169)⟩,⟨powerIntervalFromScaled (244329903711176307/250000000000000000:ℚ) (9669943509520,9670416817336), powerIntervalFromScaled (232934714580919511/200000000000000000:ℚ) (12494333065485,12498397232888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24063549390895,24161574984757), powerIntervalFromScaled (78658066093/51394944000:ℚ) (25073640425145,25180573788754)⟩,⟨powerIntervalFromScaled (154258351694801307/250000000000000000:ℚ) (4934343303601,4939428827836), powerIntervalFromScaled (157263536372619511/200000000000000000:ℚ) (7034995140507,7038604133383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828)⟩,⟨powerIntervalFromScaled (257749189632201307/250000000000000000:ℚ) (10456026003289,10456706989129), powerIntervalFromScaled (242622165594099511/200000000000000000:ℚ) (13260634182225,13266100821815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28822532595453,28964132699169), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30004108980120,30157122789074)⟩,⟨powerIntervalFromScaled (1034437729807501519/1000000000000000000:ℚ) (10507044021076,10507803025572), powerIntervalFromScaled (61401101819181549/50000000000000000:ℚ) (13499416274817,13505333351559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (25073640425145,25180573788754), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252)⟩,⟨powerIntervalFromScaled (659548512776701519/1000000000000000000:ℚ) (5439571417087,5444403627568), powerIntervalFromScaled (41727008920071549/50000000000000000:ℚ) (7675032737561,7677995027954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053)⟩,⟨powerIntervalFromScaled (1082414224022401519/1000000000000000000:ℚ) (11226464970394,11228361930402), powerIntervalFromScaled (63521150549076549/50000000000000000:ℚ) (14185701517333,14192947236838)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30004108980120,30157122789074), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31211216498580,31376115255604)⟩,⟨powerIntervalFromScaled (545716131706546059/500000000000000000:ℚ) (11363361631729,11365482904158), powerIntervalFromScaled (20176401696779973/15625000000000000:ℚ) (14527359384808,14535284817449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26106069667004,26222304209252), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27160903987254,27286838554471)⟩,⟨powerIntervalFromScaled (350814166050746059/500000000000000000:ℚ) (5954707219457,5959210669235), powerIntervalFromScaled (27573813702519321/31250000000000000:ℚ) (8326899133558,8329122794077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216)⟩,⟨powerIntervalFromScaled (566711170751946059/500000000000000000:ℚ) (12007624557076,12010833415166), powerIntervalFromScaled (20740034314923723/15625000000000000:ℚ) (15123997886287,15133138342149)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31211216498580,31376115255604), powerIntervalFromScaled (351349668731/205579776000:ℚ) (31824367823496,31995387692966)⟩,⟨powerIntervalFromScaled (59027773744415249/50000000000000000:ℚ) (12744005158829,12748518917928), powerIntervalFromScaled (645943204789813263/500000000000000000:ℚ) (14537167047230,14545112166730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27160903987254,27286838554471), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27696743665829,27827679492710)⟩,⟨powerIntervalFromScaled (38776211187785249/50000000000000000:ℚ) (6894171964211,6897912117392), powerIntervalFromScaled (437557794777013263/500000000000000000:ℚ) (8227044681635,8229386459632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428)⟩,⟨powerIntervalFromScaled (60813604005300249/50000000000000000:ℚ) (13311144842607,13316706244333), powerIntervalFromScaled (662342323862913263/500000000000000000:ℚ) (15079451543985,15088500076511)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (31824367823496,31995387692966), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32443929858181,32621190947755)⟩,⟨powerIntervalFromScaled (120960976618173411/100000000000000000:ℚ) (13204764773492,13210126925437), powerIntervalFromScaled (661391949905533191/500000000000000000:ℚ) (15047853991127,15056837437430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27696743665829,27827679492710), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176)⟩,⟨powerIntervalFromScaled (79684735041503411/100000000000000000:ℚ) (7173241827714,7176718064236), powerIntervalFromScaled (449044804026583191/500000000000000000:ℚ) (8544928001372,8546887722684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428), powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210)⟩,⟨powerIntervalFromScaled (124208159266883411/100000000000000000:ℚ) (13725787798766,13732137610157), powerIntervalFromScaled (676117163078283191/500000000000000000:ℚ) (15539769145394,15549776748651)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32443929858181,32621190947755), powerIntervalFromScaled (119216781031/68526592000:ℚ) (33069911765237,33253534938071)⟩,⟨powerIntervalFromScaled (154828735454440439/125000000000000000:ℚ) (13670102244303,13676345096358), powerIntervalFromScaled (67682712386783587/50000000000000000:ℚ) (15563612180521,15573670009446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28238209224933,28374248030176), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28785308738853,28926552901302)⟩,⟨powerIntervalFromScaled (102257227538840439/125000000000000000:ℚ) (7454288949199,7457483410478), powerIntervalFromScaled (46047802202938587/50000000000000000:ℚ) (8865083666711,8866641188142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766)⟩,⟨powerIntervalFromScaled (158473086893377939/125000000000000000:ℚ) (14142686427132,14149847417562), powerIntervalFromScaled (68984156655258587/50000000000000000:ℚ) (16002719920904,16013712210367)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (33069911765237,33253534938071), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33702322639121,33892429509125)⟩,⟨powerIntervalFromScaled (253522965693591129/200000000000000000:ℚ) (14139918333833,14147073878355), powerIntervalFromScaled (1384496347917756849/1000000000000000000:ℚ) (16084340179064,16095508121985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28785308738853,28926552901302), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29338050221578,29484602776066)⟩,⟨powerIntervalFromScaled (167830905165911129/200000000000000000:ℚ) (7737195679875,7740090908697), powerIntervalFromScaled (943713674611856849/1000000000000000000:ℚ) (9187391321914,9188526927742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428)⟩,⟨powerIntervalFromScaled (258676046928111129/200000000000000000:ℚ) (14561729424128,14569723890012), powerIntervalFromScaled (1407029797948056849/1000000000000000000:ℚ) (16468188416829,16480190511309)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33702322639121,33892429509125), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34341171507245,34537884434411)⟩,⟨powerIntervalFromScaled (1296563623102188091/1000000000000000000:ℚ) (14614116242272,14622216156911), powerIntervalFromScaled (1415309118503057179/1000000000000000000:ℚ) (16609938905169,16622252368968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29338050221578,29484602776066), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29896441627776,30048406261029)⟩,⟨powerIntervalFromScaled (860136381347888091/1000000000000000000:ℚ) (8021847636428,8024426575842), powerIntervalFromScaled (966361301164857179/1000000000000000000:ℚ) (9511733695453,9512428096374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520)⟩,⟨powerIntervalFromScaled (1318867080951888091/1000000000000000000:ℚ) (14982807762737,14991657529467), powerIntervalFromScaled (1434273075213957179/1000000000000000000:ℚ) (16936061411488,16949097934771)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34341171507245,34537884434411), powerIntervalFromScaled (30591779553/17131648000:ℚ) (34986467331046,35189909416843)⟩,⟨powerIntervalFromScaled (662737655196692527/500000000000000000:ℚ) (15092601476422,15101677124403), powerIntervalFromScaled (361522875087919357/250000000000000000:ℚ) (17140311509888,17153805576999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29896441627776,30048406261029), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351)⟩,⟨powerIntervalFromScaled (440501161223242527/500000000000000000:ℚ) (8308133507820,8310379499858), powerIntervalFromScaled (247224437175619357/250000000000000000:ℚ) (9837996427112,9838230759036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190)⟩,⟨powerIntervalFromScaled (672122062892192527/500000000000000000:ℚ) (15405814591468,15415541015417), powerIntervalFromScaled (365352935921594357/250000000000000000:ℚ) (17406227819217,17420322901770)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (34986467331046,35189909416843), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35638219007041,35848514089873)⟩,⟨powerIntervalFromScaled (135434895289558831/100000000000000000:ℚ) (15575281728950,15585364159423), powerIntervalFromScaled (369210614054322973/250000000000000000:ℚ) (17675363264093,17690072692602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30460490853748,30617971900351), powerIntervalFromScaled (57877160907/34263296000:ℚ) (31030205738355,31193308176779)⟩,⟨powerIntervalFromScaled (90175130516578831/100000000000000000:ℚ) (8595944879599,8597841663847), powerIntervalFromScaled (252830466226972973/250000000000000000:ℚ) (10165823732759,10166067910059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190), powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228)⟩,⟨powerIntervalFromScaled (136951028198008831/100000000000000000:ℚ) (15830645140449,15841269111019), powerIntervalFromScaled (372111151388197973/250000000000000000:ℚ) (17878578601007,17893755881739)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35638219007041,35848514089873), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36296435367840,36513708018580)⟩,⟨powerIntervalFromScaled (1383183632166106231/1000000000000000000:ℚ) (16062066766891,16073186715340), powerIntervalFromScaled (301512193993484949/200000000000000000:ℚ) (18215001453995,18230960677815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (31030205738355,31193308176779), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613)⟩,⟨powerIntervalFromScaled (922382305297506231/1000000000000000000:ℚ) (8885176073691,8886707785722), powerIntervalFromScaled (206726503874144949/200000000000000000:ℚ) (10495098441878,10495839146196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870)⟩,⟨powerIntervalFromScaled (1394664482796206231/1000000000000000000:ℚ) (16257196634018,16268738575735), powerIntervalFromScaled (303074097119284949/200000000000000000:ℚ) (18353006681146,18369289309224)⟩⟩])

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36296435367840,36513708018580), powerIntervalFromScaled (7383379729/4030976000:ℚ) (36961125183148,37185500700725)⟩,⟨powerIntervalFromScaled (44124326503205571/31250000000000000:ℚ) (16552868328457,16565056217166), powerIntervalFromScaled (769123022921083809/500000000000000000:ℚ) (18759135284242,18776378413336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31605594063931,31774423512613), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32186663557164,32361326270645)⟩,⟨powerIntervalFromScaled (14732723714244973/15625000000000000:ℚ) (9175724001965,9176875171666), powerIntervalFromScaled (527914301417083809/500000000000000000:ℚ) (10825948785164,10827203613439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575)⟩,⟨powerIntervalFromScaled (22182901268994973/15625000000000000:ℚ) (16685368209205,16697848083864), powerIntervalFromScaled (771094115213583809/500000000000000000:ℚ) (18829406869344,18846817506056)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (36961125183148,37185500700725), powerIntervalFromScaled (756255069539/411159552000:ℚ) (37295900359816,37523874524235)⟩,⟨powerIntervalFromScaled (1459676094412727841/1000000000000000000:ℚ) (17376037014970,17390063560296), powerIntervalFromScaled (1534894003394702483/1000000000000000000:ℚ) (18699448546239,18716549701610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32186663557164,32361326270645), powerIntervalFromScaled (354679033867/205579776000:ℚ) (32479331141239,32656950530313)⟩,⟨powerIntervalFromScaled (982229931814327841/1000000000000000000:ℚ) (9741103278569,9741475910158), powerIntervalFromScaled (1048201604002502483/1000000000000000000:ℚ) (10711897194311,10712973098753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575), powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164)⟩,⟨powerIntervalFromScaled (1463576425390127841/1000000000000000000:ℚ) (17443904601339,17458085322806), powerIntervalFromScaled (1536874462087602483/1000000000000000000:ℚ) (18734705500667,18751890486254)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (37295900359816,37523874524235), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (737105017990687231/500000000000000000:ℚ) (17629357688685,17643961674291), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (32479331141239,32656950530313), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (496276557061837231/500000000000000000:ℚ) (9891242870275,9891400608759), powerIntervalFromScaled (1059053009145756127/1000000000000000000:ℚ) (10874279938570,10875611119912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (738084694518887231/500000000000000000:ℚ) (17663596785485,17678279229005), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T8Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T8Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (4253796047/12848736000:ℚ) (908276920283,918373019198)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (908276920283,918373019198), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1678389816373,1692250917341)⟩,⟨powerIntervalFromScaled (70534993316112221/200000000000000000:ℚ) (2176836712510,2181682338244), powerIntervalFromScaled (12603710734091139/20000000000000000:ℚ) (5088968262766,5093983928998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (825213728828,834755378432), powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117)⟩,⟨powerIntervalFromScaled (74006536300592221/200000000000000000:ℚ) (2335345992261,2340304561853), powerIntervalFromScaled (12769837117001139/20000000000000000:ℚ) (5187397294541,5192364910778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943), powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770)⟩,⟨powerIntervalFromScaled (84137077027532221/200000000000000000:ℚ) (2817498151157,2822707747351), powerIntervalFromScaled (13589362035093139/20000000000000000:ℚ) (5681585806869,5686272028348)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1678389816373,1692250917341), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2159774005325,2175081590336)⟩,⟨powerIntervalFromScaled (50158917525484209/100000000000000000:ℚ) (3644353105738,3649721684108), powerIntervalFromScaled (636290433041759183/1000000000000000000:ℚ) (5161252575839,5166233222777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1505479947568,1518673768117), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1928927979369,1943611621701)⟩,⟨powerIntervalFromScaled (52473617211834209/100000000000000000:ℚ) (3892996916443,3898356543562), powerIntervalFromScaled (653581419922259183/1000000000000000000:ℚ) (5367725498642,5372598058130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1399305871152,1412045017505)⟩,⟨powerIntervalFromScaled (57789283253794209/100000000000000000:ℚ) (4483234257305,4488482370596), powerIntervalFromScaled (703982373466959183/1000000000000000000:ℚ) (5983958014638,5988440792484)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2159774005325,2175081590336), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2707147856455,2723498425204)⟩,⟨powerIntervalFromScaled (264956277319578563/500000000000000000:ℚ) (3949307702774,3954662031669), powerIntervalFromScaled (132225569737295673/200000000000000000:ℚ) (5458637713415,5463458983197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1928927979369,1943611621701), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (279867308155078563/500000000000000000:ℚ) (4278654741833,4283955153306), powerIntervalFromScaled (136842490256415673/200000000000000000:ℚ) (5739717238443,5744366131075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1399305871152,1412045017505), powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000)⟩,⟨powerIntervalFromScaled (306924637079778563/500000000000000000:ℚ) (4897136223189,4902237511170), powerIntervalFromScaled (147434932420755673/200000000000000000:ℚ) (6401185298242,6405351007422)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2707147856455,2723498425204), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3005953493735,3022650047397)⟩,⟨powerIntervalFromScaled (573097289701488151/1000000000000000000:ℚ) (4428911858155,4434175211653), powerIntervalFromScaled (319568941379995103/500000000000000000:ℚ) (5195077622698,5200041374466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2671381372478,2687680642455)⟩,⟨powerIntervalFromScaled (606594230195688151/1000000000000000000:ℚ) (4812693644568,4817829174985), powerIntervalFromScaled (334455152359545103/500000000000000000:ℚ) (5552897866941,5557663628386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000), powerIntervalFromScaled (296642737/604646400:ℚ) (2132499697830,2147739753764)⟩,⟨powerIntervalFromScaled (660588319064788151/1000000000000000000:ℚ) (5452121948834,5456946968453), powerIntervalFromScaled (361444938993795103/500000000000000000:ℚ) (6220535398704,6224843413209)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3005953493735,3022650047397), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3321691351048,3338604645245)⟩,⟨powerIntervalFromScaled (143583853214525783/250000000000000000:ℚ) (4442916851616,4448176368459), powerIntervalFromScaled (79943348790596823/125000000000000000:ℚ) (5199940801793,5204902098023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2671381372478,2687680642455), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083)⟩,⟨powerIntervalFromScaled (152933675943575783/250000000000000000:ℚ) (4872476439859,4877587948726), powerIntervalFromScaled (84125500306309323/125000000000000000:ℚ) (5602684761899,5607420260910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2132499697830,2147739753764), powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178)⟩,⟨powerIntervalFromScaled (166299763441200783/250000000000000000:ℚ) (5507883953506,5512676516316), powerIntervalFromScaled (90861521239409323/125000000000000000:ℚ) (6270984496352,6275253529998)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3321691351048,3338604645245), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3485951634887,3502922068725)⟩,⟨powerIntervalFromScaled (588293088667509201/1000000000000000000:ℚ) (4601762327104,4606973871677), powerIntervalFromScaled (622204906140408349/1000000000000000000:ℚ) (4994962614014,5000021580736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2947971157379,2964611736083), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3091788671202,3108558645576)⟩,⟨powerIntervalFromScaled (627729430982409201/1000000000000000000:ℚ) (5059978181346,5065007473000), powerIntervalFromScaled (659576925507308349/1000000000000000000:ℚ) (5439914239000,5444746253621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2561990231708,2578118759503)⟩,⟨powerIntervalFromScaled (680773419589709201/1000000000000000000:ℚ) (5697560889755,5702236938904), powerIntervalFromScaled (712963541554808349/1000000000000000000:ℚ) (6095971588585,6100373286963)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3485951634887,3502922068725), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3654494475861,3671486455876)⟩,⟨powerIntervalFromScaled (585723125513008079/1000000000000000000:ℚ) (4572382385460,4577603413831), powerIntervalFromScaled (619407178770364319/1000000000000000000:ℚ) (4962139113288,4967212594053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3091788671202,3108558645576), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359)⟩,⟨powerIntervalFromScaled (627254066964708079/1000000000000000000:ℚ) (5054373387502,5059405285540), powerIntervalFromScaled (658823475138864319/1000000000000000000:ℚ) (5430825582239,5435662778723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2561990231708,2578118759503), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010)⟩,⟨powerIntervalFromScaled (679772988799608079/1000000000000000000:ℚ) (5685315884780,5689999736937), powerIntervalFromScaled (711803319088264319/1000000000000000000:ℚ) (6081464290348,6085876659890)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3654494475861,3671486455876), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3827335745543,3844312618894)⟩,⟨powerIntervalFromScaled (291063068638899379/500000000000000000:ℚ) (4531361594726,4536595403759), powerIntervalFromScaled (12311629122603881/20000000000000000:ℚ) (4917365983185,4922458751220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3239306395159,3256177041359), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3390537865877,3407479563539)⟩,⟨powerIntervalFromScaled (312904721406649379/500000000000000000:ℚ) (5037352572600,5042392330215), powerIntervalFromScaled (13142005284007881/20000000000000000:ℚ) (5410057068755,5414906023064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2872036305711,2888595605359)⟩,⟨powerIntervalFromScaled (338848919315649379/500000000000000000:ℚ) (5659943202070,5664643100290), powerIntervalFromScaled (14191364466173881/20000000000000000:ℚ) (6053547746062,6057980508233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3827335745543,3844312618894), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4004491034411,4021415104513)⟩,⟨powerIntervalFromScaled (577504287264991451/1000000000000000000:ℚ) (4478825141762,4484074527975), powerIntervalFromScaled (122146027476651719/200000000000000000:ℚ) (4860775158111,4865891453290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3390537865877,3407479563539), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543)⟩,⟨powerIntervalFromScaled (623397934861991451/1000000000000000000:ℚ) (5008980279539,5014032951938), powerIntervalFromScaled (130881985069971719/200000000000000000:ℚ) (5377682915289,5382549965888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2872036305711,2888595605359), powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888)⟩,⟨powerIntervalFromScaled (674549613327491451/1000000000000000000:ℚ) (5621518770278,5626242652828), powerIntervalFromScaled (141252016273291719/200000000000000000:ℚ) (6012303445757,6016765992699)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4004491034411,4021415104513), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4371804690016,4388505963794)⟩,⟨powerIntervalFromScaled (553290107239382913/1000000000000000000:ℚ) (4206778256258,4212093690554), powerIntervalFromScaled (616109594408779593/1000000000000000000:ℚ) (4923539238087,4928629382018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3545496383268,3562478628543), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812)⟩,⟨powerIntervalFromScaled (603779205137582913/1000000000000000000:ℚ) (4780054530360,4785202719619), powerIntervalFromScaled (662009059523079593/1000000000000000000:ℚ) (5469285171156,5474100288912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408)⟩,⟨powerIntervalFromScaled (653136048177982913/1000000000000000000:ℚ) (5362375199387,5367250707783), powerIntervalFromScaled (713134711684479593/1000000000000000000:ℚ) (6098112807432,6102512926525)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4371804690016,4388505963794), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4756554937865,4772870471605)⟩,⟨powerIntervalFromScaled (269039293409290517/500000000000000000:ℚ) (4038659520433,4044003046111), powerIntervalFromScaled (75017701632902113/125000000000000000:ℚ) (4737982325039,4743146352076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3866646627253,3883614984812), powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832)⟩,⟨powerIntervalFromScaled (296698753047940517/500000000000000000:ℚ) (4660292526564,4665484364354), powerIntervalFromScaled (81332177417439613/125000000000000000:ℚ) (5332630030864,5337521791732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766)⟩,⟨powerIntervalFromScaled (320263228251240517/500000000000000000:ℚ) (5211597926627,5216553309911), powerIntervalFromScaled (87501367360452113/125000000000000000:ℚ) (5934636157920,5939153671115)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4756554937865,4772870471605), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5578824105430,5593848176017)⟩,⟨powerIntervalFromScaled (238440006247971109/500000000000000000:ℚ) (3384733295983,3390084770710), powerIntervalFromScaled (596351900777730903/1000000000000000000:ℚ) (4694276104012,4699456007113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4202859119297,4219681278832), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873)⟩,⟨powerIntervalFromScaled (271283957505171109/500000000000000000:ℚ) (4088049963381,4093386276246), powerIntervalFromScaled (651721482634530903/1000000000000000000:ℚ) (5345393072549,5350277889357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766), powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988)⟩,⟨powerIntervalFromScaled (291960709999421109/500000000000000000:ℚ) (4551820743483,4557048245518), powerIntervalFromScaled (698867197726830903/1000000000000000000:ℚ) (5920455838416,5924983227883)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5578824105430,5593848176017), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (284903794728612769/500000000000000000:ℚ) (4391768574721,4397041790347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (317801864401062769/500000000000000000:ℚ) (5153105640891,5158090308913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (338502443135612769/500000000000000000:ℚ) (5651478535469,5656183750031)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14754448996483,14781041840807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3504141840807/10000000000000:ℚ) (2156452324882,2161282228517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14754448996483,14781041840807), powerIntervalFromScaled (15788353/12092928:ℚ) (17788510285954,17836006947757)⟩,⟨powerIntervalFromScaled (212205603267082913/1000000000000000000:ℚ) (1035309507855,1038739259882), powerIntervalFromScaled (600228089339930903/1000000000000000000:ℚ) (4738981138747,4744144796081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15552437200816,15584268147497)⟩,⟨powerIntervalFromScaled (28292401877482913/1000000000000000000:ℚ) (54306309427,54720947121), powerIntervalFromScaled (375054209313930903/1000000000000000000:ℚ) (2381855226151,2386843906600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16752119673600,16792181777225)⟩,⟨powerIntervalFromScaled (100280874387882913/1000000000000000000:ℚ) (345795303018,347496120941), powerIntervalFromScaled (495845572286730903/1000000000000000000:ℚ) (3583464648659,3588831710651)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17788510285954,17836006947757), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21129122142500,21202424943242)⟩,⟨powerIntervalFromScaled (398833323036588151/1000000000000000000:ℚ) (2605989477973,2611105125687), powerIntervalFromScaled (171665241252351719/200000000000000000:ℚ) (7997161717125,7999768676463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15552437200816,15584268147497), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (175226014522788151/1000000000000000000:ℚ) (782370996097,785283552937), powerIntervalFromScaled (117750732669731719/200000000000000000:ℚ) (4607033927930,4612243741853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16752119673600,16792181777225), powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956)⟩,⟨powerIntervalFromScaled (295194261801188151/1000000000000000000:ℚ) (1677982779737,1682356414535), powerIntervalFromScaled (153254431286631719/200000000000000000:ℚ) (6774179139781,6778027748384)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21129122142500,21202424943242), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22915624696488,23003767913186)⟩,⟨powerIntervalFromScaled (329897305704778563/500000000000000000:ℚ) (5442541017244,5447371530093), powerIntervalFromScaled (184420408107515673/200000000000000000:ℚ) (8881226717070,8882763507419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242)⟩,⟨powerIntervalFromScaled (196155064909928563/500000000000000000:ℚ) (2543870749785,2548954134245), powerIntervalFromScaled (125742223768635673/200000000000000000:ℚ) (5071559021058,5076582898646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956), powerIntervalFromScaled (296642737/205579776:ℚ) (22079396318855,22160508843426)⟩,⟨powerIntervalFromScaled (284236146769578563/500000000000000000:ℚ) (4376720313514,4381997394544), powerIntervalFromScaled (167555226712315673/200000000000000000:ℚ) (7718609823056,7721525178868)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22915624696488,23003767913186), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23838132456395,23934196886726)⟩,⟨powerIntervalFromScaled (199532887169595279/250000000000000000:ℚ) (7190160554920,7193620276514), powerIntervalFromScaled (942169103351659183/1000000000000000000:ℚ) (9165401149744,9166566071821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20005531837244,20069858696242), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20806420709303,20877116357875)⟩,⟨powerIntervalFromScaled (126780565688495279/250000000000000000:ℚ) (3703315966377,3708684598921), powerIntervalFromScaled (636461050466559183/1000000000000000000:ℚ) (5163277381694,5168257026339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22079396318855,22160508843426), powerIntervalFromScaled (296642737/201548800:ℚ) (23044302419761,23133540290888)⟩,⟨powerIntervalFromScaled (178627177728770279/250000000000000000:ℚ) (6115309197298,6119696593265), powerIntervalFromScaled (862103443767859183/1000000000000000000:ℚ) (8048700358449,8051248692852)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23838132456395,23934196886726), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24780221054476,24884546885456)⟩,⟨powerIntervalFromScaled (84753057992794209/100000000000000000:ℚ) (7850439617140,7853210812181), powerIntervalFromScaled (249231350713857789/250000000000000000:ℚ) (9955051813128,9955117214702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20806420709303,20877116357875), powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719)⟩,⟨powerIntervalFromScaled (54435940521874209/100000000000000000:ℚ) (4107812444851,4113145627356), powerIntervalFromScaled (169656771195432789/250000000000000000:ℚ) (5671300574444,5675993310542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (23044302419761,23133540290888), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272)⟩,⟨powerIntervalFromScaled (76814757626454209/100000000000000000:ℚ) (6798448109294,6802275030481), powerIntervalFromScaled (230346499909257789/250000000000000000:ℚ) (8871139135680,8872688885625)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24780221054476,24884546885456), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25741946791793,25854878773962)⟩,⟨powerIntervalFromScaled (448164171116084777/500000000000000000:ℚ) (8520423283473,8522413077513), powerIntervalFromScaled (21022422122581139/20000000000000000:ℚ) (10755509433520,10756653548004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21624216365633,21701563704719), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231)⟩,⟨powerIntervalFromScaled (290363936673934777/500000000000000000:ℚ) (4515447114469,4520685736414), powerIntervalFromScaled (14399170525119139/20000000000000000:ℚ) (6183667469958,6188003594675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25040780652184,25147421199592)⟩,⟨powerIntervalFromScaled (410723493589384777/500000000000000000:ℚ) (7499512482769,7502660146000), powerIntervalFromScaled (19607506973841139/20000000000000000:ℚ) (9714207464364,9714618237208)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25741946791793,25854878773962), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26230190952701,26347556702384)⟩,⟨powerIntervalFromScaled (968829308260585147/1000000000000000000:ℚ) (9547293260759,9547938299963), powerIntervalFromScaled (527485105084773427/500000000000000000:ℚ) (10813093648554,10814328221494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22458967158400,22543252975231), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22882715645328,22970579447486)⟩,⟨powerIntervalFromScaled (640531344921285147/1000000000000000000:ℚ) (5211656115016,5216611468689), powerIntervalFromScaled (358636242339873427/500000000000000000:ℚ) (6149945787660,6154307343281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25040780652184,25147421199592), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25553839034274,25665074301305)⟩,⟨powerIntervalFromScaled (898712694299685147/1000000000000000000:ℚ) (8553602411793,8555551463134), powerIntervalFromScaled (493360985030823427/500000000000000000:ℚ) (9806345824727,9806625486385)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26230190952701,26347556702384), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26723365134453,26845252524866)⟩,⟨powerIntervalFromScaled (993334817481582113/1000000000000000000:ℚ) (9902641471890,9902782759502), powerIntervalFromScaled (1081055742901670927/1000000000000000000:ℚ) (11205888208407,11207751662687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22882715645328,22970579447486), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345)⟩,⟨powerIntervalFromScaled (658587286744282113/1000000000000000000:ℚ) (5427977499308,5432816315056), powerIntervalFromScaled (736754055049570927/1000000000000000000:ℚ) (6395842823051,6400012848366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25553839034274,25665074301305), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261)⟩,⟨powerIntervalFromScaled (925699625638882113/1000000000000000000:ℚ) (8931964344315,8933435698963), powerIntervalFromScaled (1015372372041170927/1000000000000000000:ℚ) (10225357370881,10225690180666)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26723365134453,26845252524866), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27221476144225,27347973603265)⟩,⟨powerIntervalFromScaled (25442091102095847/25000000000000000:ℚ) (10259377141203,10259760826752), powerIntervalFromScaled (1106990502731937637/1000000000000000000:ℚ) (11600766987191,11603282964083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23310720726469,23402235646345), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23742988248944,23838227891384)⟩,⟨powerIntervalFromScaled (16910480082135847/25000000000000000:ℚ) (5644327330500,5649037022069), powerIntervalFromScaled (756015931543837637/1000000000000000000:ℚ) (6641945000453,6645909539546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26596741393622,26717463752128)⟩,⟨powerIntervalFromScaled (23814902861210847/25000000000000000:ℚ) (9314174367260,9315139462647), powerIntervalFromScaled (1043939517618237637/1000000000000000000:ℚ) (10648329570435,10649306519851)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27221476144225,27347973603265), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27724530740268,27855727247152)⟩,⟨powerIntervalFromScaled (520937064185512461/500000000000000000:ℚ) (10617567930038,10618497192240), powerIntervalFromScaled (283193165550358163/250000000000000000:ℚ) (11997571306159,12000762797623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23742988248944,23838227891384), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527)⟩,⟨powerIntervalFromScaled (347012669421462461/500000000000000000:ℚ) (5860544637261,5865113205791), powerIntervalFromScaled (193764045809733163/250000000000000000:ℚ) (6888085811530,6891831539382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26596741393622,26717463752128), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609)⟩,⟨powerIntervalFromScaled (489700326655362461/500000000000000000:ℚ) (9700081527739,9700512289316), powerIntervalFromScaled (268105435561783163/250000000000000000:ℚ) (11075388750340,11077040999690)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27724530740268,27855727247152), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28232535632672,28368520714629)⟩,⟨powerIntervalFromScaled (1065904649048163117/1000000000000000000:ℚ) (10977205450308,10978700277677), powerIntervalFromScaled (9267203492205821/8000000000000000:ℚ) (12396146227527,12400035578855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24179524018065,24278562457527), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735)⟩,⟨powerIntervalFromScaled (711403976827863117/1000000000000000000:ℚ) (6076473488292,6080889517275), powerIntervalFromScaled (6350983381090621/8000000000000000:ℚ) (7134103575410,7137617793042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27662079757999,27792690573601)⟩,⟨powerIntervalFromScaled (1006111771647963117/1000000000000000000:ℚ) (10089408156482,10089539315565), powerIntervalFromScaled (8806539379383421/8000000000000000:ℚ) (11506385825096,11508744026806)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28232535632672,28368520714629), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28745497484113,28886361213118)⟩,⟨powerIntervalFromScaled (217954724316372221/200000000000000000:ℚ) (11338143666457,11340223435771), powerIntervalFromScaled (1183872081747121829/1000000000000000000:ℚ) (12796340367002,12800949279634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24620333797984,24723245575735), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680)⟩,⟨powerIntervalFromScaled (145710687622612221/200000000000000000:ℚ) (6291962706054,6296215355953), powerIntervalFromScaled (812464303803321829/1000000000000000000:ℚ) (7379841177851,7383111807160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27662079757999,27792690573601), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309)⟩,⟨powerIntervalFromScaled (206545606822912221/200000000000000000:ℚ) (10481685199110,10482405378549), powerIntervalFromScaled (1129124973866221829/1000000000000000000:ℚ) (11941175696748,11944269995616)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28745497484113,28886361213118), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29003839338774,29147176337645)⟩,⟨powerIntervalFromScaled (1127357137817735889/1000000000000000000:ℚ) (11913873987108,11916921373879), powerIntervalFromScaled (236595587350439511/200000000000000000:ℚ) (12782224326779,12786807543363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25065423312326,25172283433680), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25289574747610,25398437312027)⟩,⟨powerIntervalFromScaled (759349720639035889/1000000000000000000:ℚ) (6684837219557,6688764571442), powerIntervalFromScaled (161620806838079511/200000000000000000:ℚ) (7321971771912,7325300852578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309), powerIntervalFromScaled (889928211/548212736:ℚ) (28475846519892,28614140286034)⟩,⟨powerIntervalFromScaled (1073125680245535889/1000000000000000000:ℚ) (11086010424585,11087679780696), powerIntervalFromScaled (225934866318219511/200000000000000000:ℚ) (11949663758272,11952772660661)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29003839338774,29147176337645), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29263422910582,29409255900138)⟩,⟨powerIntervalFromScaled (1139313682126396977/1000000000000000000:ℚ) (12098909328715,12102276440206), powerIntervalFromScaled (37357768739407297/31250000000000000:ℚ) (12979544044111,12984488508076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25289574747610,25398437312027), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404)⟩,⟨powerIntervalFromScaled (767887223009996977/1000000000000000000:ℚ) (6795077352738,6798907293685), powerIntervalFromScaled (25534100852738547/31250000000000000:ℚ) (7441407035538,7444614754195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (28475846519892,28614140286034), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28749919495645,28890825468353)⟩,⟨powerIntervalFromScaled (1086514400238196977/1000000000000000000:ℚ) (11288642035529,11290640575040), powerIntervalFromScaled (8934418410019793/7812500000000000:ℚ) (12165547946687,12169031221136)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29263422910582,29409255900138), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29524249019358,29672600787611)⟩,⟨powerIntervalFromScaled (1151229154948212689/1000000000000000000:ℚ) (12284201495786,12287892924568), powerIntervalFromScaled (603939546623617951/500000000000000000:ℚ) (13177174457124,13182485136812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25514798244810,25625682176404), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25741094508254,25854018788385)⟩,⟨powerIntervalFromScaled (776366688371012689/1000000000000000000:ℚ) (6905131216338,6908861311553), powerIntervalFromScaled (413010446662317951/500000000000000000:ℚ) (7560681700057,7563765432733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28749919495645,28890825468353), powerIntervalFromScaled (67337901299/41115955200:ℚ) (29025402836002,29168946763523)⟩,⟨powerIntervalFromScaled (1099878813454512689/1000000000000000000:ℚ) (11492056606042,11494390952665), powerIntervalFromScaled (578756845419217951/500000000000000000:ℚ) (12382286650610,12386151417184)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29524249019358,29672600787611), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29786318482092,29937211884056)⟩,⟨powerIntervalFromScaled (290775842406376307/250000000000000000:ℚ) (12469733394321,12473753657076), powerIntervalFromScaled (244053842998023463/200000000000000000:ℚ) (13375097934641,13380779719808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25741094508254,25854018788385), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959)⟩,⟨powerIntervalFromScaled (196196979628776307/250000000000000000:ℚ) (7014981428341,7018609313944), powerIntervalFromScaled (166978563456083463/200000000000000000:ℚ) (7679777767802,7682734965023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (29025402836002,29168946763523), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828)⟩,⟨powerIntervalFromScaled (278304687822476307/250000000000000000:ℚ) (11696237741065,11698914457400), powerIntervalFromScaled (234279710313463463/200000000000000000:ℚ) (12599863109734,12604116425841)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29786318482092,29937211884056), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30049632112965,30203090070460)⟩,⟨powerIntervalFromScaled (1174936141487536767/1000000000000000000:ℚ) (12655488118634,12659841656391), powerIntervalFromScaled (61630938226111549/50000000000000000:ℚ) (13573297032048,13579354734076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25968464239850,26083447906959), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26196908139108,26313970288551)⟩,⟨powerIntervalFromScaled (793150717263336767/1000000000000000000:ℚ) (7124610848493,7128134231122), powerIntervalFromScaled (42185339316566549/50000000000000000:ℚ) (7798677479401,7801505665809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29580604593406,29729502001620)⟩,⟨powerIntervalFromScaled (1126534047038536767/1000000000000000000:ℚ) (11901169250310,11904194837926), powerIntervalFromScaled (59262997881911549/50000000000000000:ℚ) (12818260764999,12822909625447)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30049632112965,30203090070460), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30314190723372,30470236224829)⟩,⟨powerIntervalFromScaled (23734545756217443/20000000000000000:ℚ) (12841448947139,12846140125510), powerIntervalFromScaled (622463771793162449/500000000000000000:ℚ) (13771754487195,13778192839306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26196908139108,26313970288551), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036)⟩,⟨powerIntervalFromScaled (16029097808503443/20000000000000000:ℚ) (7234002572683,7237419229090), powerIntervalFromScaled (426231294903512449/500000000000000000:ℚ) (7917363308356,7920060082327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29580604593406,29729502001620), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29860324992720,30011938089345)⟩,⟨powerIntervalFromScaled (22796490717099443/20000000000000000:ℚ) (12106835142569,12110216042086), powerIntervalFromScaled (599548865018962449/500000000000000000:ℚ) (13037463253084,13042514590143)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30314190723372,30470236224829), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30579995121940,30738651222214)⟩,⟨powerIntervalFromScaled (119847662778130759/100000000000000000:ℚ) (13027599338304,13032632447726), powerIntervalFromScaled (628597677997093731/500000000000000000:ℚ) (13970453216459,13977276873931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26426426903150,26545586687036), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26657021226736,26778297853766)⟩,⟨powerIntervalFromScaled (80970024575910759/100000000000000000:ℚ) (7343139927553,7346447704203), powerIntervalFromScaled (430580009574693731/500000000000000000:ℚ) (8035817955886,8038380989138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29860324992720,30011938089345), powerIntervalFromScaled (22841490749/13705318400:ℚ) (30141459721230,30295814579579)⟩,⟨powerIntervalFromScaled (115309005471610759/100000000000000000:ℚ) (12313219620254,12316962211432), powerIntervalFromScaled (606455845865343731/500000000000000000:ℚ) (13257454401162,13262915084629)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30579995121940,30738651222214), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30847046114550,31008335934725)⟩,⟨powerIntervalFromScaled (1210183982456201519/1000000000000000000:ℚ) (13213922926747,13219302182719), powerIntervalFromScaled (1269422007585646313/1000000000000000000:ℚ) (14169376310940,14176589851327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26657021226736,26778297853766), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579)⟩,⟨powerIntervalFromScaled (817886592935801519/1000000000000000000:ℚ) (7452006465371,7455203278026), powerIntervalFromScaled (869798867871046313/1000000000000000000:ℚ) (8154024345968,8156451383166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (30141459721230,30295814579579), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053)⟩,⟨powerIntervalFromScaled (1166330442385201519/1000000000000000000:ℚ) (12520307074185,12524417676015), powerIntervalFromScaled (1226701667618446313/1000000000000000000:ℚ) (13478218221852,13484095059123)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30847046114550,31008335934725), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31115344504358,31279291231561)⟩,⟨powerIntervalFromScaled (1221849174728896973/1000000000000000000:ℚ) (13400403519493,13406133062826), powerIntervalFromScaled (40050228318425571/31250000000000000:ℚ) (14368507032813,14376114956166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26888691802276,27012104537579), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27121439319850,27247007484825)⟩,⟨powerIntervalFromScaled (826013743501496973/1000000000000000000:ℚ) (7560585959118,7563669792421), powerIntervalFromScaled (27449341609875571/31250000000000000:ℚ) (8271965620607,8274254478962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30707976090640,30867893014688)⟩,⟨powerIntervalFromScaled (1179545539376696973/1000000000000000000:ℚ) (12728082078594,12732566949394), powerIntervalFromScaled (19382304445348723/15625000000000000:ℚ) (13699738908395,13706038644537)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31115344504358,31279291231561), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31384891091812,31551517979024)⟩,⟨powerIntervalFromScaled (1233472029293043977/1000000000000000000:ℚ) (13587025092352,13593108989414), powerIntervalFromScaled (646875530792794557/500000000000000000:ℚ) (14567828811793,14575835540889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27121439319850,27247007484825), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380)⟩,⟨powerIntervalFromScaled (834081510842243977/1000000000000000000:ℚ) (7668862397770,7671831304826), powerIntervalFromScaled (443450003810594557/500000000000000000:ℚ) (8389625135293,8391773704156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30707976090640,30867893014688), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30993359685058,31156097073623)⟩,⟨powerIntervalFromScaled (1192735187921243977/1000000000000000000:ℚ) (12936529386320,12941394723832), powerIntervalFromScaled (627104485522744557/500000000000000000:ℚ) (13922000830016,13928730147842)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31384891091812,31551517979024), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31655686674676,31825017040547)⟩,⟨powerIntervalFromScaled (311263093152137943/250000000000000000:ℚ) (13773771786443,13780214029411), powerIntervalFromScaled (8161581784166993/6250000000000000:ℚ) (14767325241752,14775735122320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27355264467223,27483007439380), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27590167929865,27720105142666)⟩,⟨powerIntervalFromScaled (210522427537412943/250000000000000000:ℚ) (7776819981803,7779672083750), powerIntervalFromScaled (699501480998921/781250000000000:ℚ) (8506986454653,8508992695107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30993359685058,31156097073623), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31280161515764,31445745763244)⟩,⟨powerIntervalFromScaled (301474807983287943/250000000000000000:ℚ) (13145633924223,13150885865717), powerIntervalFromScaled (3962268617926309/3125000000000000:ℚ) (14144988527469,14152154047623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31655686674676,31825017040547), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31927732048048,32099789276710)⟩,⟨powerIntervalFromScaled (628295016434346059/500000000000000000:ℚ) (13960627904842,13967432411951), powerIntervalFromScaled (658956595701832131/500000000000000000:ℚ) (14966980077438,14975797378391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27590167929865,27720105142666), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669)⟩,⟨powerIntervalFromScaled (425019079193796059/500000000000000000:ℚ) (7884443118874,7887176604456), powerIntervalFromScaled (451882198549782131/500000000000000000:ℚ) (8624033348285,8625895292728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31280161515764,31445745763244), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216)⟩,⟨powerIntervalFromScaled (609518758488746059/500000000000000000:ℚ) (13355380788764,13361025411141), powerIntervalFromScaled (640809138427132131/500000000000000000:ℚ) (14368686708781,14376294989819)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31927732048048,32099789276710), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32201028004378,32375835545262)⟩,⟨powerIntervalFromScaled (1268084839967504749/1000000000000000000:ℚ) (14147577909343,14154748525145), powerIntervalFromScaled (664965597404613263/500000000000000000:ℚ) (15166777231314,15176006144986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27826150390965,27958301333669), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28063212531449,28197596748953)⟩,⟨powerIntervalFromScaled (857926674259204749/1000000000000000000:ℚ) (7991716419678,7994329544808), powerIntervalFromScaled (456053657589163263/500000000000000000:ℚ) (8740749786749,8742465538473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31858023754585,32029381221509)⟩,⟨powerIntervalFromScaled (1232149890238404749/1000000000000000000:ℚ) (13565755241768,13571798561664), powerIntervalFromScaled (647642881216963263/500000000000000000:ℚ) (14593080245132,14601137783607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32201028004378,32375835545262), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32475575333489,32653156701142)⟩,⟨powerIntervalFromScaled (63976831273405249/50000000000000000:ℚ) (14334606417335,14342146912953), powerIntervalFromScaled (134190691290459097/100000000000000000:ℚ) (15366700770519,15376345412897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28063212531449,28197596748953), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684)⟩,⟨powerIntervalFromScaled (43287753908760249/50000000000000000:ℚ) (8098624693980,8101115781303), powerIntervalFromScaled (92039045505879097/100000000000000000:ℚ) (8857119937736,8858687670510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31858023754585,32029381221509), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428)⟩,⟨powerIntervalFromScaled (62261810024440249/50000000000000000:ℚ) (13776742706355,13783190680257), powerIntervalFromScaled (130892825023319097/100000000000000000:ℚ) (14818154166918,14826667397473)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32475575333489,32653156701142), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32751374822596,32931753596501)⟩,⟨powerIntervalFromScaled (322736305643104751/250000000000000000:ℚ) (14521698198795,14529612272182), powerIntervalFromScaled (676920082342833191/500000000000000000:ℚ) (15566734913915,15576799324880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28301355029995,28437992122684), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28540578563050,28679488186640)⟩,⟨powerIntervalFromScaled (218380798055754751/250000000000000000:ℚ) (8205152946803,8207520385256), powerIntervalFromScaled (464306811849783191/500000000000000000:ℚ) (8973128162370,8974546120006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32441570509822,32618807726642)⟩,⟨powerIntervalFromScaled (314574074515054751/250000000000000000:ℚ) (13988328763024,13995187287376), powerIntervalFromScaled (661272788849883191/500000000000000000:ℚ) (15043893659953,15052868955410)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32751374822596,32931753596501), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33028427256323,33211627080716)⟩,⟨powerIntervalFromScaled (130231046609173411/100000000000000000:ℚ) (14708838173387,14717129449586), powerIntervalFromScaled (1365730770890992647/1000000000000000000:ℚ) (15766864029252,15777352172820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28540578563050,28679488186640), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233)⟩,⟨powerIntervalFromScaled (88123084013713411/100000000000000000:ℚ) (8311286374782,8313528619148), powerIntervalFromScaled (936776629842692647/1000000000000000000:ℚ) (9088759011681,9090025507607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32441570509822,32618807726642), powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210)⟩,⟨powerIntervalFromScaled (127133003481433411/100000000000000000:ℚ) (14200499145900,14207774057222), powerIntervalFromScaled (1336137583940392647/1000000000000000000:ℚ) (15270284061822,15279727733280)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33028427256323,33211627080716), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33306733416723,33492778000416)⟩,⟨powerIntervalFromScaled (52545287696663913/40000000000000000:ℚ) (14896011407636,14904683439045), powerIntervalFromScaled (68878927698508587/50000000000000000:ℚ) (15967072630420,15977988394983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28780883804848,28922085670233), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29022271427421,29165785300523)⟩,⟨powerIntervalFromScaled (35555113890763913/40000000000000000:ℚ) (8417010362638,8419125933097), powerIntervalFromScaled (47243964199043587/50000000000000000:ℚ) (9203997223189,9205110640013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33030809429785,33214033557610)⟩,⟨powerIntervalFromScaled (51373490564555913/40000000000000000:ℚ) (14413239739102,14420936814104), powerIntervalFromScaled (67485205484478587/50000000000000000:ℚ) (15497310858367,15507229155295)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33306733416723,33492778000416), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33586294083299,33775207199500)⟩,⟨powerIntervalFromScaled (165613779936215439/125000000000000000:ℚ) (15083203112236,15092259378869), powerIntervalFromScaled (1389383338053303023/1000000000000000000:ℚ) (16167345374796,16178692573372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29022271427421,29165785300523), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238)⟩,⟨powerIntervalFromScaled (112058005069940439/125000000000000000:ℚ) (8522310479816,8524297961492), powerIntervalFromScaled (952921398327103023/1000000000000000000:ℚ) (9318827717640,9319786506712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33030809429785,33214033557610), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766)⟩,⟨powerIntervalFromScaled (162164730099490439/125000000000000000:ℚ) (14626536573268,14634661528970), powerIntervalFromScaled (1363244997279903023/1000000000000000000:ℚ) (15724959680299,15735358790639)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33586294083299,33775207199500), powerIntervalFromScaled (723232678453/411159552000:ℚ) (33867110033015,34058915519155)⟩,⟨powerIntervalFromScaled (167018055847261727/125000000000000000:ℚ) (15270398639419,15279842549174), powerIntervalFromScaled (1401144948920756849/1000000000000000000:ℚ) (16367667060676,16379449431151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29264742100620,29410587802238), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29508296492127,29656493897785)⟩,⟨powerIntervalFromScaled (112998656063774227/125000000000000000:ℚ) (8627172477236,8629030519743), powerIntervalFromScaled (960902786783756849/1000000000000000000:ℚ) (9433235595847,9434038276820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33625748109206,33815066936073)⟩,⟨powerIntervalFromScaled (163783952643061727/125000000000000000:ℚ) (14840375822195,14848934316048), powerIntervalFromScaled (1376760090612556849/1000000000000000000:ℚ) (15953216299935,15964102350202)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (33867110033015,34058915519155), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34149182040322,34343903797875)⟩,⟨powerIntervalFromScaled (269466931049151129/200000000000000000:ℚ) (15457583480417,15467418369343), powerIntervalFromScaled (1412863213974739701/1000000000000000000:ℚ) (16568022624800,16580243830181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29508296492127,29656493897785), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274)⟩,⟨powerIntervalFromScaled (182290660231391129/200000000000000000:ℚ) (8731582284177,8733309601164), powerIntervalFromScaled (968823264914639701/1000000000000000000:ℚ) (9547206135686,9547851296068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33625748109206,33815066936073), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428)⟩,⟨powerIntervalFromScaled (264639692572971129/200000000000000000:ℚ) (15054743799612,15063741429617), powerIntervalFromScaled (1390249235130039701/1000000000000000000:ℚ) (16182066628073,16193445683460)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34149182040322,34343903797875), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34432510877170,34630172871482)⟩,⟨powerIntervalFromScaled (1358480707328340689/1000000000000000000:ℚ) (15644743263023,15654972395588), powerIntervalFromScaled (1424537962210157179/1000000000000000000:ℚ) (16768397139944,16781060768608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29752935267470,29903504307274), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29998659090042,30151619748524)⟩,⟨powerIntervalFromScaled (918856030043140689/1000000000000000000:ℚ) (8835526005276,8837121373962), powerIntervalFromScaled (976682649914357179/1000000000000000000:ℚ) (9660724789151,9661211083857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34226394090057,34421916027253)⟩,⟨powerIntervalFromScaled (1336098225057940689/1000000000000000000:ℚ) (15269626956061,15279069260898), powerIntervalFromScaled (1403712277787257179/1000000000000000000:ℚ) (16411496710941,16423374775422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34432510877170,34630172871482), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34717097313029,34917723573142)⟩,⟨powerIntervalFromScaled (1369582446907088091/1000000000000000000:ℚ) (15831863749206,15842490318567), powerIntervalFromScaled (718084512093785337/500000000000000000:ℚ) (16968775812599,16981885378547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29998659090042,30151619748524), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30245468621111,30400840937090)⟩,⟨powerIntervalFromScaled (926197268194288091/1000000000000000000:ℚ) (8938989917645,8940452178357), powerIntervalFromScaled (492240380291185337/500000000000000000:ℚ) (9773777179575,9774103330480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34226394090057,34421916027253), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520)⟩,⟨powerIntervalFromScaled (1348970768195788091/1000000000000000000:ℚ) (15485011875898,15494904335051), powerIntervalFromScaled (708574533512685337/500000000000000000:ℚ) (16641492727286,16653875743728)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34717097313029,34917723573142), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35002942114905,35206556733385)⟩,⟨powerIntervalFromScaled (1380639719284330963/1000000000000000000:ℚ) (16018930832825,16029957961104), powerIntervalFromScaled (361939058001469357/250000000000000000:ℚ) (17169143980724,17182702923835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30245468621111,30400840937090), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30493364519840,30651168586270)⟩,⟨powerIntervalFromScaled (933476850092530963/1000000000000000000:ℚ) (9041960468089,9043288523796), powerIntervalFromScaled (248054354323594357/250000000000000000:ℚ) (9886349098909,9886513894391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34832754862346,35034588940781)⟩,⟨powerIntervalFromScaled (1361815954096930963/1000000000000000000:ℚ) (15700885274392,15711233308273), powerIntervalFromScaled (357639863186369357/250000000000000000:ℚ) (16872040985554,16884934835823)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35002942114905,35206556733385), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35290046047356,35496673180125)⟩,⟨powerIntervalFromScaled (695826185579692527/500000000000000000:ℚ) (16205930537410,16217361275960), powerIntervalFromScaled (18241242740957117/12500000000000000:ℚ) (17369487111569,17383498797857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30493364519840,30651168586270), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125)⟩,⟨powerIntervalFromScaled (470347305826442527/500000000000000000:ℚ) (9144424270441,9145617086285), powerIntervalFromScaled (12498655524707117/12500000000000000:ℚ) (9998426505130,9998428799614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34832754862346,35034588940781), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190)⟩,⟨powerIntervalFromScaled (687316822951742527/500000000000000000:ℚ) (15917233994933,15928042965016), powerIntervalFromScaled (18049291078538367/12500000000000000:ℚ) (17103127921164,17116538426237)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35290046047356,35496673180125), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35578409872513,35788073738675)⟩,⟨powerIntervalFromScaled (701310125302218709/500000000000000000:ℚ) (16392849013998,16404686343685), powerIntervalFromScaled (367699605274372973/250000000000000000:ℚ) (17569790799560,17584258521429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30742347443296,30902603407125), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30992418046469,31155146108494)⟩,⟨powerIntervalFromScaled (473925195099218709/500000000000000000:ℚ) (9246368102968,9247424705795), powerIntervalFromScaled (251876414519847973/250000000000000000:ℚ) (10109834233221,10109995519729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35444837864897,35653093731527)⟩,⟨powerIntervalFromScaled (693711854028968709/500000000000000000:ℚ) (16134045006338,16145320215286), powerIntervalFromScaled (364325105095672973/250000000000000000:ℚ) (17334740093873,17348673013954)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35578409872513,35788073738675), powerIntervalFromScaled (371355150683/205579776000:ℚ) (35868034350092,36080759231767)⟩,⟨powerIntervalFromScaled (141354320704228831/100000000000000000:ℚ) (16579672539064,16591919370539), powerIntervalFromScaled (741126537014171617/500000000000000000:ℚ) (17770040764258,17784967740767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30992418046469,31155146108494), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31243576982285,31408797397006)⟩,⟨powerIntervalFromScaled (95494402443788831/100000000000000000:ℚ) (9347778905908,9348698383788), powerIntervalFromScaled (507528445276121617/500000000000000000:ℚ) (10220716542923,10221042425278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35444837864897,35653093731527), powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228)⟩,⟨powerIntervalFromScaled (140018600628068831/100000000000000000:ℚ) (16351305400238,16363052092036), powerIntervalFromScaled (735315354587221617/500000000000000000:ℚ) (17566864185250,17581325219880)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (35868034350092,36080759231767), powerIntervalFromScaled (29819712757/16446382080:ℚ) (36158920237414,36374730479567)⟩,⟨powerIntervalFromScaled (712210545611596541/500000000000000000:ℚ) (16766387512494,16779046686469), powerIntervalFromScaled (298732643213224949/200000000000000000:ℚ) (17970222848377,17985612225497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31243576982285,31408797397006), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31495824901619,31663557977101)⟩,⟨powerIntervalFromScaled (480987677221246541/500000000000000000:ℚ) (9448643779063,9449425280822), powerIntervalFromScaled (204509193163904949/200000000000000000:ℚ) (10331062234723,10331553663126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36062650486103,36277438400405)⟩,⟨powerIntervalFromScaled (706460203774096541/500000000000000000:ℚ) (16569002388562,16581225748649), powerIntervalFromScaled (296786801629984949/200000000000000000:ℚ) (17799486996215,17814481784392)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (36158920237414,36374730479567), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36451068289421,36669988299698)⟩,⟨powerIntervalFromScaled (1435253755203406231/1000000000000000000:ℚ) (16952980455628,16966054743155), powerIntervalFromScaled (60201147464851141/40000000000000000:ℚ) (18170323015861,18186177866737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31495824901619,31663557977101), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041)⟩,⟨powerIntervalFromScaled (968944221623906231/1000000000000000000:ℚ) (9548949979502,9549592714237), powerIntervalFromScaled (41198908470223141/40000000000000000:ℚ) (10440857970662,10441515831120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36062650486103,36277438400405), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870)⟩,⟨powerIntervalFromScaled (1425626780072306231/1000000000000000000:ℚ) (16787123301117,16799828456522), powerIntervalFromScaled (59888406965539141/40000000000000000:ℚ) (18032595444651,18048129564944)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36451068289421,36669988299698), powerIntervalFromScaled (751057854043/411159552000:ℚ) (36744479258690,36966533507251)⟩,⟨powerIntervalFromScaled (289208210464710197/200000000000000000:ℚ) (17139438009364,17152930112117), powerIntervalFromScaled (758174663247383809/500000000000000000:ℚ) (18370327350025,18386650675240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31749162453311,31919428551041), powerIntervalFromScaled (11742144531/6852659200:ℚ) (32003590284178,32176409818923)⟩,⟨powerIntervalFromScaled (195170093742510197/200000000000000000:ℚ) (9648684919330,9649188155933), powerIntervalFromScaled (518668478830983809/500000000000000000:ℚ) (10550090566656,10550915681449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36686200064679,36907630895164)⟩,⟨powerIntervalFromScaled (287660998655710197/200000000000000000:ℚ) (17005655583217,17018847602694), powerIntervalFromScaled (755229532643033809/500000000000000000:ℚ) (18266176563135,18282255533807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (36744479258690,36966533507251), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37039153895451,37264366914806)⟩,⟨powerIntervalFromScaled (45524463662111821/31250000000000000:ℚ) (17325746932312,17339659482863), powerIntervalFromScaled (381906244463728939/250000000000000000:ℚ) (18570222051735,18587016779579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (32003590284178,32176409818923), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32259109039029,32434502478699)⟩,⟨powerIntervalFromScaled (30709185616761821/31250000000000000:ℚ) (9747836163542,9748199230215), powerIntervalFromScaled (261159633561053939/250000000000000000:ℚ) (10658746990387,10659740118545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36686200064679,36907630895164), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575)⟩,⟨powerIntervalFromScaled (22671170590413723/15625000000000000:ℚ) (17224586793421,17238270687586), powerIntervalFromScaled (380920135257953939/250000000000000000:ℚ) (18500217496693,18516846775819)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37039153895451,37264366914806), powerIntervalFromScaled (756622889161/411159552000:ℚ) (37335092947606,37563489332450)⟩,⟨powerIntervalFromScaled (1467478965643027841/1000000000000000000:ℚ) (17511894099023,17526229661125), powerIntervalFromScaled (1538855484216202483/1000000000000000000:ℚ) (18769993437676,18787262424407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32259109039029,32434502478699), powerIntervalFromScaled (177431471839/102789888000:ℚ) (32515719360679,32693707226185)⟩,⟨powerIntervalFromScaled (989474480000827841/1000000000000000000:ℚ) (9846391427966,9846613711737), powerIntervalFromScaled (1051877273589702483/1000000000000000000:ℚ) (10766814359284,10767976197060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575), powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164)⟩,⟨powerIntervalFromScaled (1463576425390127841/1000000000000000000:ℚ) (17443904601339,17458085322806), powerIntervalFromScaled (1536874462087602483/1000000000000000000:ℚ) (18734705500667,18751890486254)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (37335092947606,37563489332450), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (739064647380187231/500000000000000000:ℚ) (17697866498242,17712627567112), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (32515719360679,32693707226185), powerIntervalFromScaled (927505853/535364000:ℚ) (32773421889960,32954024755081)⟩,⟨powerIntervalFromScaled (498095968033837231/500000000000000000:ℚ) (9944338577244,9944419523480), powerIntervalFromScaled (1059053009145756127/1000000000000000000:ℚ) (10874279938570,10875611119912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (738084694518887231/500000000000000000:ℚ) (17663596785485,17678279229005), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T8Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T8Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T8Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T8Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T8Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T8Pack4Fast.wy smallRowParametersB6T8Pack4Fast.wz smallRowParametersB6T8Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5745791273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4871623273129/8000000000000:ℚ)):ℝ)*|v|^p+(((10393/125000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5989383273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5584751273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-24729/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5866737273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4567673273129/8000000000000:ℚ)):ℝ)*|v|^p+(((48231/500000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB6T6Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB6T7Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB6T8Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
