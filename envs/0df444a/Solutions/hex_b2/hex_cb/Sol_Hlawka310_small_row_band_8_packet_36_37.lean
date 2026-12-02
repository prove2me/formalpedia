-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_36_37
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:53:29.778184+00:00
-- url     : https://prove2.me/submissions/0c012ca3-f676-4b72-9a5d-07b039d50455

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

def smallRowParametersB8T36Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(379754819/1606092000:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)]⟩,(9355865273129/8000000000000:ℚ),(4684665273129/8000000000000:ℚ),(-337841/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4395403481190,4411932816413), powerIntervalFromScaled (2930621779/6424368000:ℚ) (1792640913053,1806766420340)⟩,⟨powerIntervalFromScaled (89632045652537231/500000000000000000:ℚ) (814815045824,817753980114), powerIntervalFromScaled (968299090802801391/1000000000000000000:ℚ) (9540955594397,9541599399030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (273875517/1070728000:ℚ) (504945110027,511876781120)⟩,⟨powerIntervalFromScaled (25247255501237231/500000000000000000:ℚ) (128351824735,129157081038), powerIntervalFromScaled (709390394969301391/1000000000000000000:ℚ) (6060159673747,6064519566155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4395403481190,4411932816413), powerIntervalFromScaled (28611583/66920500:ℚ) (1555435956184,1568708706706)⟩,⟨powerIntervalFromScaled (77771797809087231/500000000000000000:ℚ) (662433220510,665020209974), powerIntervalFromScaled (968299090802801391/1000000000000000000:ℚ) (9540955594397,9541599399030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (2930621779/6424368000:ℚ) (1792640913053,1806766420340), powerIntervalFromScaled (723704047/3212184000:ℚ) (382424480044,388166524434)⟩,⟨powerIntervalFromScaled (281808998243460057/500000000000000000:ℚ) (4332691025934,4337897687937), powerIntervalFromScaled (1061231765566402759/1000000000000000000:ℚ) (10904248478834,10905605947812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (504945110027,511876781120), powerIntervalFromScaled (85987307/1606092000:ℚ) (16435162560,16923390076)⟩,⟨powerIntervalFromScaled (263509532369260057/500000000000000000:ℚ) (3928472552713,3933746626397), powerIntervalFromScaled (931742801644402759/1000000000000000000:ℚ) (9020106468347,9021442304538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1555435956184,1568708706706), powerIntervalFromScaled (44982853/267682000:ℚ) (201227320321,204848442178)⟩,⟨powerIntervalFromScaled (272749140257310057/500000000000000000:ℚ) (4131011529310,4136258926885), powerIntervalFromScaled (1037425994203002759/1000000000000000000:ℚ) (10549781973920,10550593925149)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB8T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (723704047/3212184000:ℚ) (382424480044,388166524434), powerIntervalFromScaled (11935197/2141456000:ℚ) (115878736,122051341)⟩,⟨powerIntervalFromScaled (109852994924249271/125000000000000000:ℚ) (8282640468020,8284881721021), powerIntervalFromScaled (1112346690781485881/1000000000000000000:ℚ) (11677621609809,11680226187417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (16435162560,16923390076), powerIntervalFromScaled (477677323/3212184000:ℚ) (153961424050,156923713656)⟩,⟨powerIntervalFromScaled (107892974145311771/125000000000000000:ℚ) (8067955549324,8070443036611), powerIntervalFromScaled (1075222377345685881/1000000000000000000:ℚ) (11114273431908,11115961990684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (201227320321,204848442178), powerIntervalFromScaled (12240313/133841000:ℚ) (53092764310,54378009253)⟩,⟨powerIntervalFromScaled (109174795450349271/125000000000000000:ℚ) (8208155453830,8210483052748), powerIntervalFromScaled (1094014882555885881/1000000000000000000:ℚ) (11398351788018,11400497251963)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935197/2141456000:ℚ) (115878736,122051341), powerIntervalFromScaled (1626436049/25697472000:ℚ) (23710954235,24374491624)⟩,⟨powerIntervalFromScaled (1070336544285131759/1000000000000000000:ℚ) (11040785367058,11042357421283), powerIntervalFromScaled (1098833945339929659/1000000000000000000:ℚ) (11471560738161,11473825612636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (153961424050,156923713656), powerIntervalFromScaled (853453743/4282912000:ℚ) (292264072412,297016805697)⟩,⟨powerIntervalFromScaled (1043072312877831759/1000000000000000000:ℚ) (10633522773889,10634462074368), powerIntervalFromScaled (1083449390808529659/1000000000000000000:ℚ) (11238361071281,11240247938958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (53092764310,54378009253), powerIntervalFromScaled (167385983/1070728000:ℚ) (171770049486,174987506028)⟩,⟨powerIntervalFromScaled (1055275242844731759/1000000000000000000:ℚ) (10815212116285,10816430977650), powerIntervalFromScaled (1093536256782529659/1000000000000000000:ℚ) (11391088753790,11393222407915)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (1626436049/25697472000:ℚ) (23710954235,24374491624), powerIntervalFromScaled (1554824867/12848736000:ℚ) (98034321568,100126707882)⟩,⟨powerIntervalFromScaled (108834594880915459/100000000000000000:ℚ) (11312420327162,11314426493332), powerIntervalFromScaled (1113449671511874121/1000000000000000000:ℚ) (11694492073336,11697124696077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (292264072412,297016805697), powerIntervalFromScaled (1605006583/6424368000:ℚ) (479562961118,486260697895)⟩,⟨powerIntervalFromScaled (104973254980785459/100000000000000000:ℚ) (10732567401568,10733658550070), powerIntervalFromScaled (1086594359694174121/1000000000000000000:ℚ) (11285910449742,11287873831941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (171770049486,174987506028), powerIntervalFromScaled (118424731/535364000:ℚ) (367364513005,372948847328)⟩,⟨powerIntervalFromScaled (106106373486455459/100000000000000000:ℚ) (10901733669824,10903087209457), powerIntervalFromScaled (1098643761986774121/1000000000000000000:ℚ) (11468668777720,11470928922347)⟩⟩])

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB8T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (3/32:ℚ) (56055353450,57398082291)⟩ ![
    ⟨⟨powerIntervalFromScaled (1554824867/12848736000:ℚ) (98034321568,100126707882), powerIntervalFromScaled (453089009/3023232000:ℚ) (156606358996,159607124029)⟩,⟨powerIntervalFromScaled (34362833022339927/31250000000000000:ℚ) (11483373916156,11485658122177), powerIntervalFromScaled (22231305233799939/20000000000000000:ℚ) (11665674008975,11668258746354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (479562961118,486260697895), powerIntervalFromScaled (2356559423/8565824000:ℚ) (592277527094,599970865955)⟩,⟨powerIntervalFromScaled (32986696328821177/31250000000000000:ℚ) (10819676615711,10820902402131), powerIntervalFromScaled (21468247954699939/20000000000000000:ℚ) (11087031616907,11088676905904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (367364513005,372948847328), powerIntervalFromScaled (543162403/2141456000:ℚ) (495727480687,502574893462)⟩,⟨powerIntervalFromScaled (16645529371430901/15625000000000000:ℚ) (10965398722039,10966851993861), powerIntervalFromScaled (21692644850925939/20000000000000000:ℚ) (11256237445935,11258153045621)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (56055353450,57398082291), powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837)⟩ ![
    ⟨⟨powerIntervalFromScaled (453089009/3023232000:ℚ) (156606358996,159607124029), powerIntervalFromScaled (1530954473/8565824000:ℚ) (230304780545,234304711479)⟩,⟨powerIntervalFromScaled (1097786804510226221/1000000000000000000:ℚ) (11455640572315,11457879422130), powerIntervalFromScaled (1109428204697512827/1000000000000000000:ℚ) (11633019225794,11635549826491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2356559423/8565824000:ℚ) (592277527094,599970865955), powerIntervalFromScaled (3859665103/12848736000:ℚ) (718024703170,726712271586)⟩,⟨powerIntervalFromScaled (1048546048499526221/1000000000000000000:ℚ) (10714901832169,10715965800297), powerIntervalFromScaled (1065861087887712827/1000000000000000000:ℚ) (10973604067391,10975070231794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (543162403/2141456000:ℚ) (495727480687,502574893462), powerIntervalFromScaled (306312941/1070728000:ℚ) (645215431535,653340956428)⟩,⟨powerIntervalFromScaled (1055883180015326221/1000000000000000000:ℚ) (10824288893382,10825521836867), powerIntervalFromScaled (1075516092528412827/1000000000000000000:ℚ) (11118696084551,11120391677167)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/8565824000:ℚ) (230304780545,234304711479), powerIntervalFromScaled (379754819/1606092000:ℚ) (425084232179,431258499062)⟩,⟨powerIntervalFromScaled (1081889862146045347/1000000000000000000:ℚ) (11214805616326,11216654686775), powerIntervalFromScaled (552329760972862769/500000000000000000:ℚ) (11560256073714,11562666519547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (718024703170,726712271586), powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636)⟩,⟨powerIntervalFromScaled (1023004996188645347/1000000000000000000:ℚ) (10336848353972,10337340814937), powerIntervalFromScaled (527943764841612769/500000000000000000:ℚ) (10824353844492,10825586888785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (645215431535,653340956428), powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636)⟩,⟨powerIntervalFromScaled (1023004996188645347/1000000000000000000:ℚ) (10336848353972,10337340814937), powerIntervalFromScaled (531584228423362769/500000000000000000:ℚ) (10933246830812,10934649669516)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB8T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T36Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (379754819/1606092000:ℚ) (425084232179,431258499062), powerIntervalFromScaled (1507084079/4282912000:ℚ) (1015341983905,1026002363263)⟩,⟨powerIntervalFromScaled (10250897636737/10000000000000:ℚ) (10367546809522,10368084944449), powerIntervalFromScaled (34290631489510073/31250000000000000:ℚ) (11448244974688,11450471745774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1757582242293,1771591262864)⟩,⟨powerIntervalFromScaled (594081796071/625000000000:ℚ) (9286648171899,9287635101126), powerIntervalFromScaled (32464390503122573/31250000000000000:ℚ) (10571037463041,10571881648308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636), powerIntervalFromScaled (257351689/535364000:ℚ) (2010539040429,2025320376050)⟩,⟨powerIntervalFromScaled (185031592479/200000000000:ℚ) (8927268422539,8928723149632), powerIntervalFromScaled (32464390503122573/31250000000000000:ℚ) (10571037463041,10571881648308)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/4282912000:ℚ) (1015341983905,1026002363263), powerIntervalFromScaled (3002232961/6424368000:ℚ) (1889968704672,1904401316900)⟩,⟨powerIntervalFromScaled (949119101374625879/1000000000000000000:ℚ) (9266535023809,9267548668118), powerIntervalFromScaled (1081071808161968241/1000000000000000000:ℚ) (11202455750450,11204285032692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1757582242293,1771591262864), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2734717659256,2750956169421)⟩,⟨powerIntervalFromScaled (864463616122525879/1000000000000000000:ℚ) (8085957472023,8088424623621), powerIntervalFromScaled (1006847782323168241/1000000000000000000:ℚ) (10099901988075,10100046361366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2010539040429,2025320376050), powerIntervalFromScaled (10212974/16730125:ℚ) (3392971085164,3409758559065)⟩,⟨powerIntervalFromScaled (798583377158125879/1000000000000000000:ℚ) (7202993924654,7206388104898), powerIntervalFromScaled (981552102509568241/1000000000000000000:ℚ) (9732040076812,9732419650130)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB8T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (3002232961/6424368000:ℚ) (1889968704672,1904401316900), powerIntervalFromScaled (7487679607/12848736000:ℚ) (3064899195282,3081494001405)⟩,⟨powerIntervalFromScaled (873700561521414119/1000000000000000000:ℚ) (8212298595232,8214621416641), powerIntervalFromScaled (214321864459761793/200000000000000000:ℚ) (11059914562871,11061516875997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2734717659256,2750956169421), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3949894298103,3966683495809)⟩,⟨powerIntervalFromScaled (785181612081014119/1000000000000000000:ℚ) (7027345021424,7030905670938), powerIntervalFromScaled (197426885368081793/200000000000000000:ℚ) (9812882956252,9813149114458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3392971085164,3409758559065), powerIntervalFromScaled (396278647/535364000:ℚ) (5174635947350,5190226205250)⟩,⟨powerIntervalFromScaled (662827341136914119/1000000000000000000:ℚ) (5488756937638,5493486888035), powerIntervalFromScaled (184261816849921793/200000000000000000:ℚ) (8873144086209,8874667488412)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (7487679607/12848736000:ℚ) (3064899195282,3081494001405), powerIntervalFromScaled (968151347/1511616000:ℚ) (3769110628889,3785941221657)⟩,⟨powerIntervalFromScaled (27522336321543221/31250000000000000:ℚ) (8308647930484,8310858807897), powerIntervalFromScaled (201440782732432551/200000000000000000:ℚ) (10105106082528,10105258015630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3949894298103,3966683495809), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4649207585944,4665495290686)⟩,⟨powerIntervalFromScaled (6193432463956899/7812500000000000:ℚ) (7126494461231,7129961907221), powerIntervalFromScaled (183740880676012551/200000000000000000:ℚ) (8836574884278,8838144419096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5174635947350,5190226205250), powerIntervalFromScaled (862020773/1070728000:ℚ) (6219943965184,6233444348214)⟩,⟨powerIntervalFromScaled (4968472262763149/7812500000000000:ℚ) (5167308812613,5172209943969), powerIntervalFromScaled (159246047691072551/200000000000000000:ℚ) (7172054148396,7175478101628)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (968151347/1511616000:ℚ) (3769110628889,3785941221657), powerIntervalFromScaled (747574441/1070728000:ℚ) (4553086215739,4569473059691)⟩,⟨powerIntervalFromScaled (427607605818184299/500000000000000000:ℚ) (7960078514597,7962686652508), powerIntervalFromScaled (124954096572875729/125000000000000000:ℚ) (9994643647607,9994651336820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4649207585944,4665495290686), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5410857819672,5426053669701)⟩,⟨powerIntervalFromScaled (384778575317684299/500000000000000000:ℚ) (6824295035043,6828040262957), powerIntervalFromScaled (113952884609688229/125000000000000000:ℚ) (8737394935965,8739088492705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/1070728000:ℚ) (6219943965184,6233444348214), powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419)⟩,⟨powerIntervalFromScaled (287042430331784299/500000000000000000:ℚ) (4450560093121,4455736665823), powerIntervalFromScaled (94318679869188229/125000000000000000:ℚ) (6631032265588,6634945126911)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB8T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB8T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1070728000:ℚ) (4553086215739,4569473059691), powerIntervalFromScaled (19425000269/25697472000:ℚ) (5418145755901,5433328679297)⟩,⟨powerIntervalFromScaled (831492008537897241/1000000000000000000:ℚ) (7640041730927,7642995350053), powerIntervalFromScaled (994085657533604339/1000000000000000000:ℚ) (9913843719155,9913966898559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5410857819672,5426053669701), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6235671449785,6249133907935)⟩,⟨powerIntervalFromScaled (749911485674097241/1000000000000000000:ℚ) (6571660896740,6575623644084), powerIntervalFromScaled (908308497140304339/1000000000000000000:ℚ) (8691092568677,8692843473591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419), powerIntervalFromScaled (1000947731/1070728000:ℚ) (8627870238110,8633686649705)⟩,⟨powerIntervalFromScaled (511456211497097241/1000000000000000000:ℚ) (3760402694815,3765687551229), powerIntervalFromScaled (712344157554404339/1000000000000000000:ℚ) (6097003032725,6101336329170)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (19425000269/25697472000:ℚ) (5418145755901,5433328679297), powerIntervalFromScaled (10454106977/12848736000:ℚ) (6365523262708,6378665736564)⟩,⟨powerIntervalFromScaled (80968204909026689/100000000000000000:ℚ) (7349485664793,7352736303176), powerIntervalFromScaled (495322642439241463/500000000000000000:ℚ) (9863834590097,9864028776731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6235671449785,6249133907935), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7124431212986,7135469780602)⟩,⟨powerIntervalFromScaled (73400164468646689/100000000000000000:ℚ) (6369277450206,6373404422161), powerIntervalFromScaled (454446357745041463/500000000000000000:ℚ) (8699248073976,8700988903438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/1070728000:ℚ) (8627870238110,8633686649705), powerIntervalFromScaled (107041121/107072800:ℚ) (9993521716330,9993551287997)⟩,⟨powerIntervalFromScaled (44819349394696689/100000000000000000:ℚ) (3101611219200,3106829329117), powerIntervalFromScaled (334836418328791463/500000000000000000:ℚ) (5571641703002,5576323067905)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (10454106977/12848736000:ℚ) (6365523262708,6378665736564), powerIntervalFromScaled (7463809213/8565824000:ℚ) (7396378514358,7406571411835)⟩,⟨powerIntervalFromScaled (789904750006502667/1000000000000000000:ℚ) (7089092685264,7092595524019), powerIntervalFromScaled (989384132538225999/1000000000000000000:ℚ) (9845522457486,9845742554411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7124431212986,7135469780602), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8077880987042,8085758196075)⟩,⟨powerIntervalFromScaled (721986071582502667/1000000000000000000:ℚ) (6217757532715,6222001431440), powerIntervalFromScaled (913493337510425999/1000000000000000000:ℚ) (8763555291747,8765216291672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993521716330,9993551287997), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11461670834970,11468845741034)⟩,⟨powerIntervalFromScaled (383677317086602667/1000000000000000000:ℚ) (2472435082171,2477401056333), powerIntervalFromScaled (626584287176025999/1000000000000000000:ℚ) (5056509530442,5061463102030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/8565824000:ℚ) (7396378514358,7406571411835), powerIntervalFromScaled (5968660331/6424368000:ℚ) (8511806354991,8518071285502)⟩,⟨powerIntervalFromScaled (193066481655269749/250000000000000000:ℚ) (6859363025884,6863076988058), powerIntervalFromScaled (495183300040839943/500000000000000000:ℚ) (9859787121540,9859987039238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8077880987042,8085758196075), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9096729856259,9100663073136)⟩,⟨powerIntervalFromScaled (178501686964419749/250000000000000000:ℚ) (6117771992160,6122090155279), powerIntervalFromScaled (461108176406639943/500000000000000000:ℚ) (8885893104149,8887400372411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11461670834970,11468845741034), powerIntervalFromScaled (151167271/133841000:ℚ) (13039278104734,13055161063831)⟩,⟨powerIntervalFromScaled (79639237197044749/250000000000000000:ℚ) (1884912738261,1889434624402), powerIntervalFromScaled (291918684010239943/500000000000000000:ℚ) (4561275794082,4566420019417)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (5968660331/6424368000:ℚ) (8511806354991,8518071285502), powerIntervalFromScaled (25357855009/25697472000:ℚ) (9712844301812,9714136592060)⟩,⟨powerIntervalFromScaled (756860531632498609/1000000000000000000:ℚ) (6660679640343,6664567304907), powerIntervalFromScaled (62103160438408067/62500000000000000:ℚ) (9907514867672,9907647053349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9096729856259,9100663073136), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10180818620458,10181655552218)⟩,⟨powerIntervalFromScaled (710108635616698609/1000000000000000000:ℚ) (6069112088424,6073465547875), powerIntervalFromScaled (58447388555483067/62500000000000000:ℚ) (9068378379121,9069651854625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13039278104734,13055161063831), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14727545703283,14753722797963)⟩,⟨powerIntervalFromScaled (252901911042198609/1000000000000000000:ℚ) (1346098786322,1349980527871), powerIntervalFromScaled (33806462002514317/62500000000000000:ℚ) (4080351259877,4085606694930)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (25357855009/25697472000:ℚ) (9712844301812,9714136592060), powerIntervalFromScaled (4473511449/4282912000:ℚ) (10995690229779,11000478851499)⟩,⟨powerIntervalFromScaled (371647897400810141/500000000000000000:ℚ) (6487263329445,6491295664523), powerIntervalFromScaled (999288550716506819/1000000000000000000:ℚ) (9989623672006,9989638563814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10180818620458,10181655552218), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11326832136779,11333307393268)⟩,⟨powerIntervalFromScaled (355006470312360141/500000000000000000:ℚ) (6067919071026,6072273388841), powerIntervalFromScaled (952491118851906819/1000000000000000000:ℚ) (9314597995511,9315547696985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14727545703283,14753722797963), powerIntervalFromScaled (674132563/535364000:ℚ) (16527592193168,16565728900191)⟩,⟨powerIntervalFromScaled (93385394966210141/500000000000000000:ℚ) (865061549159,868107121362), powerIntervalFromScaled (497818410569406819/1000000000000000000:ℚ) (3615036410273,3620321908952)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (4473511449/4282912000:ℚ) (10995690229779,11000478851499), powerIntervalFromScaled (28324282379/25697472000:ℚ) (12363611798818,12375650770362)⟩,⟨powerIntervalFromScaled (182970785400267689/250000000000000000:ℚ) (6342479281199,6346627313114), powerIntervalFromScaled (100780745055627337/100000000000000000:ℚ) (10113927396273,10114092152613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11326832136779,11333307393268), powerIntervalFromScaled (950273073/856582400:ℚ) (12539286422005,12552308816992)⟩,⟨powerIntervalFromScaled (178554334234517689/250000000000000000:ℚ) (6120404240262,6124720478160), powerIntervalFromScaled (97469325985627337/100000000000000000:ℚ) (9632999191022,9633516396257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16527592193168,16565728900191), powerIntervalFromScaled (283545721/214145600:ℚ) (18440487331544,18492325681598)⟩,⟨powerIntervalFromScaled (30053912619367689/250000000000000000:ℚ) (454909259785,456932325544), powerIntervalFromScaled (45461725421737337/100000000000000000:ℚ) (3166669624071,3171902638676)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (28324282379/25697472000:ℚ) (12363611798818,12375650770362), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (361409222255551791/500000000000000000:ℚ) (6228216970375,6232452966405), powerIntervalFromScaled (509509410059212769/500000000000000000:ℚ) (10278230942830,10278636556311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12539286422005,12552308816992), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (361409222255551791/500000000000000000:ℚ) (6228216970375,6232452966405), powerIntervalFromScaled (500725678899862769/500000000000000000:ℚ) (10021147785935,10021178228208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18440487331544,18492325681598), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (26641574444801791/500000000000000000:ℚ) (138821521862,139676735265), powerIntervalFromScaled (205665633422912769/500000000000000000:ℚ) (2736626003589,2741722904474)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T36Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T36Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T36Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4395403481190,4411932816413), powerIntervalFromScaled (281975899/377904000:ℚ) (5266217567408,5281660630609)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (264083031530562769/500000000000000000:ℚ) (3940950623781,3946223479662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2654908779205,2671034601807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (346238994330401391/1000000000000000000:ℚ) (2128533817805,2133267779259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4395403481190,4411932816413), powerIntervalFromScaled (829583349/1070728000:ℚ) (5718815664441,5733427028089)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (286671351404562769/500000000000000000:ℚ) (4442169808963,4447348673075)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (281975899/377904000:ℚ) (5266217567408,5281660630609), powerIntervalFromScaled (2586672551/3212184000:ℚ) (6223158717745,6236651363512)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (353933366791602759/1000000000000000000:ℚ) (2197884000534,2202670791546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2654908779205,2671034601807), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515)⟩,⟨powerIntervalFromScaled (77850711665510057/500000000000000000:ℚ) (663413940213,666003344890), powerIntervalFromScaled (615064245611902759/1000000000000000000:ℚ) (4921471955003,4926484719146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5718815664441,5733427028089), powerIntervalFromScaled (461763727/535364000:ℚ) (7233320768814,7244026297586)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (308673557088302759/1000000000000000000:ℚ) (1800216971870,1804654804523)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/3212184000:ℚ) (6223158717745,6236651363512), powerIntervalFromScaled (10726445023/12848736000:ℚ) (6734322921395,6746491594442)⟩,⟨powerIntervalFromScaled (25523375635486771/125000000000000000:ℚ) (985206406397,988490356255), powerIntervalFromScaled (11679851367825529/31250000000000000:ℚ) (2379723067690,2384633691141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4261068858820,4277699259538)⟩,⟨powerIntervalFromScaled (56383279821786771/125000000000000000:ℚ) (3130653231679,3135878234795), powerIntervalFromScaled (9813760078026827/15625000000000000:ℚ) (5074133962213,5079079423431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7233320768814,7244026297586), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8063477684192,8071406621913)⟩,⟨powerIntervalFromScaled (8961937792099271/125000000000000000:ℚ) (214036678047,215221413376), powerIntervalFromScaled (1065386869779363/3906250000000000:ℚ) (1502850548261,1506945941321)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (10726445023/12848736000:ℚ) (6734322921395,6746491594442), powerIntervalFromScaled (4366528973/5139494400:ℚ) (6998144863261,7009560180871)⟩,⟨powerIntervalFromScaled (58763557829378207/200000000000000000:ℚ) (1675240673548,1679543931405), powerIntervalFromScaled (365967756667016351/1000000000000000000:ℚ) (2307741916930,2312605997222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4261068858820,4277699259538), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4569080694263,4585451678343)⟩,⟨powerIntervalFromScaled (107245727879938207/200000000000000000:ℚ) (4029012658141,4034275316973), powerIntervalFromScaled (613293162924516351/1000000000000000000:ℚ) (4900813543286,4905834897428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8063477684192,8071406621913), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8496987489270,8503309169824)⟩,⟨powerIntervalFromScaled (28888578050318207/200000000000000000:ℚ) (594614776434,597029500248), powerIntervalFromScaled (233052280387316351/1000000000000000000:ℚ) (1194797612668,1198448215732)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (4366528973/5139494400:ℚ) (6998144863261,7009560180871), powerIntervalFromScaled (44045044549/51394944000:ℚ) (7132123872643,7143139159614)⟩,⟨powerIntervalFromScaled (162026595938770491/500000000000000000:ℚ) (1932539455435,1937106187977), powerIntervalFromScaled (357778038996027123/1000000000000000000:ℚ) (2232797370707,2237609561660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4569080694263,4585451678343), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4727475300989,4743675576238)⟩,⟨powerIntervalFromScaled (281999775107570491/500000000000000000:ℚ) (4336970265640,4342175915030), powerIntervalFromScaled (600684455895827123/1000000000000000000:ℚ) (4754534928292,4759613499755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8496987489270,8503309169824), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8718374928395,8723836659458)⟩,⟨powerIntervalFromScaled (82991720946570491/500000000000000000:ℚ) (728276522979,731021173227), powerIntervalFromScaled (207893776395127123/1000000000000000000:ℚ) (1011404169772,1014737203747)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (44045044549/51394944000:ℚ) (7132123872643,7143139159614), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7267484608312,7278084103744)⟩,⟨powerIntervalFromScaled (20555578553345377/62500000000000000:ℚ) (1974753293982,1979358364330), powerIntervalFromScaled (360317651073785881/1000000000000000000:ℚ) (2255954206638,2260782811018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4727475300989,4743675576238), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (35388549083170377/62500000000000000:ℚ) (4361863492516,4367063131327), powerIntervalFromScaled (600782508239185881/1000000000000000000:ℚ) (4755667084914,4760745238083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8718374928395,8723836659458), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8942859953692,8947423595406)⟩,⟨powerIntervalFromScaled (10122206730457877/62500000000000000:ℚ) (702639283002,705323608782), powerIntervalFromScaled (201692545498585881/1000000000000000000:ℚ) (967698873936,970949464619)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7267484608312,7278084103744), powerIntervalFromScaled (17845870711/20557977600:ℚ) (7335683829011,7346069473560)⟩,⟨powerIntervalFromScaled (338167046091531759/1000000000000000000:ℚ) (2056536680644,2061212358808), powerIntervalFromScaled (11060004727823533/31250000000000000:ℚ) (2197764289603,2202550992160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (37350239243/51394944000:ℚ) (4970577502910,4986468959714)⟩,⟨powerIntervalFromScaled (574127097476131759/1000000000000000000:ℚ) (4451037740794,4456214182365), powerIntervalFromScaled (9246685657513329/15625000000000000:ℚ) (4652164789483,4657279572415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8942859953692,8947423595406), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9056266201076,9060366357992)⟩,⟨powerIntervalFromScaled (166737357648331759/1000000000000000000:ℚ) (733106853168,735862722358), powerIntervalFromScaled (5824456773511033/31250000000000000:ℚ) (862440186813,865480301722)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (17845870711/20557977600:ℚ) (7335683829011,7346069473560), powerIntervalFromScaled (2635562011/3023232000:ℚ) (7404229325934,7414397125744)⟩,⟨powerIntervalFromScaled (169270862482995133/500000000000000000:ℚ) (2059861326089,2064539774441), powerIntervalFromScaled (70738840201875327/200000000000000000:ℚ) (2195717865090,2200503054084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37350239243/51394944000:ℚ) (4970577502910,4986468959714), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5053085257013,5068859442188)⟩,⟨powerIntervalFromScaled (286547746660795133/500000000000000000:ℚ) (4439376148166,4444555770189), powerIntervalFromScaled (118040966723895327/200000000000000000:ℚ) (4634022704729,4639143569792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9056266201076,9060366357992), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9170449404902,9174076377266)⟩,⟨powerIntervalFromScaled (81286899906895133/500000000000000000:ℚ) (706556900326,709250530216), powerIntervalFromScaled (36327192760575327/200000000000000000:ℚ) (830588998212,833561877082)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (13/64:ℚ) (304790761177,309687848398)⟩ ![
    ⟨⟨powerIntervalFromScaled (2635562011/3023232000:ℚ) (7404229325934,7414397125744), powerIntervalFromScaled (29996287731/34263296000:ℚ) (7473121378610,7483067322054)⟩,⟨powerIntervalFromScaled (84584183143693289/250000000000000000:ℚ) (2058042153835,2062719087358), powerIntervalFromScaled (352896118059430887/1000000000000000000:ℚ) (2188494453762,2193274278291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5053085257013,5068859442188), powerIntervalFromScaled (37913903873/51394944000:ℚ) (5136331616915,5151981255310)⟩,⟨powerIntervalFromScaled (142861334812293289/250000000000000000:ℚ) (4420742280012,4425926892707), powerIntervalFromScaled (588010524951530887/1000000000000000000:ℚ) (4608912341201,4614041456210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9170449404902,9174076377266), powerIntervalFromScaled (16561377259/17131648000:ℚ) (9285410410203,9288554443770)⟩,⟨powerIntervalFromScaled (39447005100793289/250000000000000000:ℚ) (676422549406,679043794083), powerIntervalFromScaled (176274110162630887/1000000000000000000:ℚ) (795066497426,797962313523)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (304790761177,309687848398), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (29996287731/34263296000:ℚ) (7473121378610,7483067322054), powerIntervalFromScaled (22592154503/25697472000:ℚ) (7542360265610,7552080323338)⟩,⟨powerIntervalFromScaled (168779389345102969/500000000000000000:ℚ) (2051142927315,2055814094815), powerIntervalFromScaled (351533395352529659/1000000000000000000:ℚ) (2176177831971,2180948430492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37913903873/51394944000:ℚ) (5136331616915,5151981255310), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5220317630443,5235835381942)⟩,⟨powerIntervalFromScaled (284591636414902969/500000000000000000:ℚ) (4395238666502,4400429926917), powerIntervalFromScaled (585212371522029659/1000000000000000000:ℚ) (4576954250456,4582093581060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16561377259/17131648000:ℚ) (9285410410203,9288554443770), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9401150058115,9403801344353)⟩,⟨powerIntervalFromScaled (76193338294352969/500000000000000000:ℚ) (642912755569,645451233141), powerIntervalFromScaled (170304492193229659/1000000000000000000:ℚ) (756097021749,758905665257)⟩⟩]))

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (11/64:ℚ) (211405283672,215161077428)⟩ ![
    ⟨⟨powerIntervalFromScaled (22592154503/25697472000:ℚ) (7542360265610,7552080323338), powerIntervalFromScaled (90748372831/102789888000:ℚ) (7611946264553,7621436389543)⟩,⟨powerIntervalFromScaled (33621498064305459/100000000000000000:ℚ) (2039242730437,2043903873920), powerIntervalFromScaled (43701751375574029/125000000000000000:ℚ) (2158867092415,2163624554522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5220317630443,5235835381942), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5305044339133,5320422798975)⟩,⟨powerIntervalFromScaled (56631633969985459/100000000000000000:ℚ) (4362982254740,4368181618624), powerIntervalFromScaled (72727284315161529/125000000000000000:ℚ) (4538283798347,4543435061682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9401150058115,9403801344353), powerIntervalFromScaled (16749265469/17131648000:ℚ) (9517669185921,9519817862216)⟩,⟨powerIntervalFromScaled (14637683337575459/100000000000000000:ℚ) (606263605517,608708677228), powerIntervalFromScaled (20466878969261529/125000000000000000:ℚ) (713930782189,716641839944)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (211405283672,215161077428), powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139)⟩ ![
    ⟨⟨powerIntervalFromScaled (90748372831/102789888000:ℚ) (7611946264553,7621436389543), powerIntervalFromScaled (607520851/685265920:ℚ) (7681879652115,7691135779721)⟩,⟨powerIntervalFromScaled (83578230621855467/250000000000000000:ℚ) (2022436054607,2027082871004), powerIntervalFromScaled (347146504457075853/1000000000000000000:ℚ) (2136676876427,2141417207334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5305044339133,5320422798975), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5390512778311,5405744477405)⟩,⟨powerIntervalFromScaled (140713013179755467/250000000000000000:ℚ) (4324104747637,4329313423137), powerIntervalFromScaled (577836696999075853/1000000000000000000:ℚ) (4493051666436,4498216286770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16749265469/17131648000:ℚ) (9517669185921,9519817862216), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9634968627083,9636604776944)⟩,⟨powerIntervalFromScaled (34941505691280467/250000000000000000:ℚ) (566740169047,569080926812), powerIntervalFromScaled (156574212320275853/1000000000000000000:ℚ) (668845559657,671448303059)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139), powerIntervalFromScaled (9/64:ℚ) (136225042680,138923695457)⟩ ![
    ⟨⟨powerIntervalFromScaled (607520851/685265920:ℚ) (7681879652115,7691135779721), powerIntervalFromScaled (91507882469/102789888000:ℚ) (7752160704036,7761178752039)⟩,⟨powerIntervalFromScaled (331860728658992109/1000000000000000000:ℚ) (2000833016264,2005461121793), powerIntervalFromScaled (8603501823762977/25000000000000000:ℚ) (2109737773635,2114456861722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5390512778311,5405744477405), powerIntervalFromScaled (39041233133/51394944000:ℚ) (5476723977183,5491801382413)⟩,⟨powerIntervalFromScaled (558798465621592109/1000000000000000000:ℚ) (4278753087689,4283971991015), powerIntervalFromScaled (14331919008272977/25000000000000000:ℚ) (4441424553272,4446603619817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9634968627083,9636604776944), powerIntervalFromScaled (16937153679/17131648000:ℚ) (9753049211289,9754162864545)⟩,⟨powerIntervalFromScaled (132562317408392109/1000000000000000000:ℚ) (524638907365,526864171967), powerIntervalFromScaled (3720779386342977/25000000000000000:ℚ) (621148879572,623632262720)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/64:ℚ) (136225042680,138923695457), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (91507882469/102789888000:ℚ) (7752160704036,7761178752039), powerIntervalFromScaled (11485954661/12848736000:ℚ) (7822789695128,7831565563781)⟩,⟨powerIntervalFromScaled (328867157408909567/1000000000000000000:ℚ) (1974559737174,1979164634718), powerIntervalFromScaled (340604696531774121/1000000000000000000:ℚ) (2078196943866,2082890531768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39041233133/51394944000:ℚ) (5476723977183,5491801382413), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5563678958908,5578594473444)⟩,⟨powerIntervalFromScaled (554164266442609567/1000000000000000000:ℚ) (4227090132707,4232319845947), powerIntervalFromScaled (568148369217074121/1000000000000000000:ℚ) (4383586151922,4388780379025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16937153679/17131648000:ℚ) (9753049211289,9754162864545), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871911764485,9872492897485)⟩,⟨powerIntervalFromScaled (124774424038509567/1000000000000000000:ℚ) (480290810660,482389143729), powerIntervalFromScaled (140515845806474121/1000000000000000000:ℚ) (571180806714,573533477563)⟩⟩]))

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (7/64:ℚ) (78565262265,80323270638)⟩ ![
    ⟨⟨powerIntervalFromScaled (11485954661/12848736000:ℚ) (7822789695128,7831565563781), powerIntervalFromScaled (30755797369/34263296000:ℚ) (7893766899278,7902296471359)⟩,⟨powerIntervalFromScaled (10166928811933677/31250000000000000:ℚ) (1943758939126,1948335989119), powerIntervalFromScaled (67310260885367643/200000000000000000:ℚ) (2042219050836,2046882710730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5563678958908,5578594473444), powerIntervalFromScaled (39604897763/51394944000:ℚ) (5651378740681,5666124704278)⟩,⟨powerIntervalFromScaled (8577482792030901/15625000000000000:ℚ) (4169295596194,4174536327520), powerIntervalFromScaled (112492475609767643/200000000000000000:ℚ) (4319738525985,4324948215987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871911764485,9872492897485), powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991557108914,9991595644726)⟩,⟨powerIntervalFromScaled (1818934447580901/15625000000000000:ℚ) (434065519700,436025253916), powerIntervalFromScaled (26327819498227643/200000000000000000:ℚ) (519317566847,521527895306)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/64:ℚ) (78565262265,80323270638), powerIntervalFromScaled (3/32:ℚ) (56055353450,57398082291)⟩ ![
    ⟨⟨powerIntervalFromScaled (30755797369/34263296000:ℚ) (7893766899278,7902296471359), powerIntervalFromScaled (46323573463/51394944000:ℚ) (7965092589461,7973371730314)⟩,⟨powerIntervalFromScaled (160647426031011689/500000000000000000:ℚ) (1908590837650,1913135233136), powerIntervalFromScaled (6639840078379939/20000000000000000:ℚ) (2001987659709,2006616773747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39604897763/51394944000:ℚ) (5651378740681,5666124704278), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5739824333809,5754393023107)⟩,⟨powerIntervalFromScaled (271596361391361689/500000000000000000:ℚ) (4105567368918,4110818915504), powerIntervalFromScaled (11124616395573939/20000000000000000:ℚ) (4250104088874,4255329097999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991557108914,9991595644726), powerIntervalFromScaled (8609492997/8565824000:ℚ) (10111471871756,10111986063158)⟩,⟨powerIntervalFromScaled (53716709388811689/500000000000000000:ℚ) (386107223365,387915643706), powerIntervalFromScaled (2444259659107939/20000000000000000:ℚ) (465976304362,468032432983)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (56055353450,57398082291), powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837)⟩ ![
    ⟨⟨powerIntervalFromScaled (46323573463/51394944000:ℚ) (7965092589461,7973371730314), powerIntervalFromScaled (7783888047/8565824000:ℚ) (8108790515279,8116556320234)⟩,⟨powerIntervalFromScaled (309561643634726221/1000000000000000000:ℚ) (1807777248465,1812222812987), powerIntervalFromScaled (328579581651012827/1000000000000000000:ℚ) (1972041564266,1976644211151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5739824333809,5754393023107), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5918956970361,5933147690007)⟩,⟨powerIntervalFromScaled (527902506657426221/1000000000000000000:ℚ) (3938082321040,3943355461882), powerIntervalFromScaled (551106407216212827/1000000000000000000:ℚ) (4193108787336,4198345117277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8609492997/8565824000:ℚ) (10111471871756,10111986063158), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10353547810018,10355198057277)⟩,⟨powerIntervalFromScaled (85697469930426221/1000000000000000000:ℚ) (277653901415,279086466238), powerIntervalFromScaled (113941653421512827/1000000000000000000:ℚ) (420695702520,422614059149)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23066262917,23714743837), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7783888047/8565824000:ℚ) (8108790515279,8116556320234), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (284308825479445347/1000000000000000000:ℚ) (1596744584425,1600956523463), powerIntervalFromScaled (158405474236162769/500000000000000000:ℚ) (1869861498537,1874368854459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5918956970361,5933147690007), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (495060192411245347/1000000000000000000:ℚ) (3585856217056,3591140843720), powerIntervalFromScaled (267897151482062769/500000000000000000:ℚ) (4024253119963,4029516401112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10353547810018,10355198057277), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (39909613833045347/1000000000000000000:ℚ) (91068874333,91685390696), powerIntervalFromScaled (46167609499212769/500000000000000000:ℚ) (309574561151,311123201354)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (4081821433/4282912000:ℚ) (9000394028829,9004723344243)⟩,⟨powerIntervalFromScaled (2272176655757/10000000000000:ℚ) (1151415429219,1154994818436), powerIntervalFromScaled (9367831871003823/31250000000000000:ℚ) (1724979945448,1729338314621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7056925768686,7068167004680)⟩,⟨powerIntervalFromScaled (105218324883/250000000000:ℚ) (2829721851041,2834855964704), powerIntervalFromScaled (7987297605987849/15625000000000000:ℚ) (3757516256902,3762801205640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11871375130685,11880720433509)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (603820433509/10000000000000:ℚ) (166606216766,167588688831)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/4282912000:ℚ) (9000394028829,9004723344243), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9622966089024,9624654982105)⟩,⟨powerIntervalFromScaled (177093734854125879/1000000000000000000:ℚ) (800464873060,803372545132), powerIntervalFromScaled (282566603669568241/1000000000000000000:ℚ) (1582491538601,1586686308966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7056925768686,7068167004680), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758)⟩,⟨powerIntervalFromScaled (351070715088825879/1000000000000000000:ℚ) (2172000988117,2176768435174), powerIntervalFromScaled (476913429683868241/1000000000000000000:ℚ) (3395742573562,3401013042734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11871375130685,11880720433509), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801)⟩,⟨powerIntervalFromScaled (4531506516031759/1000000000000000000:ℚ) (3811751144,3855083193), powerIntervalFromScaled (156569670815474121/1000000000000000000:ℚ) (668817260524,671419934595)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9622966089024,9624654982105), powerIntervalFromScaled (50880631291/51394944000:ℚ) (9782149270728,9783133157469)⟩,⟨powerIntervalFromScaled (203536645915014119/1000000000000000000:ℚ) (980632308476,983907586283), powerIntervalFromScaled (14774107741854623/62500000000000000:ℚ) (1219808176447,1223498800513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758), powerIntervalFromScaled (23325352819/25697472000:ℚ) (8088794944925,8096632879238)⟩,⟨powerIntervalFromScaled (372186673738114119/1000000000000000000:ℚ) (2365168640750,2370070108711), powerIntervalFromScaled (25690803877517123/62500000000000000:ℚ) (2733924511827,2739020265671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801), powerIntervalFromScaled (9736822257/8565824000:ℚ) (13222477840530,13239431252333)⟩,⟨powerIntervalFromScaled (5994522119389127/62500000000000000:ℚ) (327223530946,328834279004), powerIntervalFromScaled (142093163571385881/1000000000000000000:ℚ) (580557561681,582935225115)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (50880631291/51394944000:ℚ) (9782149270728,9783133157469), powerIntervalFromScaled (100510561/100774400:ℚ) (9942752577706,9943013235214)⟩,⟨powerIntervalFromScaled (203486151156472877/1000000000000000000:ℚ) (980277449498,983552053246), powerIntervalFromScaled (119398982544129509/500000000000000000:ℚ) (1238008331377,1241727614164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23325352819/25697472000:ℚ) (8088794944925,8096632879238), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8304372690755,8311421234801)⟩,⟨powerIntervalFromScaled (366645351197772877/1000000000000000000:ℚ) (2313977387867,2318845626232), powerIntervalFromScaled (204066698834279509/500000000000000000:ℚ) (2705646185710,2710729701806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9736822257/8565824000:ℚ) (13222477840530,13239431252333), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13502175138827,13520785384009)⟩,⟨powerIntervalFromScaled (52617445945970491/500000000000000000:ℚ) (374635725913,376406718190), powerIntervalFromScaled (154291063723027123/1000000000000000000:ℚ) (654666362493,657234150477)⟩⟩])

private theorem secondRLRLLChecked : secondRLRLL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) false)=true :=
  by decide +kernel

private def secondRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (100510561/100774400:ℚ) (9942752577706,9943013235214), powerIntervalFromScaled (51640140929/51394944000:ℚ) (10104297093007,10104778017786)⟩,⟨powerIntervalFromScaled (205502149414883649/1000000000000000000:ℚ) (994476487297,997777918788), powerIntervalFromScaled (243365652749966591/1000000000000000000:ℚ) (1272702349899,1276475202068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8304372690755,8311421234801), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8523034975673,8529256827114)⟩,⟨powerIntervalFromScaled (363054268482083649/1000000000000000000:ℚ) (2280991322209,2285837288563), powerIntervalFromScaled (407203641445066591/1000000000000000000:ℚ) (2696659873130,2701739411614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13502175138827,13520785384009), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13785044239112,13805357299062)⟩,⟨powerIntervalFromScaled (112576603362133409/1000000000000000000:ℚ) (413363960373,415259367735), powerIntervalFromScaled (164555778712716351/1000000000000000000:ℚ) (719157065820,721880409233)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (51640140929/51394944000:ℚ) (10104297093007,10104778017786), powerIntervalFromScaled (34553345559/34263296000:ℚ) (10185466023082,10186324661891)⟩,⟨powerIntervalFromScaled (217840590342642963/1000000000000000000:ℚ) (1082761369268,1086223218111), powerIntervalFromScaled (238399314198880289/1000000000000000000:ℚ) (1234994701313,1238709265449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8523034975673,8529256827114), powerIntervalFromScaled (48059867213/51394944000:ℚ) (8633524998893,8639319375942)⟩,⟨powerIntervalFromScaled (372541118937542963/1000000000000000000:ℚ) (2368455006170,2373358552645), powerIntervalFromScaled (396525525932280289/1000000000000000000:ℚ) (2594130744256,2599161818890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13785044239112,13805357299062), powerIntervalFromScaled (19943365039/17131648000:ℚ) (13927669914977,13948851745853)⟩,⟨powerIntervalFromScaled (129675400411619711/1000000000000000000:ℚ) (508055949631,510234408637), powerIntervalFromScaled (158412118053557037/1000000000000000000:ℚ) (680328805805,682959540853)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (34553345559/34263296000:ℚ) (10185466023082,10186324661891), powerIntervalFromScaled (13004973937/12848736000:ℚ) (10266986597152,10268227586769)⟩,⟨powerIntervalFromScaled (55193215888019319/250000000000000000:ℚ) (1104087128879,1107586141301), powerIntervalFromScaled (48411918091561793/200000000000000000:ℚ) (1262751351347,1266508979415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48059867213/51394944000:ℚ) (8633524998893,8639319375942), powerIntervalFromScaled (355453673/377904000:ℚ) (8744788762879,8750146172731)⟩,⟨powerIntervalFromScaled (93145251238969319/250000000000000000:ℚ) (2368824913467,2373728693486), powerIntervalFromScaled (79450738575341793/200000000000000000:ℚ) (2601082669875,2606117212014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/17131648000:ℚ) (13927669914977,13948851745853), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14071090576030,14093152817500)⟩,⟨powerIntervalFromScaled (26432159746338207/200000000000000000:ℚ) (522322500682,524541273104), powerIntervalFromScaled (40429914880255681/250000000000000000:ℚ) (701148457075,703829233982)⟩⟩]))

private theorem secondRLRLRChecked : secondRLRLR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split secondRLRLL secondRLRLR

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRLRLLChecked secondRLRLRChecked

private def secondRLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (49/128:ℚ) (1221067245670,1232848527055)⟩ ![
    ⟨⟨powerIntervalFromScaled (13004973937/12848736000:ℚ) (10266986597152,10268227586769), powerIntervalFromScaled (69486445937/68526592000:ℚ) (10307878823066,10309312731910)⟩,⟨powerIntervalFromScaled (1784200088000649/7812500000000000:ℚ) (1159999750650,1163593415241), powerIntervalFromScaled (48003687166453059/200000000000000000:ℚ) (1247248912187,1250982597935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8744788762879,8750146172731), powerIntervalFromScaled (96965231371/102789888000:ℚ) (8800711066587,8805846415755)⟩,⟨powerIntervalFromScaled (11835132589986971/31250000000000000:ℚ) (2426014197892,2430953094313), powerIntervalFromScaled (78447643851913059/200000000000000000:ℚ) (2553318033095,2558328208857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14071090576030,14093152817500), powerIntervalFromScaled (40168562393/34263296000:ℚ) (14143099236344,14165606062926)⟩,⟨powerIntervalFromScaled (28078392411106941/200000000000000000:ℚ) (570446385125,572797089151), powerIntervalFromScaled (1228529076855601/7812500000000000:ℚ) (673071487776,675684565076)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/128:ℚ) (1221067245670,1232848527055), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (69486445937/68526592000:ℚ) (10307878823066,10309312731910), powerIntervalFromScaled (20883909263/20557977600:ℚ) (10348859046751,10350487040047)⟩,⟨powerIntervalFromScaled (23033982822226023/100000000000000000:ℚ) (1174566937688,1178184618187), powerIntervalFromScaled (121094533535554387/500000000000000000:ℚ) (1263736747307,1267495887955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96965231371/102789888000:ℚ) (8800711066587,8805846415755), powerIntervalFromScaled (48623531843/51394944000:ℚ) (8856827127692,8861738022260)⟩,⟨powerIntervalFromScaled (37921473000096023/100000000000000000:ℚ) (2430598755366,2435540382405), powerIntervalFromScaled (196452921359504387/500000000000000000:ℚ) (2559660039509,2564673523935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40168562393/34263296000:ℚ) (14143099236344,14165606062926), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14215306895042,14238261234563)⟩,⟨powerIntervalFromScaled (70666487128345613/500000000000000000:ℚ) (576032434961,578398064669), powerIntervalFromScaled (15843759122933977/100000000000000000:ℚ) (680488393791,683119515876)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (51/128:ℚ) (1332873250361,1345195017530)⟩ ![
    ⟨⟨powerIntervalFromScaled (20883909263/20557977600:ℚ) (10348859046751,10350487040047), powerIntervalFromScaled (209218847449/205579776000:ℚ) (10389927297039,10391750542018)⟩,⟨powerIntervalFromScaled (232442586116943601/1000000000000000000:ℚ) (1190240781493,1193884012247), powerIntervalFromScaled (24450039225674057/100000000000000000:ℚ) (1281367940575,1285153959116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48623531843/51394944000:ℚ) (8856827127692,8861738022260), powerIntervalFromScaled (97528896001/102789888000:ℚ) (8913137053070,8917821092243)⟩,⟨powerIntervalFromScaled (379835531094443601/1000000000000000000:ℚ) (2436405251754,2441350319381), powerIntervalFromScaled (39370358416264057/100000000000000000:ℚ) (2567244570033,2572261981718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14215306895042,14238261234563), powerIntervalFromScaled (2373908859/2015488000:ℚ) (14287713635816,14311118422053)⟩,⟨powerIntervalFromScaled (14214439257235943/100000000000000000:ℚ) (580862909290,583241382905), powerIntervalFromScaled (159494201886556399/1000000000000000000:ℚ) (687118356507,689765510264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/128:ℚ) (1332873250361,1345195017530), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (209218847449/205579776000:ℚ) (10389927297039,10391750542018), powerIntervalFromScaled (17466550189/17131648000:ℚ) (10431083602723,10433103268618)⟩,⟨powerIntervalFromScaled (234686456708159609/1000000000000000000:ℚ) (1207038349220,1210708632582), powerIntervalFromScaled (61738235587953249/250000000000000000:ℚ) (1300160201103,1303974483530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528896001/102789888000:ℚ) (8913137053070,8917821092243), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8969640949345,8974095725465)⟩,⟨powerIntervalFromScaled (380587211023459609/1000000000000000000:ℚ) (2443441716673,2448390927053), powerIntervalFromScaled (98657991687178249/250000000000000000:ℚ) (2576080051278,2581101997374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2373908859/2015488000:ℚ) (14287713635816,14311118422053), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14360319542201,14384177714872)⟩,⟨powerIntervalFromScaled (35706422881471751/250000000000000000:ℚ) (584928550164,587317789201), powerIntervalFromScaled (160420987917240391/1000000000000000000:ℚ) (692950316981,695611496636)⟩⟩]))

private theorem secondRLRRLLChecked : secondRLRRLL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (53/128:ℚ) (1450021096574,1462863021562)⟩ ![
    ⟨⟨powerIntervalFromScaled (17466550189/17131648000:ℚ) (10431083602723,10433103268618), powerIntervalFromScaled (209978357087/205579776000:ℚ) (10472327992549,10474545250594)⟩,⟨powerIntervalFromScaled (14817000157626349/62500000000000000:ℚ) (1224977459938,1228676263231), powerIntervalFromScaled (124773619903112589/500000000000000000:ℚ) (1320131956713,1323975848974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8969640949345,8974095725465), powerIntervalFromScaled (98092560631/102789888000:ℚ) (9026338922892,9030562021450)⟩,⟨powerIntervalFromScaled (23841895339776349/62500000000000000:ℚ) (2451716685514,2456670730579), powerIntervalFromScaled (197845752572012589/500000000000000000:ℚ) (2586175407408,2591202481208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14360319542201,14384177714872), powerIntervalFromScaled (40544338813/34263296000:ℚ) (14433124697569,14457439202325)⟩,⟨powerIntervalFromScaled (71688177070787411/500000000000000000:ℚ) (588221129954,590619057594), powerIntervalFromScaled (10076087040692401/62500000000000000:ℚ) (697974195765,700647401214)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/128:ℚ) (1450021096574,1462863021562), powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721)⟩ ![
    ⟨⟨powerIntervalFromScaled (209978357087/205579776000:ℚ) (10472327992549,10474545250594), powerIntervalFromScaled (105179055953/102789888000:ℚ) (10513660495223,10516076518651)⟩,⟨powerIntervalFromScaled (119799888587226703/500000000000000000:ℚ) (1244076676833,1247805429267), powerIntervalFromScaled (252283798854054449/1000000000000000000:ℚ) (1341302345091,1345177149996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98092560631/102789888000:ℚ) (9026338922892,9030562021450), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9083231079838,9087220079487)⟩,⟨powerIntervalFromScaled (191242710545426703/500000000000000000:ℚ) (2461239207188,2466198766176), powerIntervalFromScaled (396882705819754449/1000000000000000000:ℚ) (2597540066364,2602572844851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40544338813/34263296000:ℚ) (14433124697569,14457439202325), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14506129185136,14530902973549)⟩,⟨powerIntervalFromScaled (143795871647945551/1000000000000000000:ℚ) (590733450247,593137989650), powerIntervalFromScaled (80941434157673297/500000000000000000:ℚ) (702180889993,704864125066)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721), powerIntervalFromScaled (55/128:ℚ) (1572549976536,1585889520304)⟩ ![
    ⟨⟨powerIntervalFromScaled (105179055953/102789888000:ℚ) (10513660495223,10516076518651), powerIntervalFromScaled (2809838223/2741063680:ℚ) (10555081139409,10557697103445)⟩,⟨powerIntervalFromScaled (242270325680425489/1000000000000000000:ℚ) (1264355298301,1268115387858), powerIntervalFromScaled (15947695362053861/62500000000000000:ℚ) (1363691203977,1367598178077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9083231079838,9087220079487), powerIntervalFromScaled (98656225261/102789888000:ℚ) (9140317526064,9144069998633)⟩,⟨powerIntervalFromScaled (383633036161625489/1000000000000000000:ℚ) (2472018851014,2476984587983), powerIntervalFromScaled (24887879208210111/62500000000000000:ℚ) (2610183965260,2615223006638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14506129185136,14530902973549), powerIntervalFromScaled (40732227023/34263296000:ℚ) (14579333087959,14604569117516)⟩,⟨powerIntervalFromScaled (9005233949902389/62500000000000000:ℚ) (592459343030,594868415611), powerIntervalFromScaled (162416875726674511/1000000000000000000:ℚ) (705562272401,708253543077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/128:ℚ) (1572549976536,1585889520304), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (2809838223/2741063680:ℚ) (10555081139409,10557697103445), powerIntervalFromScaled (26389702693/25697472000:ℚ) (10596589953726,10599407035591)⟩,⟨powerIntervalFromScaled (30635523093111023/125000000000000000:ℚ) (1285833348005,1289626118280), powerIntervalFromScaled (51637143849892551/200000000000000000:ℚ) (1387319060520,1391259410957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98656225261/102789888000:ℚ) (9140317526064,9144069998633), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9197598367205,9201111877710)⟩,⟨powerIntervalFromScaled (48114212566623523/125000000000000000:ℚ) (2484065712740,2489038274056), powerIntervalFromScaled (79932416116792551/200000000000000000:ℚ) (2624117555007,2629163396204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40732227023/34263296000:ℚ) (14579333087959,14604569117516), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14652736488939,14678437723029)⟩,⟨powerIntervalFromScaled (28847895121107449/200000000000000000:ℚ) (593393674163,595805197809), powerIntervalFromScaled (20352360499863977/125000000000000000:ℚ) (708111192270,710808504839)⟩⟩]))

private theorem secondRLRRLRChecked : secondRLRRLR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split secondRLRRLL secondRLRRLR

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRLRRLLChecked secondRLRRLRChecked

private def secondRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (57/128:ℚ) (1700497901757,1714310367257)⟩ ![
    ⟨⟨powerIntervalFromScaled (26389702693/25697472000:ℚ) (10596589953726,10599407035591), powerIntervalFromScaled (12441022139/12092928000:ℚ) (10638186966752,10641206345658)⟩,⟨powerIntervalFromScaled (124020941519834299/500000000000000000:ℚ) (1308531564019,1312358311025), powerIntervalFromScaled (261352070432604633/1000000000000000000:ℚ) (1412207119881,1416182001199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9197598367205,9201111877710), powerIntervalFromScaled (99219889891/102789888000:ℚ) (9255073708652,9258345815310)⟩,⟨powerIntervalFromScaled (193163968037234299/500000000000000000:ℚ) (2497390419722,2502370431513), powerIntervalFromScaled (401251229084704633/1000000000000000000:ℚ) (2639351804166,2644404958311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14652736488939,14678437723029), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14726339470817,14752508878727)⟩,⟨powerIntervalFromScaled (144262583088695367/1000000000000000000:ℚ) (593532349109,595944236365), powerIntervalFromScaled (81544185133615701/500000000000000000:ℚ) (709821478256,712522837436)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1700497901757,1714310367257), powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457)⟩ ![
    ⟨⟨powerIntervalFromScaled (12441022139/12092928000:ℚ) (10638186966752,10641206345658), powerIntervalFromScaled (35312855197/34263296000:ℚ) (10679872207024,10683095064170)⟩,⟨powerIntervalFromScaled (251143941466235133/1000000000000000000:ℚ) (1332471387130,1336333356071), powerIntervalFromScaled (264662663372200433/1000000000000000000:ℚ) (1438377253164,1442387764092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99219889891/102789888000:ℚ) (9255073708652,9258345815310), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9312743655553,9315771909796)⟩,⟨powerIntervalFromScaled (387876256903635133/1000000000000000000:ℚ) (2512004135280,2516992200870), powerIntervalFromScaled (402973989182200433/1000000000000000000:ℚ) (2655898202050,2660959155930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14726339470817,14752508878727), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14800142116183,14826782673084)⟩,⟨powerIntervalFromScaled (144152587034299567/1000000000000000000:ℚ) (592872320961,595282477183), powerIntervalFromScaled (163224819425164867/1000000000000000000:ℚ) (710687943103,713391350112)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457), powerIntervalFromScaled (59/128:ℚ) (1833901779695,1848160361881)⟩ ![
    ⟨⟨powerIntervalFromScaled (35312855197/34263296000:ℚ) (10679872207024,10683095064170), powerIntervalFromScaled (212256886001/205579776000:ℚ) (10721645703036,10725073221607)⟩,⟨powerIntervalFromScaled (254390873405380821/1000000000000000000:ℚ) (1357674948426,1361573330431), powerIntervalFromScaled (268117975146558489/1000000000000000000:ℚ) (1465851984755,1469899164964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9312743655553,9315771909796), powerIntervalFromScaled (99783554521/102789888000:ℚ) (9370608312814,9373390259300)⟩,⟨powerIntervalFromScaled (389559169636080821/1000000000000000000:ℚ) (2527918562260,2532915259578), powerIntervalFromScaled (404830830293658489/1000000000000000000:ℚ) (2673768761098,2678837972588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14800142116183,14826782673084), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14874144507467,14901259194409)⟩,⟨powerIntervalFromScaled (143909015769341511/1000000000000000000:ℚ) (591411600806,593817922284), powerIntervalFromScaled (163227723874819179/1000000000000000000:ℚ) (710706390241,713409840832)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1833901779695,1848160361881), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (212256886001/205579776000:ℚ) (10721645703036,10725073221607), powerIntervalFromScaled (10631832041/10278988800:ℚ) (10763507483240,10767140848405)⟩,⟨powerIntervalFromScaled (51556636990785091/200000000000000000:ℚ) (1384165056229,1388100985052), powerIntervalFromScaled (135859238050000539/500000000000000000:ℚ) (1494654479187,1498739306014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99783554521/102789888000:ℚ) (9370608312814,9373390259300), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9428667785102,9431200961728)⟩,⟨powerIntervalFromScaled (78275434724325091/200000000000000000:ℚ) (2545145945801,2550151824758), powerIntervalFromScaled (203411107561100539/500000000000000000:ℚ) (2692976018549,2698053914025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14874144507467,14901259194409), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14948346726947,14975938530847)⟩,⟨powerIntervalFromScaled (71765702171549461/500000000000000000:ℚ) (589149270477,591549642533), powerIntervalFromScaled (32619316658054909/200000000000000000:ℚ) (709873622314,712575104776)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (61/128:ℚ) (1972797482947,1987473316007)⟩ ![
    ⟨⟨powerIntervalFromScaled (10631832041/10278988800:ℚ) (10763507483240,10767140848405), powerIntervalFromScaled (71005465213/68526592000:ℚ) (10805457576046,10809297974955)⟩,⟨powerIntervalFromScaled (65330343787785743/250000000000000000:ℚ) (1411965182487,1415939731183), powerIntervalFromScaled (275464630048793383/1000000000000000000:ℚ) (1524808527558,1528931912708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9428667785102,9431200961728), powerIntervalFromScaled (100347219151/102789888000:ℚ) (9486922176844,9489204114759)⟩,⟨powerIntervalFromScaled (98332690292685743/250000000000000000:ℚ) (2563699075363,2568714655208), powerIntervalFromScaled (408948599862593383/1000000000000000000:ℚ) (2713533037435,2718620009154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14948346726947,14975938530847), powerIntervalFromScaled (41295891653/34263296000:ℚ) (15022748856746,15050820770381)⟩,⟨powerIntervalFromScaled (143019294321906617/1000000000000000000:ℚ) (586085497800,588477792874), powerIntervalFromScaled (40707726097864257/250000000000000000:ℚ) (708187451658,710884944786)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (1972797482947,1987473316007), powerIntervalFromScaled (31/64:ℚ) (2044315711833,2059188713944)⟩ ![
    ⟨⟨powerIntervalFromScaled (71005465213/68526592000:ℚ) (10805457576046,10809297974955), powerIntervalFromScaled (106698075229/102789888000:ℚ) (10847496009823,10851544631606)⟩,⟨powerIntervalFromScaled (265005936193850243/1000000000000000000:ℚ) (1441099448711,1445113626275), powerIntervalFromScaled (34919611809768867/125000000000000000:ℚ) (1556338533623,1560501319847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100347219151/102789888000:ℚ) (9486922176844,9489204114759), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9545371592227,9547399815847)⟩,⟨powerIntervalFromScaled (395420417769750243/1000000000000000000:ℚ) (2583591286008,2588617052663), powerIntervalFromScaled (51401304299793867/125000000000000000:ℚ) (2735453406906,2740549810382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (15022748856746,15050820770381), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15097350978835,15125906000830)⟩,⟨powerIntervalFromScaled (17796529198981133/125000000000000000:ℚ) (582221554436,584603630155), powerIntervalFromScaled (162430200728549757/1000000000000000000:ℚ) (705646712800,708338183843)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2044315711833,2059188713944), powerIntervalFromScaled (63/128:ℚ) (2117219911947,2132282113988)⟩ ![
    ⟨⟨powerIntervalFromScaled (106698075229/102789888000:ℚ) (10847496009823,10851544631606), powerIntervalFromScaled (213775905277/205579776000:ℚ) (10889622812900,10893880848661)⟩,⟨powerIntervalFromScaled (268837353641595577/1000000000000000000:ℚ) (1471592611522,1475647359503), powerIntervalFromScaled (70848930182503193/250000000000000000:ℚ) (1589269499606,1593472457356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9545371592227,9547399815847), powerIntervalFromScaled (100910883781/102789888000:ℚ) (9604016135205,9605788162222)⟩,⟨powerIntervalFromScaled (397646622285495577/1000000000000000000:ℚ) (2604836458979,2609872862344), powerIntervalFromScaled (103402040622403193/250000000000000000:ℚ) (2758751241940,2763857393285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15097350978835,15125906000830), powerIntervalFromScaled (41483779863/34263296000:ℚ) (15172153175029,15201194309854)⟩,⟨powerIntervalFromScaled (35397444042796807/250000000000000000:ℚ) (577559836470,579929533718), powerIntervalFromScaled (161893992477704423/1000000000000000000:ℚ) (702251277066,704934679647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2117219911947,2132282113988), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (213775905277/205579776000:ℚ) (10889622812900,10893880848661), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380)⟩,⟨powerIntervalFromScaled (272816106612351243/1000000000000000000:ℚ) (1503470047903,1507566236994), powerIntervalFromScaled (35947694272738229/125000000000000000:ℚ) (1623627011809,1627870835871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100910883781/102789888000:ℚ) (9604016135205,9605788162222), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888)⟩,⟨powerIntervalFromScaled (400009847161551243/1000000000000000000:ℚ) (2627449021595,2632496472836), powerIntervalFromScaled (52017777743925729/125000000000000000:ℚ) (2783441182422,2788557355671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41483779863/34263296000:ℚ) (15172153175029,15201194309854), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (17583935253874271/125000000000000000:ℚ) (572103887919,574459028903), powerIntervalFromScaled (161221806244448757/1000000000000000000:ℚ) (698002069371,700675341396)⟩⟩]))

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094)⟩ ![
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380), powerIntervalFromScaled (107457584867/102789888000:ℚ) (11016533720577,11021427164637)⟩,⟨powerIntervalFromScaled (272682160003897241/1000000000000000000:ℚ) (1502393388819,1506488194212), powerIntervalFromScaled (150313179023886643/500000000000000000:ℚ) (1732167656766,1736533818038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888), powerIntervalFromScaled (50878190363/51394944000:ℚ) (9781121565699,9782110042017)⟩,⟨powerIntervalFromScaled (396613872265897241/1000000000000000000:ℚ) (2594973888850,2600005385455), powerIntervalFromScaled (213762284227286643/500000000000000000:ℚ) (2895190651503,2900348290874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15397761024143,15428278582540)⟩,⟨powerIntervalFromScaled (65452696647813357/500000000000000000:ℚ) (515100760559,517299197401), powerIntervalFromScaled (168002981786402759/1000000000000000000:ℚ) (741238230886,744012882738)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (107457584867/102789888000:ℚ) (11016533720577,11021427164637), powerIntervalFromScaled (53918669843/51394944000:ℚ) (11101583356340,11106906397592)⟩,⟨powerIntervalFromScaled (281362629876943327/1000000000000000000:ℚ) (1572665391260,1576848218048), powerIntervalFromScaled (310051724468895679/1000000000000000000:ℚ) (1811953568187,1816403384318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50878190363/51394944000:ℚ) (9781121565699,9782110042017), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900169385909,9900622960868)⟩,⟨powerIntervalFromScaled (401990973549343327/1000000000000000000:ℚ) (2646452759734,2651509279367), powerIntervalFromScaled (433592939956695679/1000000000000000000:ℚ) (2955331127218,2960508502349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15397761024143,15428278582540), powerIntervalFromScaled (616963241/503872000:ℚ) (15549168120578,15580685090389)⟩,⟨powerIntervalFromScaled (128071005887704321/1000000000000000000:ℚ) (498912737035,501065057454), powerIntervalFromScaled (166015239402756673/1000000000000000000:ℚ) (728480046383,731225170264)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836)⟩ ![
    ⟨⟨powerIntervalFromScaled (53918669843/51394944000:ℚ) (11101583356340,11106906397592), powerIntervalFromScaled (7214472967/6852659200:ℚ) (11186987145666,11192744595769)⟩,⟨powerIntervalFromScaled (290639846939466031/1000000000000000000:ℚ) (1648875240044,1653148427897), powerIntervalFromScaled (80018424646441471/250000000000000000:ℚ) (1898018502238,1902552899727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900169385909,9900622960868), powerIntervalFromScaled (51441854993/51394944000:ℚ) (10019908775574,10020000191500)⟩,⟨powerIntervalFromScaled (407914287366366031/1000000000000000000:ℚ) (2703527586486,2708610168694), powerIntervalFromScaled (110053773907216471/250000000000000000:ℚ) (3021401757107,3026598788802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15549168120578,15580685090389), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15701377464208,15733906002745)⟩,⟨powerIntervalFromScaled (31171194459508529/250000000000000000:ℚ) (479787530701,481884390445), powerIntervalFromScaled (163476293758133969/1000000000000000000:ℚ) (712285699025,714992878233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (7214472967/6852659200:ℚ) (11186987145666,11192744595769), powerIntervalFromScaled (27149212331/25697472000:ℚ) (11272745312723,11278941999010)⟩,⟨powerIntervalFromScaled (150258693116359789/500000000000000000:ℚ) (1731251833715,1735617004543), powerIntervalFromScaled (330695564540904339/1000000000000000000:ℚ) (1990593896541,1995213016869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51441854993/51394944000:ℚ) (10019908775574,10020000191500), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139968250816,10140614800182)⟩,⟨powerIntervalFromScaled (207175053057759789/500000000000000000:ℚ) (2765973010435,2771082125888), powerIntervalFromScaled (447403401550104339/1000000000000000000:ℚ) (3093638717247,3098854866698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15701377464208,15733906002745), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15854389700564,15887942011343)⟩,⟨powerIntervalFromScaled (120743467313295661/1000000000000000000:ℚ) (457825708923,459857524839), powerIntervalFromScaled (80191307500290211/500000000000000000:ℚ) (692708541353,695369140945)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (27149212331/25697472000:ℚ) (11272745312723,11278941999010), powerIntervalFromScaled (18226059827/17131648000:ℚ) (11445325673482,11452415376643)⟩,⟨powerIntervalFromScaled (30230708508236689/100000000000000000:ℚ) (1746312125931,1750693495998), powerIntervalFromScaled (362363006510743701/1000000000000000000:ℚ) (2274658816148,2279500428710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139968250816,10140614800182), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10382411224491,10384198679620)⟩,⟨powerIntervalFromScaled (40912875478466689/100000000000000000:ℚ) (2715276959295,2720364690665), powerIntervalFromScaled (475640712701443701/1000000000000000000:ℚ) (3382531696783,3387800623785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15854389700564,15887942011343), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16162825421816,16198462071758)⟩,⟨powerIntervalFromScaled (95801432273356299/1000000000000000000:ℚ) (326671654781,328280481922), powerIntervalFromScaled (17229758442913311/100000000000000000:ℚ) (769039313177,771877221323)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (18226059827/17131648000:ℚ) (11445325673482,11452415376643), powerIntervalFromScaled (550579343/513949440:ℚ) (11619326219149,11627328435677)⟩,⟨powerIntervalFromScaled (32502278227164789/100000000000000000:ℚ) (1940979967021,1945554470161), powerIntervalFromScaled (193963646560191463/500000000000000000:ℚ) (2512486293261,2517474622489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10382411224491,10384198679620), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10627957931340,10630927494172)⟩,⟨powerIntervalFromScaled (42466287642214789/100000000000000000:ℚ) (2866965157901,2872112918284), powerIntervalFromScaled (247109369009741463/500000000000000000:ℚ) (3576968981672,3582253275139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16162825421816,16198462071758), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16474480401808,16512250756002)⟩,⟨powerIntervalFromScaled (41911340856508537/500000000000000000:ℚ) (268838029061,270237628360), powerIntervalFromScaled (16346944976085211/100000000000000000:ℚ) (712242200380,714949276959)⟩⟩])

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (550579343/513949440:ℚ) (11619326219149,11627328435677), powerIntervalFromScaled (9302907323/8565824000:ℚ) (11971594936897,11981481165375)⟩,⟨powerIntervalFromScaled (332413774652502667/1000000000000000000:ℚ) (2005698799706,2010331148717), powerIntervalFromScaled (464003836894125999/1000000000000000000:ℚ) (3262494706844,3267746189549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10627957931340,10630927494172), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11128386477173,11133845528219)⟩,⟨powerIntervalFromScaled (417177338368102667/1000000000000000000:ℚ) (2793546446703,2798666630893), powerIntervalFromScaled (563140665675025999/1000000000000000000:ℚ) (4327339488310,4332547408129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16474480401808,16512250756002), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17107468424527,17149655739301)⟩,⟨powerIntervalFromScaled (21511581371774001/1000000000000000000:ℚ) (36969462359,37267950122), powerIntervalFromScaled (184403682740097333/1000000000000000000:ℚ) (849115267601,852127463977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (9302907323/8565824000:ℚ) (11971594936897,11981481165375), powerIntervalFromScaled (7072119197/6424368000:ℚ) (12329565510248,12341415218199)⟩,⟨powerIntervalFromScaled (97482883337844749/250000000000000000:ℚ) (2531444079265,2536442669260), powerIntervalFromScaled (266422478913889943/500000000000000000:ℚ) (3991980500300,3997247787467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11128386477173,11133845528219), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11641301237362,11649419556083)⟩,⟨powerIntervalFromScaled (114782774890744749/250000000000000000:ℚ) (3212638116698,3217880502770), powerIntervalFromScaled (308582901900089943/500000000000000000:ℚ) (4946020546580,4951022941357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17107468424527,17149655739301), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (38986737908730251/250000000000000000:ℚ) (664940525957,667533685999)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (7072119197/6424368000:ℚ) (12329565510248,12341415218199), powerIntervalFromScaled (28668231607/25697472000:ℚ) (12693251827631,12707145459477)⟩,⟨powerIntervalFromScaled (457559644890798609/1000000000000000000:ℚ) (3196610966439,3201850193060), powerIntervalFromScaled (38242165718051817/62500000000000000:ℚ) (4884287344311,4889315480268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11641301237362,11649419556083), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12166748756793,12177699381640)⟩,⟨powerIntervalFromScaled (510504252674498609/1000000000000000000:ℚ) (3750197314673,3755482483235), powerIntervalFromScaled (42543817423589317/62500000000000000:ℚ) (5705989289483,5710588155197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18412296730052,18463926254476)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (118118434609101391/1000000000000000000:ℚ) (443379220356,445367427431)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (28668231607/25697472000:ℚ) (12693251827631,12707145459477), powerIntervalFromScaled (4841331071/4282912000:ℚ) (13062667625418,13078686593757)⟩,⟨powerIntervalFromScaled (267737510287910141/500000000000000000:ℚ) (4020755493550,4026019226868), powerIntervalFromScaled (701247798134606819/1000000000000000000:ℚ) (5958958607268,5963389893456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12166748756793,12177699381640), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12704774805889,12718733990098)⟩,⟨powerIntervalFromScaled (285735140470860141/500000000000000000:ℚ) (4421023743067,4426208281216), powerIntervalFromScaled (753898105218406819/1000000000000000000:ℚ) (6622684281081,6626604202926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18412296730052,18463926254476), powerIntervalFromScaled (2880440063/2141456000:ℚ) (19084215773965,19140876234118)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (129343307892506819/1000000000000000000:ℚ) (506159119777,508332175753)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841331071/4282912000:ℚ) (13062667625418,13078686593757), powerIntervalFromScaled (5885548249/5139494400:ℚ) (13437826491566,13456053168639)⟩,⟨powerIntervalFromScaled (155960725443342689/250000000000000000:ℚ) (5024270966534,5029239145228), powerIntervalFromScaled (80110971099237337/100000000000000000:ℚ) (7236257503091,7239619461538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12704774805889,12718733990098), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13255424408647,13272571577479)⟩,⟨powerIntervalFromScaled (160547765222342689/250000000000000000:ℚ) (5241273836574,5246138058497), powerIntervalFromScaled (83689899294527337/100000000000000000:ℚ) (7712620548154,7715497475802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (19084215773965,19140876234118), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19769189694996,19831091383143)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (19895489613767337/100000000000000000:ℚ) (948598522352,951812198791)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (5885548249/5139494400:ℚ) (13437826491566,13456053168639), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (361409222255551791/500000000000000000:ℚ) (6228216970375,6232452966405), powerIntervalFromScaled (455798675421812769/500000000000000000:ℚ) (8737035263403,8738729266977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13255424408647,13272571577479), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (361409222255551791/500000000000000000:ℚ) (6228216970375,6232452966405), powerIntervalFromScaled (464918779567762769/500000000000000000:ℚ) (8993213873940,8994584291116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19769189694996,19831091383143), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (26641574444801791/500000000000000000:ℚ) (138821521862,139676735265), powerIntervalFromScaled (139230515250312769/500000000000000000:ℚ) (1549063455851,1553217233053)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T36Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T36Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T36Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T36Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T36Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T36Pack4Fast.wy smallRowParametersB8T36Pack4Fast.wz smallRowParametersB8T36Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T37Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(12240313/100380750:ℚ),(379754819/1606092000:ℚ),(18788821/53536400:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9772969273129/8000000000000:ℚ),(3025409273129/8000000000000:ℚ),(-100031/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8253051990566,8260290791972), powerIntervalFromScaled (1262888051/1606092000:ℚ) (5906793838946,5921011013032)⟩,⟨powerIntervalFromScaled (295339691947187231/500000000000000000:ℚ) (4639458815803,4644577869090), powerIntervalFromScaled (277990215139982311/250000000000000000:ℚ) (11671722008736,11674316787244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4395403481190,4411932816413), powerIntervalFromScaled (7344457243/12848736000:ℚ) (2937970759972,2954448854584)⟩,⟨powerIntervalFromScaled (146898537998487231/500000000000000000:ℚ) (1675068403857,1679371467185), powerIntervalFromScaled (181781265751007311/250000000000000000:ℚ) (6282421299353,6286615938157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4395403481190,4411932816413), powerIntervalFromScaled (298356143/535364000:ℚ) (2779252121554,2795548863139)⟩,⟨powerIntervalFromScaled (138962606077587231/500000000000000000:ℚ) (1544717340884,1548865712695), powerIntervalFromScaled (181781265751007311/250000000000000000:ℚ) (6282421299353,6286615938157)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (1262888051/1606092000:ℚ) (5906793838946,5921011013032), powerIntervalFromScaled (527248807/803046000:ℚ) (3979537942116,3996316700479)⟩,⟨powerIntervalFromScaled (682760813313893181/1000000000000000000:ℚ) (5731192596415,5735775476546), powerIntervalFromScaled (1119206910464701391/1000000000000000000:ℚ) (11782674795976,11785454581317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7344457243/12848736000:ℚ) (2937970759972,2954448854584), powerIntervalFromScaled (2930621779/6424368000:ℚ) (1792640913053,1806766420340)⟩,⟨powerIntervalFromScaled (464071110407593181/1000000000000000000:ℚ) (3263184720080,3268436320966), powerIntervalFromScaled (822550694619901391/1000000000000000000:ℚ) (7520495723053,7523573501659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298356143/535364000:ℚ) (2779252121554,2795548863139), powerIntervalFromScaled (28611583/66920500:ℚ) (1555435956184,1568708706706)⟩,⟨powerIntervalFromScaled (440350614720693181/1000000000000000000:ℚ) (3022758649216,3027956062694), powerIntervalFromScaled (806660695475401391/1000000000000000000:ℚ) (7309514894607,7312805117948)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (527248807/803046000:ℚ) (3979537942116,3996316700479), powerIntervalFromScaled (846107177/1606092000:ℚ) (2457108659553,2472907165081)⟩,⟨powerIntervalFromScaled (385543207218910057/500000000000000000:ℚ) (6844086036850,6847813651299), powerIntervalFromScaled (1124449778857897333/1000000000000000000:ℚ) (11863159411415,11866074342411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2930621779/6424368000:ℚ) (1792640913053,1806766420340), powerIntervalFromScaled (85843723/251936000:ℚ) (946228684346,956471262727)⟩,⟨powerIntervalFromScaled (309999208458560057/500000000000000000:ℚ) (4979169399733,4984157515027), powerIntervalFromScaled (905494750843997333/1000000000000000000:ℚ) (8651847263374,8653646498953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1555435956184,1568708706706), powerIntervalFromScaled (31885837/107072800:ℚ) (704501414532,713087268875)⟩,⟨powerIntervalFromScaled (297912844967860057/500000000000000000:ℚ) (4698539751841,4703638526917), powerIntervalFromScaled (881688979480597333/1000000000000000000:ℚ) (8322058018985,8324253188350)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (846107177/1606092000:ℚ) (2457108659553,2472907165081), powerIntervalFromScaled (31885837/80304600:ℚ) (1322810710427,1335085652039)⟩,⟨powerIntervalFromScaled (427600605287058537/500000000000000000:ℚ) (7959888419062,7962496767735), powerIntervalFromScaled (1127845840040502759/1000000000000000000:ℚ) (11915384787356,11918387833635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/251936000:ℚ) (946228684346,956471262727), powerIntervalFromScaled (723704047/3212184000:ℚ) (382424480044,388166524434)⟩,⟨powerIntervalFromScaled (380581293767908537/500000000000000000:ℚ) (6715978299437,6719818461429), powerIntervalFromScaled (976202249805102759/1000000000000000000:ℚ) (9654761485127,9655248573093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/107072800:ℚ) (704501414532,713087268875), powerIntervalFromScaled (44982853/267682000:ℚ) (201227320321,204848442178)⟩,⟨powerIntervalFromScaled (371521435781758537/500000000000000000:ℚ) (6484043556006,6488078514795), powerIntervalFromScaled (951863850419902759/1000000000000000000:ℚ) (9305651321186,9306612952282)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB8T37Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/80304600:ℚ) (1322810710427,1335085652039), powerIntervalFromScaled (429326303/1606092000:ℚ) (556118573898,563504293772)⟩,⟨powerIntervalFromScaled (116806002739736771/125000000000000000:ℚ) (9058334138845,9059620620555), powerIntervalFromScaled (35299365023400529/31250000000000000:ℚ) (11942075886218,11945124093447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723704047/3212184000:ℚ) (382424480044,388166524434), powerIntervalFromScaled (1411602503/12848736000:ℚ) (79335198087,81106823027)⟩,⟨powerIntervalFromScaled (110846210542099271/125000000000000000:ℚ) (8392103954378,8394216572111), powerIntervalFromScaled (4042530343704363/3906250000000000:ℚ) (10512205114432,10512960231167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (201227320321,204848442178), powerIntervalFromScaled (20502227/535364000:ℚ) (7890465095,8152129771)⟩,⟨powerIntervalFromScaled (109953151379699271/125000000000000000:ℚ) (8293658328618,8295886727514), powerIntervalFromScaled (3970921717823113/3906250000000000:ℚ) (10242066422679,10242418694813)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (429326303/1606092000:ℚ) (556118573898,563504293772), powerIntervalFromScaled (110467933/803046000:ℚ) (129809301262,132410020916)⟩,⟨powerIntervalFromScaled (201550947472038207/200000000000000000:ℚ) (10113156842418,10113320478188), powerIntervalFromScaled (1129880467715285881/1000000000000000000:ℚ) (11946708167660,11949764221398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1411602503/12848736000:ℚ) (79335198087,81106823027), powerIntervalFromScaled (11935197/2141456000:ℚ) (115878736,122051341)⟩,⟨powerIntervalFromScaled (198952320419978207/200000000000000000:ℚ) (9923678567902,9923787740328), powerIntervalFromScaled (1081640720640785881/1000000000000000000:ℚ) (11211043965184,11212887006258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (7890465095,8152129771), powerIntervalFromScaled (12240313/133841000:ℚ) (53092764310,54378009253)⟩,⟨powerIntervalFromScaled (197867201261738207/200000000000000000:ℚ) (9844823868965,9845044953374), powerIntervalFromScaled (1074345251315185881/1000000000000000000:ℚ) (11101069282033,11102736855857)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (110467933/803046000:ℚ) (129809301262,132410020916), powerIntervalFromScaled (12240313/100380750:ℚ) (99689902429,101809838863)⟩,⟨powerIntervalFromScaled (1062593009561231759/1000000000000000000:ℚ) (10924628056522,10926017399035), powerIntervalFromScaled (570465501045912769/500000000000000000:ℚ) (12117282062448,12120628840539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935197/2141456000:ℚ) (115878736,122051341), powerIntervalFromScaled (379754819/1606092000:ℚ) (425084232179,431258499062)⟩,⟨powerIntervalFromScaled (1029648143541331759/1000000000000000000:ℚ) (10434768825277,10435407431508), powerIntervalFromScaled (563839206063312769/500000000000000000:ℚ) (11912808359156,11915807050711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (53092764310,54378009253), powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636)⟩,⟨powerIntervalFromScaled (970763277583931759/1000000000000000000:ℚ) (9576394467277,9576989678346), powerIntervalFromScaled (561190361784612769/500000000000000000:ℚ) (11831376299400,11834237767550)⟩⟩])

private theorem firstLRChecked : firstLR.check smallRowParametersB8T37Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  by decide +kernel

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T37Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/100380750:ℚ) (99689902429,101809838863), powerIntervalFromScaled (80847089/321218400:ℚ) (487407379402,494178060340)⟩,⟨powerIntervalFromScaled (539136096983/500000000000:ℚ) (11160223280858,11161985042275), powerIntervalFromScaled (35307488769978823/31250000000000000:ℚ) (11946079375648,11949134364139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/1606092000:ℚ) (425084232179,431258499062), powerIntervalFromScaled (1507084079/4282912000:ℚ) (1015341983905,1026002363263)⟩,⟨powerIntervalFromScaled (10250897636737/10000000000000:ℚ) (10367546809522,10368084944449), powerIntervalFromScaled (34290631489510073/31250000000000000:ℚ) (11448244974688,11450471745774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1009481347823,1020107158636), powerIntervalFromScaled (257351689/535364000:ℚ) (2010539040429,2025320376050)⟩,⟨powerIntervalFromScaled (185031592479/200000000000:ℚ) (8927268422539,8928723149632), powerIntervalFromScaled (32464390503122573/31250000000000000:ℚ) (10571037463041,10571881648308)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/321218400:ℚ) (487407379402,494178060340), powerIntervalFromScaled (306312941/803046000:ℚ) (1211492079025,1223224947197)⟩,⟨powerIntervalFromScaled (1017236738344925879/1000000000000000000:ℚ) (10252058945273,10252425937654), powerIntervalFromScaled (1133865268612268241/1000000000000000000:ℚ) (12008129364661,12011289702466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/4282912000:ℚ) (1015341983905,1026002363263), powerIntervalFromScaled (3002232961/6424368000:ℚ) (1889968704672,1904401316900)⟩,⟨powerIntervalFromScaled (949119101374625879/1000000000000000000:ℚ) (9266535023809,9267548668118), powerIntervalFromScaled (1081071808161968241/1000000000000000000:ℚ) (11202455750450,11204285032692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2010539040429,2025320376050), powerIntervalFromScaled (10212974/16730125:ℚ) (3392971085164,3409758559065)⟩,⟨powerIntervalFromScaled (798583377158125879/1000000000000000000:ℚ) (7202993924654,7206388104898), powerIntervalFromScaled (981552102509568241/1000000000000000000:ℚ) (9732040076812,9732419650130)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB8T37Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/803046000:ℚ) (1211492079025,1223224947197), powerIntervalFromScaled (1433642201/3212184000:ℚ) (1708883248927,1722725130408)⟩,⟨powerIntervalFromScaled (1009577448621114119/1000000000000000000:ℚ) (10139811651847,10140014099146), powerIntervalFromScaled (547931842129279509/500000000000000000:ℚ) (11426420546670,11428611713525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/6424368000:ℚ) (1889968704672,1904401316900), powerIntervalFromScaled (4497381843/8565824000:ℚ) (2439031716179,2454796761039)⟩,⟨powerIntervalFromScaled (936370285558014119/1000000000000000000:ℚ) (9085528668225,9086779899091), powerIntervalFromScaled (514008010846929509/500000000000000000:ℚ) (10410684421890,10411286959210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3392971085164,3409758559065), powerIntervalFromScaled (144618763/214145600:ℚ) (4232908848827,4249558005497)⟩,⟨powerIntervalFromScaled (756894161112214119/1000000000000000000:ℚ) (6661111356088,6664998652344), powerIntervalFromScaled (438857891822329509/500000000000000000:ℚ) (8267409744352,8269668731821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/3212184000:ℚ) (1708883248927,1722725130408), powerIntervalFromScaled (821016319/1606092000:ℚ) (2300346199028,2315833798532)⟩,⟨powerIntervalFromScaled (984396571340283649/1000000000000000000:ℚ) (9773207221842,9773529161274), powerIntervalFromScaled (217943573574661793/200000000000000000:ℚ) (11333197601315,11335237362234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4497381843/8565824000:ℚ) (2439031716179,2454796761039), powerIntervalFromScaled (7487679607/12848736000:ℚ) (3064899195282,3081494001405)⟩,⟨powerIntervalFromScaled (907830551052983649/1000000000000000000:ℚ) (8684422380074,8686181517297), powerIntervalFromScaled (203340604229621793/200000000000000000:ℚ) (10244224742813,10244580193236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/214145600:ℚ) (4232908848827,4249558005497), powerIntervalFromScaled (396278647/535364000:ℚ) (5174635947350,5190226205250)⟩,⟨powerIntervalFromScaled (696957330668483649/1000000000000000000:ℚ) (5905850166091,5910317934338), powerIntervalFromScaled (167463061576661793/200000000000000000:ℚ) (7718217751482,7721088723954)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/1606092000:ℚ) (2300346199028,2315833798532), powerIntervalFromScaled (74016923/128487360:ℚ) (2988344485518,3004871839719)⟩,⟨powerIntervalFromScaled (29963178140099471/31250000000000000:ℚ) (9405041662109,9405870074769), powerIntervalFromScaled (216731842657512551/200000000000000000:ℚ) (11241531457232,11243423417562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/12848736000:ℚ) (3064899195282,3081494001405), powerIntervalFromScaled (968151347/1511616000:ℚ) (3769110628889,3785941221657)⟩,⟨powerIntervalFromScaled (27522336321543221/31250000000000000:ℚ) (8308647930484,8310858807897), powerIntervalFromScaled (201440782732432551/200000000000000000:ℚ) (10105106082528,10105258015630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5174635947350,5190226205250), powerIntervalFromScaled (862020773/1070728000:ℚ) (6219943965184,6233444348214)⟩,⟨powerIntervalFromScaled (4968472262763149/7812500000000000:ℚ) (5167308812613,5172209943969), powerIntervalFromScaled (159246047691072551/200000000000000000:ℚ) (7172054148396,7175478101628)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/128487360:ℚ) (2988344485518,3004871839719), powerIntervalFromScaled (257351689/401523000:ℚ) (3775098987098,3791928832378)⟩,⟨powerIntervalFromScaled (466484817183834299/500000000000000000:ℚ) (9037436633443,9038750123961), powerIntervalFromScaled (134713673365013229/125000000000000000:ℚ) (11151739316996,11153487542078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (968151347/1511616000:ℚ) (3769110628889,3785941221657), powerIntervalFromScaled (747574441/1070728000:ℚ) (4553086215739,4569473059691)⟩,⟨powerIntervalFromScaled (427607605818184299/500000000000000000:ℚ) (7960078514597,7962686652508), powerIntervalFromScaled (124954096572875729/125000000000000000:ℚ) (9994643647607,9994651336820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/1070728000:ℚ) (6219943965184,6233444348214), powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419)⟩,⟨powerIntervalFromScaled (287042430331784299/500000000000000000:ℚ) (4450560093121,4455736665823), powerIntervalFromScaled (94318679869188229/125000000000000000:ℚ) (6631032265588,6634945126911)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB8T37Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB8T37Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/401523000:ℚ) (3775098987098,3791928832378), powerIntervalFromScaled (2267203949/3212184000:ℚ) (4662635681546,4678908810649)⟩,⟨powerIntervalFromScaled (906933995402697241/1000000000000000000:ℚ) (8671914444896,8673688999528), powerIntervalFromScaled (1071884380397704339/1000000000000000000:ℚ) (11064049907829,11065658768584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1070728000:ℚ) (4553086215739,4569473059691), powerIntervalFromScaled (19425000269/25697472000:ℚ) (5418145755901,5433328679297)⟩,⟨powerIntervalFromScaled (831492008537897241/1000000000000000000:ℚ) (7640041730927,7642995350053), powerIntervalFromScaled (994085657533604339/1000000000000000000:ℚ) (9913843719155,9913966898559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419), powerIntervalFromScaled (1000947731/1070728000:ℚ) (8627870238110,8633686649705)⟩,⟨powerIntervalFromScaled (511456211497097241/1000000000000000000:ℚ) (3760402694815,3765687551229), powerIntervalFromScaled (712344157554404339/1000000000000000000:ℚ) (6097003032725,6101336329170)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/3212184000:ℚ) (4662635681546,4678908810649), powerIntervalFromScaled (1237797193/1606092000:ℚ) (5652820218330,5667563343026)⟩,⟨powerIntervalFromScaled (88079228844406689/100000000000000000:ℚ) (8309714828035,8311924456862), powerIntervalFromScaled (533098146156991463/500000000000000000:ℚ) (10978631383252,10980105451149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/25697472000:ℚ) (5418145755901,5433328679297), powerIntervalFromScaled (10454106977/12848736000:ℚ) (6365523262708,6378665736564)⟩,⟨powerIntervalFromScaled (80968204909026689/100000000000000000:ℚ) (7349485664793,7352736303176), powerIntervalFromScaled (495322642439241463/500000000000000000:ℚ) (9863834590097,9864028776731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/1070728000:ℚ) (8627870238110,8633686649705), powerIntervalFromScaled (107041121/107072800:ℚ) (9993521716330,9993551287997)⟩,⟨powerIntervalFromScaled (44819349394696689/100000000000000000:ℚ) (3101611219200,3106829329117), powerIntervalFromScaled (334836418328791463/500000000000000000:ℚ) (5571641703002,5576323067905)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/1606092000:ℚ) (5652820218330,5667563343026), powerIntervalFromScaled (2683984823/3212184000:ℚ) (6747383801651,6759516271103)⟩,⟨powerIntervalFromScaled (854610264079702667/1000000000000000000:ℚ) (7951866309003,7954483545982), powerIntervalFromScaled (1060654436976025999/1000000000000000000:ℚ) (10895608728725,10896952701738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/12848736000:ℚ) (6365523262708,6378665736564), powerIntervalFromScaled (7463809213/8565824000:ℚ) (7396378514358,7406571411835)⟩,⟨powerIntervalFromScaled (789904750006502667/1000000000000000000:ℚ) (7089092685264,7092595524019), powerIntervalFromScaled (989384132538225999/1000000000000000000:ℚ) (9845522457486,9845742554411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993521716330,9993551287997), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11461670834970,11468845741034)⟩,⟨powerIntervalFromScaled (383677317086602667/1000000000000000000:ℚ) (2472435082171,2477401056333), powerIntervalFromScaled (626584287176025999/1000000000000000000:ℚ) (5056509530442,5061463102030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (2683984823/3212184000:ℚ) (6747383801651,6759516271103), powerIntervalFromScaled (144618763/160609200:ℚ) (7947943106975,7956282727645)⟩,⟨powerIntervalFromScaled (207111195601694749/250000000000000000:ℚ) (7599233523061,7602229829012), powerIntervalFromScaled (527633035676189943/500000000000000000:ℚ) (10815075200031,10816293849062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/8565824000:ℚ) (7396378514358,7406571411835), powerIntervalFromScaled (5968660331/6424368000:ℚ) (8511806354991,8518071285502)⟩,⟨powerIntervalFromScaled (193066481655269749/250000000000000000:ℚ) (6859363025884,6863076988058), powerIntervalFromScaled (495183300040839943/500000000000000000:ℚ) (9859787121540,9859987039238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11461670834970,11468845741034), powerIntervalFromScaled (151167271/133841000:ℚ) (13039278104734,13055161063831)⟩,⟨powerIntervalFromScaled (79639237197044749/250000000000000000:ℚ) (1884912738261,1889434624402), powerIntervalFromScaled (291918684010239943/500000000000000000:ℚ) (4561275794082,4566420019417)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T37Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/160609200:ℚ) (7947943106975,7956282727645), powerIntervalFromScaled (3100765697/3212184000:ℚ) (9256015957154,9259284092698)⟩,⟨powerIntervalFromScaled (802345781568698609/1000000000000000000:ℚ) (7252550070736,7255896166790), powerIntervalFromScaled (65627305738508067/62500000000000000:ℚ) (10737100155837,10738198285221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/6424368000:ℚ) (8511806354991,8518071285502), powerIntervalFromScaled (25357855009/25697472000:ℚ) (9712844301812,9714136592060)⟩,⟨powerIntervalFromScaled (756860531632498609/1000000000000000000:ℚ) (6660679640343,6664567304907), powerIntervalFromScaled (62103160438408067/62500000000000000:ℚ) (9907514867672,9907647053349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13039278104734,13055161063831), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14727545703283,14753722797963)⟩,⟨powerIntervalFromScaled (252901911042198609/1000000000000000000:ℚ) (1346098786322,1349980527871), powerIntervalFromScaled (33806462002514317/62500000000000000:ℚ) (4080351259877,4085606694930)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (3100765697/3212184000:ℚ) (9256015957154,9259284092698), powerIntervalFromScaled (1654578067/1606092000:ℚ) (10669859981635,10673033897540)⟩,⟨powerIntervalFromScaled (388020145098760141/500000000000000000:ℚ) (6908320319272,6911990202456), powerIntervalFromScaled (1044971385182306819/1000000000000000000:ℚ) (10661734602982,10662717020999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25357855009/25697472000:ℚ) (9712844301812,9714136592060), powerIntervalFromScaled (4473511449/4282912000:ℚ) (10995690229779,11000478851499)⟩,⟨powerIntervalFromScaled (371647897400810141/500000000000000000:ℚ) (6487263329445,6491295664523), powerIntervalFromScaled (999288550716506819/1000000000000000000:ℚ) (9989623672006,9989638563814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14727545703283,14753722797963), powerIntervalFromScaled (674132563/535364000:ℚ) (16527592193168,16565728900191)⟩,⟨powerIntervalFromScaled (93385394966210141/500000000000000000:ℚ) (865061549159,868107121362), powerIntervalFromScaled (497818410569406819/1000000000000000000:ℚ) (3615036410273,3620321908952)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654578067/1606092000:ℚ) (10669859981635,10673033897540), powerIntervalFromScaled (3517546571/3212184000:ℚ) (12189278011445,12200352448010)⟩,⟨powerIntervalFromScaled (187353243459067689/250000000000000000:ℚ) (6565289347950,6569257403303), powerIntervalFromScaled (104039047537067337/100000000000000000:ℚ) (10593722446148,10594601101185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4473511449/4282912000:ℚ) (10995690229779,11000478851499), powerIntervalFromScaled (28324282379/25697472000:ℚ) (12363611798818,12375650770362)⟩,⟨powerIntervalFromScaled (182970785400267689/250000000000000000:ℚ) (6342479281199,6346627313114), powerIntervalFromScaled (100780745055627337/100000000000000000:ℚ) (10113927396273,10114092152613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16527592193168,16565728900191), powerIntervalFromScaled (283545721/214145600:ℚ) (18440487331544,18492325681598)⟩,⟨powerIntervalFromScaled (30053912619367689/250000000000000000:ℚ) (454909259785,456932325544), powerIntervalFromScaled (45461725421737337/100000000000000000:ℚ) (3166669624071,3171902638676)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3517546571/3212184000:ℚ) (12189278011445,12200352448010), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (361409222255551791/500000000000000000:ℚ) (6228216970375,6232452966405), powerIntervalFromScaled (518226099427862769/500000000000000000:ℚ) (10535360570562,10536150686782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28324282379/25697472000:ℚ) (12363611798818,12375650770362), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (361409222255551791/500000000000000000:ℚ) (6228216970375,6232452966405), powerIntervalFromScaled (509509410059212769/500000000000000000:ℚ) (10278230942830,10278636556311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18440487331544,18492325681598), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (26641574444801791/500000000000000000:ℚ) (138821521862,139676735265), powerIntervalFromScaled (205665633422912769/500000000000000000:ℚ) (2736626003589,2741722904474)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T37Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T37Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T37Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T37Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8253051990566,8260290791972), powerIntervalFromScaled (747879557/803046000:ℚ) (8556769105440,8562861130102)⟩,⟨powerIntervalFromScaled (134843354423467689/250000000000000000:ℚ) (4063526431720,4068784336903), powerIntervalFromScaled (428143056505212769/500000000000000000:ℚ) (7974622610206,7977214603548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4395403481190,4411932816413), powerIntervalFromScaled (9207425747/12848736000:ℚ) (4820126369686,4836215516802)⟩,⟨powerIntervalFromScaled (38402141689067689/250000000000000000:ℚ) (650446391983,653003691708), powerIntervalFromScaled (241810775840212769/500000000000000000:ℚ) (3465640142926,3470917550005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4395403481190,4411932816413), powerIntervalFromScaled (1565222593/2141456000:ℚ) (5033483231160,5049285837611)⟩,⟨powerIntervalFromScaled (38402141689067689/250000000000000000:ℚ) (650446391983,653003691708), powerIntervalFromScaled (252464291880662769/500000000000000000:ℚ) (3690599419996,3695885611508)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (747879557/803046000:ℚ) (8556769105440,8562861130102), powerIntervalFromScaled (25337329/26768200:ℚ) (8866459613744,8871331817134)⟩,⟨powerIntervalFromScaled (328571101382498609/1000000000000000000:ℚ) (1971967321669,1976569902129), powerIntervalFromScaled (602326162611106819/1000000000000000000:ℚ) (4773501981701,4778573494480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9207425747/12848736000:ℚ) (4820126369686,4836215516802), powerIntervalFromScaled (281975899/377904000:ℚ) (5266217567408,5281660630609)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (243359043958606819/1000000000000000000:ℚ) (1272651935159,1276424710481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565222593/2141456000:ℚ) (5033483231160,5049285837611), powerIntervalFromScaled (829583349/1070728000:ℚ) (5718815664441,5733427028089)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (288535683706606819/1000000000000000000:ℚ) (1631490828093,1635743857919)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (25337329/26768200:ℚ) (8866459613744,8871331817134), powerIntervalFromScaled (49037531/50190375:ℚ) (9503834387556,9506043081676)⟩,⟨powerIntervalFromScaled (6090837841997241/1000000000000000000:ℚ) (5867780281,5930810404), powerIntervalFromScaled (212614379842539943/500000000000000000:ℚ) (2872539688128,2877689431117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281975899/377904000:ℚ) (5266217567408,5281660630609), powerIntervalFromScaled (2586672551/3212184000:ℚ) (6223158717745,6236651363512)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (353933366791602759/1000000000000000000:ℚ) (2197884000534,2202670791546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5718815664441,5733427028089), powerIntervalFromScaled (461763727/535364000:ℚ) (7233320768814,7244026297586)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (308673557088302759/1000000000000000000:ℚ) (1800216971870,1804654804523)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB8T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/50190375:ℚ) (9503834387556,9506043081676), powerIntervalFromScaled (265613603/267682000:ℚ) (9831554850400,9832317521206)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13049448449063229/125000000000000000:ℚ) (370285185619,372041851861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/3212184000:ℚ) (6223158717745,6236651363512), powerIntervalFromScaled (10726445023/12848736000:ℚ) (6734322921395,6746491594442)⟩,⟨powerIntervalFromScaled (25523375635486771/125000000000000000:ℚ) (985206406397,988490356255), powerIntervalFromScaled (11679851367825529/31250000000000000:ℚ) (2379723067690,2384633691141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7233320768814,7244026297586), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8063477684192,8071406621913)⟩,⟨powerIntervalFromScaled (8961937792099271/125000000000000000:ℚ) (214036678047,215221413376), powerIntervalFromScaled (1065386869779363/3906250000000000:ℚ) (1502850548261,1506945941321)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (265613603/267682000:ℚ) (9831554850400,9832317521206), powerIntervalFromScaled (404540561/401523000:ℚ) (10164560046377,10165321114688)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90374553298085881/1000000000000000000:ℚ) (300032469861,301546931999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10726445023/12848736000:ℚ) (6734322921395,6746491594442), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7267484608312,7278084103744)⟩,⟨powerIntervalFromScaled (53393079371918207/200000000000000000:ℚ) (1456669155510,1460704162886), powerIntervalFromScaled (400097746198585881/1000000000000000000:ℚ) (2628291270096,2633339127420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8063477684192,8071406621913), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8942859953692,8947423595406)⟩,⟨powerIntervalFromScaled (20006289538678207/200000000000000000:ℚ) (347923366820,349605215595), powerIntervalFromScaled (267182269918885881/1000000000000000000:ℚ) (1458395641595,1462432943953)⟩⟩])

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (404540561/401523000:ℚ) (10164560046377,10165321114688), powerIntervalFromScaled (543467519/535364000:ℚ) (10332924473808,10334476911114)⟩,⟨powerIntervalFromScaled (39326302336131759/1000000000000000000:ℚ) (89133783205,89739966970), powerIntervalFromScaled (82389528575829659/1000000000000000000:ℚ) (262159502405,263533851741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7267484608312,7278084103744), powerIntervalFromScaled (22592154503/25697472000:ℚ) (7542360265610,7552080323338)⟩,⟨powerIntervalFromScaled (317565961113731759/1000000000000000000:ℚ) (1876365360642,1880879016569), powerIntervalFromScaled (372097072382329659/1000000000000000000:ℚ) (2364338096991,2369239038624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8942859953692,8947423595406), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9401150058115,9403801344353)⟩,⟨powerIntervalFromScaled (132393859012231759/1000000000000000000:ℚ) (523666659348,525889200833), powerIntervalFromScaled (204559537844329659/1000000000000000000:ℚ) (987829512514,991118421738)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (543467519/535364000:ℚ) (10332924473808,10334476911114), powerIntervalFromScaled (164264287/160609200:ℚ) (10502787056440,10505150717471)⟩,⟨powerIntervalFromScaled (4784354785025459/100000000000000000:ℚ) (118641811916,119399635715), powerIntervalFromScaled (82528319554574121/1000000000000000000:ℚ) (262803958248,264180754714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22592154503/25697472000:ℚ) (7542360265610,7552080323338), powerIntervalFromScaled (11485954661/12848736000:ℚ) (7822789695128,7831565563781)⟩,⟨powerIntervalFromScaled (31520206321925459/100000000000000000:ℚ) (1856025887500,1860519733175), powerIntervalFromScaled (361584740374374121/1000000000000000000:ℚ) (2267535912007,2272372597076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9401150058115,9403801344353), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871911764485,9872492897485)⟩,⟨powerIntervalFromScaled (11110932984885459/100000000000000000:ℚ) (405528529321,407399203651), powerIntervalFromScaled (175705761123874121/1000000000000000000:ℚ) (791329875047,794217453860)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (164264287/160609200:ℚ) (10502787056440,10505150717471), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (119004964447569/3906250000000000:ℚ) (61419004214,61869781240), powerIntervalFromScaled (38705647178112769/500000000000000000:ℚ) (239376517423,240662844575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11485954661/12848736000:ℚ) (7822789695128,7831565563781), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (172705515243712769/500000000000000000:ℚ) (2121113060789,2125841178789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9871911764485,9872492897485), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (119004964447569/3906250000000000:ℚ) (61419004214,61869781240), powerIntervalFromScaled (70249411775862769/500000000000000000:ℚ) (571079875860,573432276491)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T37Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (845802061/803046000:ℚ) (11197259122619,11203069024403)⟩,⟨powerIntervalFromScaled (73830975597/10000000000000:ℚ) (7769023025,7849311757), powerIntervalFromScaled (1722098626235073/31250000000000000:ℚ) (145807705259,146695614398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (4081821433/4282912000:ℚ) (9000394028829,9004723344243)⟩,⟨powerIntervalFromScaled (2272176655757/10000000000000:ℚ) (1151415429219,1154994818436), powerIntervalFromScaled (9367831871003823/31250000000000000:ℚ) (1724979945448,1729338314621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11871375130685,11880720433509)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (603820433509/10000000000000:ℚ) (166606216766,167588688831)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/803046000:ℚ) (11197259122619,11203069024403), powerIntervalFromScaled (429021187/401523000:ℚ) (11553535987765,11561191757260)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (62880094290568241/1000000000000000000:ℚ) (176755299243,177782523944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/4282912000:ℚ) (9000394028829,9004723344243), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9622966089024,9624654982105)⟩,⟨powerIntervalFromScaled (177093734854125879/1000000000000000000:ℚ) (800464873060,803372545132), powerIntervalFromScaled (282566603669568241/1000000000000000000:ℚ) (1582491538601,1586686308966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11871375130685,11880720433509), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801)⟩,⟨powerIntervalFromScaled (4531506516031759/1000000000000000000:ℚ) (3811751144,3855083193), powerIntervalFromScaled (156569670815474121/1000000000000000000:ℚ) (668817260524,671419934595)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11553535987765,11561191757260), powerIntervalFromScaled (1728325061/1606092000:ℚ) (11733941493548,11742551364000)⟩,⟨powerIntervalFromScaled (7594825261914119/1000000000000000000:ℚ) (8096144272,8179329216), powerIntervalFromScaled (30829646692279509/500000000000000000:ℚ) (171771854195,172777212394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9622966089024,9624654982105), powerIntervalFromScaled (100510561/100774400:ℚ) (9942752577706,9943013235214)⟩,⟨powerIntervalFromScaled (187548638140514119/1000000000000000000:ℚ) (870321938257,873378427375), powerIntervalFromScaled (127358141629329509/500000000000000000:ℚ) (1360209043895,1364111049623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13502175138827,13520785384009)⟩,⟨powerIntervalFromScaled (38790897260620491/500000000000000000:ℚ) (240145987780,241435337188), powerIntervalFromScaled (170228576738985881/1000000000000000000:ℚ) (755605426319,758412951998)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (1728325061/1606092000:ℚ) (11733941493548,11742551364000), powerIntervalFromScaled (693778087/642436800:ℚ) (11824711863441,11833806635643)⟩,⟨powerIntervalFromScaled (32599287629183649/1000000000000000000:ℚ) (67794346899,68282231139), powerIntervalFromScaled (64246761165766591/1000000000000000000:ℚ) (182387054130,183438746378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/100774400:ℚ) (9942752577706,9943013235214), powerIntervalFromScaled (51640140929/51394944000:ℚ) (10104297093007,10104778017786)⟩,⟨powerIntervalFromScaled (205502149414883649/1000000000000000000:ℚ) (994476487297,997777918788), powerIntervalFromScaled (243365652749966591/1000000000000000000:ℚ) (1272702349899,1276475202068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13502175138827,13520785384009), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13785044239112,13805357299062)⟩,⟨powerIntervalFromScaled (112576603362133409/1000000000000000000:ℚ) (413363960373,415259367735), powerIntervalFromScaled (164555778712716351/1000000000000000000:ℚ) (719157065820,721880409233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (693778087/642436800:ℚ) (11824711863441,11833806635643), powerIntervalFromScaled (290094229/267682000:ℚ) (11915860966103,11925445896793)⟩,⟨powerIntervalFromScaled (43928466852442963/1000000000000000000:ℚ) (104749628026,105437568576), powerIntervalFromScaled (15627001284381793/200000000000000000:ℚ) (242647982820,243947134833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51640140929/51394944000:ℚ) (10104297093007,10104778017786), powerIntervalFromScaled (13004973937/12848736000:ℚ) (10266986597152,10268227586769)⟩,⟨powerIntervalFromScaled (209650297854842963/1000000000000000000:ℚ) (1023893721613,1027249810789), powerIntervalFromScaled (50035296693061793/200000000000000000:ℚ) (1324990488281,1328841517771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13785044239112,13805357299062), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14071090576030,14093152817500)⟩,⟨powerIntervalFromScaled (23579646229038207/200000000000000000:ℚ) (442173999533,444158538134), powerIntervalFromScaled (172842225218257037/1000000000000000000:ℚ) (772587975841,775433853111)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB8T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (290094229/267682000:ℚ) (11915860966103,11925445896793), powerIntervalFromScaled (3493371061/3212184000:ℚ) (12007389041737,12017469404523)⟩,⟨powerIntervalFromScaled (1798810750086971/31250000000000000:ℚ) (155378257766,156310177961), powerIntervalFromScaled (23589893861353249/250000000000000000:ℚ) (319524612476,321108440708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13004973937/12848736000:ℚ) (10266986597152,10268227586769), powerIntervalFromScaled (17466550189/17131648000:ℚ) (10431083602723,10433103268618)⟩,⟨powerIntervalFromScaled (421872182799381/1953125000000000:ℚ) (1069431756546,1072870070285), powerIntervalFromScaled (64811753085128249/250000000000000000:ℚ) (1395645494710,1399597468538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14071090576030,14093152817500), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14360319542201,14384177714872)⟩,⟨powerIntervalFromScaled (30290846386821751/250000000000000000:ℚ) (460150146860,462188917565), powerIntervalFromScaled (2798576359876827/15625000000000000:ℚ) (813786191768,816722896853)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (3493371061/3212184000:ℚ) (12007389041737,12017469404523), powerIntervalFromScaled (1752805687/1606092000:ℚ) (12099296329857,12109877415173)⟩,⟨powerIntervalFromScaled (4596174129007599/62500000000000000:ℚ) (222110902573,223328455393), powerIntervalFromScaled (22590985803332551/200000000000000000:ℚ) (415391901306,417293674976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17466550189/17131648000:ℚ) (10431083602723,10433103268618), powerIntervalFromScaled (26389702693/25697472000:ℚ) (10596589953726,10599407035591)⟩,⟨powerIntervalFromScaled (14036614001395099/62500000000000000:ℚ) (1132012710248,1135559493300), powerIntervalFromScaled (54117094583612551/200000000000000000:ℚ) (1485571934656,1489644976925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14360319542201,14384177714872), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14652736488939,14678437723029)⟩,⟨powerIntervalFromScaled (24467624205947449/200000000000000000:ℚ) (466672463526,468730659177), powerIntervalFromScaled (11457327795092401/62500000000000000:ℚ) (841827663699,844824464017)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (1752805687/1606092000:ℚ) (12099296329857,12109877415173), powerIntervalFromScaled (1172617229/1070728000:ℚ) (12191583069287,12202670184359)⟩,⟨powerIntervalFromScaled (45947749584784299/500000000000000000:ℚ) (307426386771,308967370039), powerIntervalFromScaled (66976706708950539/500000000000000000:ℚ) (532689172820,534936885745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26389702693/25697472000:ℚ) (10596589953726,10599407035591), powerIntervalFromScaled (10631832041/10278988800:ℚ) (10763507483240,10767140848405)⟩,⟨powerIntervalFromScaled (117724216382484299/500000000000000000:ℚ) (1212759298409,1216438718415), powerIntervalFromScaled (142112025515500539/500000000000000000:ℚ) (1596050118397,1600261225160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14652736488939,14678437723029), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14948346726947,14975938530847)⟩,⟨powerIntervalFromScaled (60695301245149461/500000000000000000:ℚ) (461409438142,463451969617), powerIntervalFromScaled (92715667739615701/500000000000000000:ℚ) (856026703172,859053417735)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172617229/1070728000:ℚ) (12191583069287,12202670184359), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (28166593987310743/250000000000000000:ℚ) (413844886364,415741804789), powerIntervalFromScaled (19673191067900729/125000000000000000:ℚ) (673907088919,676522205032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10631832041/10278988800:ℚ) (10763507483240,10767140848405), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380)⟩,⟨powerIntervalFromScaled (62155126752160743/250000000000000000:ℚ) (1312986674044,1316820023076), powerIntervalFromScaled (37524135893488229/125000000000000000:ℚ) (1728527254324,1732889474455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14948346726947,14975938530847), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (14786354652849271/125000000000000000:ℚ) (444323536574,446314614679), powerIntervalFromScaled (46354351462039257/250000000000000000:ℚ) (855932902285,858959420348)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB8T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (592428771/535364000:ℚ) (12470722373481,12483359588482)⟩,⟨powerIntervalFromScaled (126488917619397241/1000000000000000000:ℚ) (489947947289,492074404933), powerIntervalFromScaled (220969329290404339/1000000000000000000:ℚ) (1105520648778,1109022137958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380), powerIntervalFromScaled (27149212331/25697472000:ℚ) (11272745312723,11278941999010)⟩,⟨powerIntervalFromScaled (246930676566597241/1000000000000000000:ℚ) (1299989206531,1303803233550), powerIntervalFromScaled (356210477751404339/1000000000000000000:ℚ) (2218541498702,2223343413783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15854389700564,15887942011343)⟩,⟨powerIntervalFromScaled (75321273591995661/1000000000000000000:ℚ) (230007642747,231256882165), powerIntervalFromScaled (213969324666702759/1000000000000000000:ℚ) (1054807750561,1058219968735)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (592428771/535364000:ℚ) (12470722373481,12483359588482), powerIntervalFromScaled (894763313/803046000:ℚ) (12658716847435,12672414304572)⟩,⟨powerIntervalFromScaled (18030719228946689/100000000000000000:ℚ) (821740389460,824694280280), powerIntervalFromScaled (142693811560241463/500000000000000000:ℚ) (1605590305970,1609812808138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27149212331/25697472000:ℚ) (11272745312723,11278941999010), powerIntervalFromScaled (550579343/513949440:ℚ) (11619326219149,11627328435677)⟩,⟨powerIntervalFromScaled (28481577917896689/100000000000000000:ℚ) (1600899493783,1605116403161), powerIntervalFromScaled (202592664598141463/500000000000000000:ℚ) (2677184801427,2682255571829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15854389700564,15887942011343), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16474480401808,16512250756002)⟩,⟨powerIntervalFromScaled (26489554793908537/500000000000000000:ℚ) (137667542788,138517307360), powerIntervalFromScaled (20367645285353311/100000000000000000:ℚ) (981615031978,984892175519)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (894763313/803046000:ℚ) (12658716847435,12672414304572), powerIntervalFromScaled (1801766939/1606092000:ℚ) (12848234801028,12863014128860)⟩,⟨powerIntervalFromScaled (244260478304002667/1000000000000000000:ℚ) (1279534264336,1283317503865), powerIntervalFromScaled (360064774065525999/1000000000000000000:ℚ) (2253645042567,2258472025615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (550579343/513949440:ℚ) (11619326219149,11627328435677), powerIntervalFromScaled (9302907323/8565824000:ℚ) (11971594936897,11981481165375)⟩,⟨powerIntervalFromScaled (332413774652502667/1000000000000000000:ℚ) (2005698799706,2010331148717), powerIntervalFromScaled (464003836894125999/1000000000000000000:ℚ) (3262494706844,3267746189549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16474480401808,16512250756002), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17107468424527,17149655739301)⟩,⟨powerIntervalFromScaled (21511581371774001/1000000000000000000:ℚ) (36969462359,37267950122), powerIntervalFromScaled (184403682740097333/1000000000000000000:ℚ) (849115267601,852127463977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (1801766939/1606092000:ℚ) (12848234801028,12863014128860), powerIntervalFromScaled (151167271/133841000:ℚ) (13039278104734,13055161063831)⟩,⟨powerIntervalFromScaled (79639237197044749/250000000000000000:ℚ) (1884912738261,1889434624402), powerIntervalFromScaled (222590485707339943/500000000000000000:ℚ) (3071247715030,3076458200390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9302907323/8565824000:ℚ) (11971594936897,11981481165375), powerIntervalFromScaled (7072119197/6424368000:ℚ) (12329565510248,12341415218199)⟩,⟨powerIntervalFromScaled (97482883337844749/250000000000000000:ℚ) (2531444079265,2536442669260), powerIntervalFromScaled (266422478913889943/500000000000000000:ℚ) (3991980500300,3997247787467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17107468424527,17149655739301), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (38986737908730251/250000000000000000:ℚ) (664940525957,667533685999)⟩⟩]))

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13039278104734,13055161063831), powerIntervalFromScaled (365249513/321218400:ℚ) (13231848618635,13248857100984)⟩,⟨powerIntervalFromScaled (403388480740098609/1000000000000000000:ℚ) (2659884072243,2664946882837), powerIntervalFromScaled (33806462002514317/62500000000000000:ℚ) (4080351259877,4085606694930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7072119197/6424368000:ℚ) (12329565510248,12341415218199), powerIntervalFromScaled (28668231607/25697472000:ℚ) (12693251827631,12707145459477)⟩,⟨powerIntervalFromScaled (457559644890798609/1000000000000000000:ℚ) (3196610966439,3201850193060), powerIntervalFromScaled (38242165718051817/62500000000000000:ℚ) (4884287344311,4889315480268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18412296730052,18463926254476)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (118118434609101391/1000000000000000000:ℚ) (443379220356,445367427431)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (365249513/321218400:ℚ) (13231848618635,13248857100984), powerIntervalFromScaled (919243939/803046000:ℚ) (13425948192552,13444104220963)⟩,⟨powerIntervalFromScaled (249466628927610141/500000000000000000:ℚ) (3626851870768,3632137626181), powerIntervalFromScaled (647388119034206819/1000000000000000000:ℚ) (5303261459474,5308093594110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28668231607/25697472000:ℚ) (12693251827631,12707145459477), powerIntervalFromScaled (4841331071/4282912000:ℚ) (13062667625418,13078686593757)⟩,⟨powerIntervalFromScaled (267737510287910141/500000000000000000:ℚ) (4020755493550,4026019226868), powerIntervalFromScaled (701247798134606819/1000000000000000000:ℚ) (5958958607268,5963389893456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18412296730052,18463926254476), powerIntervalFromScaled (2880440063/2141456000:ℚ) (19084215773965,19140876234118)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (129343307892506819/1000000000000000000:ℚ) (506159119777,508332175753)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (919243939/803046000:ℚ) (13425948192552,13444104220963), powerIntervalFromScaled (616909397/535364000:ℚ) (13621578666163,13640904393685)⟩,⟨powerIntervalFromScaled (151339444817192689/250000000000000000:ℚ) (4808589358192,4813647528194), powerIntervalFromScaled (76478165427897337/100000000000000000:ℚ) (6762609007693,6766408605146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4841331071/4282912000:ℚ) (13062667625418,13078686593757), powerIntervalFromScaled (5885548249/5139494400:ℚ) (13437826491566,13456053168639)⟩,⟨powerIntervalFromScaled (155960725443342689/250000000000000000:ℚ) (5024270966534,5029239145228), powerIntervalFromScaled (80110971099237337/100000000000000000:ℚ) (7236257503091,7239619461538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (19084215773965,19140876234118), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19769189694996,19831091383143)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (19895489613767337/100000000000000000:ℚ) (948598522352,951812198791)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (616909397/535364000:ℚ) (13621578666163,13640904393685), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (361409222255551791/500000000000000000:ℚ) (6228216970375,6232452966405), powerIntervalFromScaled (446611066691962769/500000000000000000:ℚ) (8481327291967,8483333543429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5885548249/5139494400:ℚ) (13437826491566,13456053168639), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (361409222255551791/500000000000000000:ℚ) (6228216970375,6232452966405), powerIntervalFromScaled (455798675421812769/500000000000000000:ℚ) (8737035263403,8738729266977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19769189694996,19831091383143), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (26641574444801791/500000000000000000:ℚ) (138821521862,139676735265), powerIntervalFromScaled (139230515250312769/500000000000000000:ℚ) (1549063455851,1553217233053)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T37Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T37Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T37Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T37Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T37Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T37Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T37Pack4Fast.wy smallRowParametersB8T37Pack4Fast.wz smallRowParametersB8T37Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(379754819/1606092000:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9355865273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4684665273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-337841/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(12240313/100380750:ℚ),(379754819/1606092000:ℚ),(18788821/53536400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9772969273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3025409273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-100031/500000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T36Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T37Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
