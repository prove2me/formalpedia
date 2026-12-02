-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_6_7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:47:31.244171+00:00
-- url     : https://prove2.me/submissions/926c6d17-f54c-4963-a1e6-38682dd0b517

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

def smallRowParametersB8T6Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(5448457273129/8000000000000:ℚ),(4512873273129/8000000000000:ℚ),(161427/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (559686231/4282912000:ℚ) (116008545850,118393518742)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (535982664954101391/1000000000000000000:ℚ) (4026317007881,4031580020165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (2414697937/12848736000:ℚ) (257078210056,261411833610)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (529064715963101391/1000000000000000000:ℚ) (3950735661496,3956007522710)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (116008545850,118393518742), powerIntervalFromScaled (6508454567/25697472000:ℚ) (494147465853,500980356828)⟩,⟨powerIntervalFromScaled (237638756399860057/500000000000000000:ℚ) (3378764631696,3384033105386), powerIntervalFromScaled (713217254224997333/1000000000000000000:ℚ) (6107906924843,6112232288790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435), powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364)⟩,⟨powerIntervalFromScaled (213142438823060057/500000000000000000:ℚ) (2882952635539,2888106040339), powerIntervalFromScaled (684473309733297333/1000000000000000000:ℚ) (5752173605320,5756743056584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/12848736000:ℚ) (257078210056,261411833610), powerIntervalFromScaled (1595946611/5139494400:ℚ) (772137306099,781220365739)⟩,⟨powerIntervalFromScaled (223626755954310057/500000000000000000:ℚ) (3092126970003,3097342744384), powerIntervalFromScaled (699110287804397333/1000000000000000000:ℚ) (5932481300310,5936930859970)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (494147465853,500980356828), powerIntervalFromScaled (1077816421/3426329600:ℚ) (794323279362,803563374901)⟩,⟨powerIntervalFromScaled (321281901020658537/500000000000000000:ℚ) (5245712051903,5250574011249), powerIntervalFromScaled (75841663066803311/100000000000000000:ℚ) (6680665149551,6684535721916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1374171330554,1386681654462)⟩,⟨powerIntervalFromScaled (292125987042608537/500000000000000000:ℚ) (4566001551692,4571144309803), powerIntervalFromScaled (70978593399403311/100000000000000000:ℚ) (6065089303002,6069445655462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/5139494400:ℚ) (772137306099,781220365739), powerIntervalFromScaled (19109803291/51394944000:ℚ) (1145606435257,1156996609694)⟩,⟨powerIntervalFromScaled (303610239281008537/500000000000000000:ℚ) (4830187936233,4835237709977), powerIntervalFromScaled (73061764664343311/100000000000000000:ℚ) (6326488265928,6330648787402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (794323279362,803563374901), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1173061976694,1184597014884)⟩,⟨powerIntervalFromScaled (687526019404095661/1000000000000000000:ℚ) (5789634251253,5794179453064), powerIntervalFromScaled (801122795596202759/1000000000000000000:ℚ) (7236429910072,7239791700939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1374171330554,1386681654462), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (620462098947395661/1000000000000000000:ℚ) (4984602299489,4989588044192), powerIntervalFromScaled (743137990477002759/1000000000000000000:ℚ) (6485254383599,6489288355984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/51394944000:ℚ) (1145606435257,1156996609694), powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567)⟩,⟨powerIntervalFromScaled (644622573035795661/1000000000000000000:ℚ) (5270247031615,5275096386054), powerIntervalFromScaled (765994480006702759/1000000000000000000:ℚ) (6778258625474,6782044505618)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1173061976694,1184597014884), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1392755254935,1405348560678)⟩,⟨powerIntervalFromScaled (92287663557536771/125000000000000000:ℚ) (6423775472601,6427859117726), powerIntervalFromScaled (198955657420989257/250000000000000000:ℚ) (7166699042779,7170128129752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172)⟩,⟨powerIntervalFromScaled (83387423276361771/125000000000000000:ℚ) (5540436736760,5545136602543), powerIntervalFromScaled (182258323927464257/250000000000000000:ℚ) (6306486035836,6310662098115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1600185874874,1613631478567), powerIntervalFromScaled (381364945/822319104:ℚ) (1858651022853,1872987379907)⟩,⟨powerIntervalFromScaled (86442178317174271/125000000000000000:ℚ) (5838975431529,5843488162836), powerIntervalFromScaled (188277559966489257/250000000000000000:ℚ) (6612590824955,6616519263436)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1392755254935,1405348560678), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1633078426166,1646647415111)⟩,⟨powerIntervalFromScaled (373416106042649461/500000000000000000:ℚ) (6532335371224,6536330738076), powerIntervalFromScaled (401970978450515701/500000000000000000:ℚ) (7273606194642,7276931712762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172), powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518)⟩,⟨powerIntervalFromScaled (335831211022299461/500000000000000000:ℚ) (5595804621147,5600471487912), powerIntervalFromScaled (366491579076165701/500000000000000000:ℚ) (6356389591080,6360526711491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381364945/822319104:ℚ) (1858651022853,1872987379907), powerIntervalFromScaled (25410477653/51394944000:ℚ) (2138269420663,2153384094210)⟩,⟨powerIntervalFromScaled (348079272087699461/500000000000000000:ℚ) (5895979115624,5900453589302), powerIntervalFromScaled (378676190054615701/500000000000000000:ℚ) (6666994582301,6670876855424)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1633078426166,1646647415111), powerIntervalFromScaled (31007339963/68526592000:ℚ) (1761066581221,1775087321283)⟩,⟨powerIntervalFromScaled (152835486936267449/200000000000000000:ℚ) (6754816745879,6758623154090), powerIntervalFromScaled (794032121358474511/1000000000000000000:ℚ) (7143190506104,7146642061869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2530035241681,2545962602844)⟩,⟨powerIntervalFromScaled (137417981305047449/200000000000000000:ℚ) (5784277908834,5788826599337), powerIntervalFromScaled (719071112378874511/1000000000000000000:ℚ) (6181172333189,6185443675230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25410477653/51394944000:ℚ) (2138269420663,2153384094210), powerIntervalFromScaled (104792247793/205579776000:ℚ) (2286092510967,2301549465342)⟩,⟨powerIntervalFromScaled (142306244055087449/200000000000000000:ℚ) (6086855966451,6091196619675), powerIntervalFromScaled (743513021908774511/1000000000000000000:ℚ) (6490029083796,6494059163302)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (31007339963/68526592000:ℚ) (1761066581221,1775087321283), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1894318580264,1908764372976)⟩,⟨powerIntervalFromScaled (764986964593445551/1000000000000000000:ℚ) (6765257416054,6769054695755), powerIntervalFromScaled (49671675893529901/62500000000000000:ℚ) (7152571177233,7156013780506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2530035241681,2545962602844), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040)⟩,⟨powerIntervalFromScaled (686027021687045551/1000000000000000000:ℚ) (5771230079684,5775787238697), powerIntervalFromScaled (44865621765654901/62500000000000000:ℚ) (6165865884881,6170148616523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104792247793/205579776000:ℚ) (2286092510967,2301549465342), powerIntervalFromScaled (1058260637/2015488000:ℚ) (2439299980103,2455065525993)⟩,⟨powerIntervalFromScaled (710356849291745551/1000000000000000000:ℚ) (6072206880737,6076558111947), powerIntervalFromScaled (46390263832617401/62500000000000000:ℚ) (6473879847339,6477923073218)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1894318580264,1908764372976), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2032867844007,2047710066134)⟩,⟨powerIntervalFromScaled (191165830332721751/250000000000000000:ℚ) (6761082715387,6764883647897), powerIntervalFromScaled (794330501654856399/1000000000000000000:ℚ) (7147106412980,7150554233727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2839201948100,2855571934693)⟩,⟨powerIntervalFromScaled (170969283618746751/250000000000000000:ℚ) (5744866703694,5749440844214), powerIntervalFromScaled (715542536712856399/1000000000000000000:ℚ) (6136976678833,6141280758402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1058260637/2015488000:ℚ) (2439299980103,2455065525993), powerIntervalFromScaled (22218584431/41115955200:ℚ) (2597922218974,2613960883204)⟩,⟨powerIntervalFromScaled (177009559905971751/250000000000000000:ℚ) (6043317194935,6047689138426), powerIntervalFromScaled (739832361670956399/1000000000000000000:ℚ) (6443216717152,6447284745341)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2032867844007,2047710066134), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2176746917563,2191955061475)⟩,⟨powerIntervalFromScaled (381603772237395613/500000000000000000:ℚ) (6742314555954,6746131864644), powerIntervalFromScaled (24774510348256779/31250000000000000:ℚ) (7126821973077,7130289107902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2839201948100,2855571934693), powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748)⟩,⟨powerIntervalFromScaled (340321048773745613/500000000000000000:ℚ) (5705268098425,5709867419218), powerIntervalFromScaled (11127358136483077/15625000000000000:ℚ) (6094590573240,6098925620952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22218584431/41115955200:ℚ) (2597922218974,2613960883204), powerIntervalFromScaled (14280407417/25697472000:ℚ) (2761988908145,2778263467212)⟩,⟨powerIntervalFromScaled (352288351950545613/500000000000000000:ℚ) (6000267464391,6004669904163), powerIntervalFromScaled (2876089428310613/3906250000000000:ℚ) (6398123279457,6402227401481)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2176746917563,2191955061475), powerIntervalFromScaled (105623368613/205579776000:ℚ) (2325987520113,2341529232127)⟩,⟨powerIntervalFromScaled (152124176804258207/200000000000000000:ℚ) (6709007329246,6712853515526), powerIntervalFromScaled (197527421503680681/250000000000000000:ℚ) (7091775747021,7095276056240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3167826891271,3184498651226)⟩,⟨powerIntervalFromScaled (135264788422278207/200000000000000000:ℚ) (5652545959677,5657178193233), powerIntervalFromScaled (176919335722005681/250000000000000000:ℚ) (6038824349513,6043199496339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/25697472000:ℚ) (2761988908145,2778263467212), powerIntervalFromScaled (39131198839/68526592000:ℚ) (2931529053909,2948000566002)⟩,⟨powerIntervalFromScaled (139994750126758207/200000000000000000:ℚ) (5943172536863,5947614738271), powerIntervalFromScaled (182896371739130681/250000000000000000:ℚ) (6338716923455,6342867899117)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (105623368613/205579776000:ℚ) (2325987520113,2341529232127), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2480620590335,2496461707175)⟩,⟨powerIntervalFromScaled (756904805782919711/1000000000000000000:ℚ) (6661248008027,6665135187693), powerIntervalFromScaled (786308191456957037/1000000000000000000:ℚ) (7042057858892,7045604804008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3167826891271,3184498651226), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351)⟩,⟨powerIntervalFromScaled (670924885565319711/1000000000000000000:ℚ) (5586843626662,5591515887669), powerIntervalFromScaled (702124254341157037/1000000000000000000:ℚ) (5969825969811,5974249706919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39131198839/68526592000:ℚ) (2931529053909,2948000566002), powerIntervalFromScaled (60271966849/102789888000:ℚ) (3106571021589,3123198857199)⟩,⟨powerIntervalFromScaled (694231090780519711/1000000000000000000:ℚ) (5872181892725,5876672434348), powerIntervalFromScaled (725754038077357037/1000000000000000000:ℚ) (6265149165366,6269357055713)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2480620590335,2496461707175), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2806184232587,2822514602922)⟩,⟨powerIntervalFromScaled (735487629187233409/1000000000000000000:ℚ) (6388095715114,6392207801573), powerIntervalFromScaled (791337989773016351/1000000000000000000:ℚ) (7107863626201,7111348737575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286)⟩,⟨powerIntervalFromScaled (646290172550833409/1000000000000000000:ℚ) (5290146676897,5294985687411), powerIntervalFromScaled (705450592367516351/1000000000000000000:ℚ) (6011126530172,6015521319091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/102789888000:ℚ) (3106571021589,3123198857199), powerIntervalFromScaled (2114076801/3426329600:ℚ) (3473270861798,3490082850365)⟩,⟨powerIntervalFromScaled (668730804442933409/1000000000000000000:ℚ) (5560212480186,5564900650458), powerIntervalFromScaled (728742946647616351/1000000000000000000:ℚ) (6302822575839,6307001474603)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2806184232587,2822514602922), powerIntervalFromScaled (20229175753/34263296000:ℚ) (3153671245685,3170333339866)⟩,⟨powerIntervalFromScaled (360666886926170491/500000000000000000:ℚ) (6209564749971,6213814821177), powerIntervalFromScaled (776974102063427123/1000000000000000000:ℚ) (6920449683252,6924108568620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4075720992760,4092458976795)⟩,⟨powerIntervalFromScaled (314560605079720491/500000000000000000:ℚ) (5086401329639,5091341093809), powerIntervalFromScaled (687827222477227123/1000000000000000000:ℚ) (5793334540281,5797877327867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2114076801/3426329600:ℚ) (3473270861798,3490082850365), powerIntervalFromScaled (66572641211/102789888000:ℚ) (3862303648626,3879117729384)⟩,⟨powerIntervalFromScaled (325227667450270491/500000000000000000:ℚ) (5339952882367,5344765533346), powerIntervalFromScaled (710265439142327123/1000000000000000000:ℚ) (6071067097634,6075419149748)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (20229175753/34263296000:ℚ) (3153671245685,3170333339866), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3523304889872,3540127852837)⟩,⟨powerIntervalFromScaled (43917805121514127/62500000000000000:ℚ) (5976780572350,5981199463501), powerIntervalFromScaled (758162913769585881/1000000000000000000:ℚ) (6677405292539,6681278658691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4075720992760,4092458976795), powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941)⟩,⟨powerIntervalFromScaled (37979048158364127/62500000000000000:ℚ) (4835344134132,4840391882928), powerIntervalFromScaled (665957939062085881/1000000000000000000:ℚ) (5526613511973,5531321492778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66572641211/102789888000:ℚ) (3862303648626,3879117729384), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4273876103493,4290497692681)⟩,⟨powerIntervalFromScaled (39227993622489127/62500000000000000:ℚ) (5069034990527,5073982807224), powerIntervalFromScaled (687299673475485881/1000000000000000000:ℚ) (5786854073861,5791401087345)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3523304889872,3540127852837), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (341551153898231759/1000000000000000000:ℚ) (2086626104182,2091326573834), powerIntervalFromScaled (387679755506512769/500000000000000000:ℚ) (6899481837157,6903159715042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (340151631647062769/500000000000000000:ℚ) (5701125569110,5705727501345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4273876103493,4290497692681), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (350151194825462769/500000000000000000:ℚ) (5947243274325,5951682666788)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12589799644432,12603106920179)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452432412671468241/1000000000000000000:ℚ) (3144494399645,3149722551624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12589799644432,12603106920179), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (768343152331485881/1000000000000000000:ℚ) (6808596887236,6812356027536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (859600263119485881/1000000000000000000:ℚ) (8019685508910,8022227239252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388)⟩,⟨powerIntervalFromScaled (3516270282649271/125000000000000000:ℚ) (54674315592,55084791048), powerIntervalFromScaled (953129473376885881/1000000000000000000:ℚ) (9323705564987,9324643109641)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934), powerIntervalFromScaled (24291105191/17131648000:ℚ) (21408829735270,21483716340563)⟩,⟨powerIntervalFromScaled (494859999266395661/1000000000000000000:ℚ) (3583741197395,3589025747635), powerIntervalFromScaled (773546757588702759/1000000000000000000:ℚ) (6875964417111,6879663488117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (296642737/205579776:ℚ) (22241919349039,22323628930391)⟩,⟨powerIntervalFromScaled (585414251421395661/1000000000000000000:ℚ) (4579257606831,4584396211838), powerIntervalFromScaled (857538016571502759/1000000000000000000:ℚ) (7991635508547,7994208568566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388), powerIntervalFromScaled (75815872549/51394944000:ℚ) (23338376084758,23429284789600)⟩,⟨powerIntervalFromScaled (678203926070395661/1000000000000000000:ℚ) (5675480538396,5680098540953), powerIntervalFromScaled (968103602492402759/1000000000000000000:ℚ) (9538145935107,9538793584261)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (24291105191/17131648000:ℚ) (21408829735270,21483716340563), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23478036374958,23570134159236)⟩,⟨powerIntervalFromScaled (304211556529208537/500000000000000000:ℚ) (4844149017922,4849193290615), powerIntervalFromScaled (90946479317693311/100000000000000000:ℚ) (8707236430011,8708967379888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22241919349039,22323628930391), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331)⟩,⟨powerIntervalFromScaled (345866037217658537/500000000000000000:ℚ) (5841372990718,5845884128953), powerIntervalFromScaled (98503516498643311/100000000000000000:ℚ) (9782456904644,9782765860299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75815872549/51394944000:ℚ) (23338376084758,23429284789600), powerIntervalFromScaled (2632206991/1713164800:ℚ) (25504425942483,25614197966588)⟩,⟨powerIntervalFromScaled (400688874003608537/500000000000000000:ℚ) (7239789503454,7243148027620), powerIntervalFromScaled (111387117391213311/100000000000000000:ℚ) (11700941111155,11703584463916)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23478036374958,23570134159236), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25650949928119,25762029562504)⟩,⟨powerIntervalFromScaled (721867178686774001/1000000000000000000:ℚ) (6216263998795,6220509023911), powerIntervalFromScaled (1045641065060397333/1000000000000000000:ℚ) (10671688675935,10672686332929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845)⟩,⟨powerIntervalFromScaled (796793118394874001/1000000000000000000:ℚ) (7179451251846,7182868104315), powerIntervalFromScaled (1111620655594497333/1000000000000000000:ℚ) (11666520823615,11669106966637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2632206991/1713164800:ℚ) (25504425942483,25614197966588), powerIntervalFromScaled (82116546911/51394944000:ℚ) (27774894201863,27905352709298)⟩,⟨powerIntervalFromScaled (924506135439274001/1000000000000000000:ℚ) (8918094914408,8919561314412), powerIntervalFromScaled (1259973379739797333/1000000000000000000:ℚ) (14001948598205,14008727748323)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25650949928119,25762029562504), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26776535554287,26897787721358)⟩,⟨powerIntervalFromScaled (222114800600029767/250000000000000000:ℚ) (8415437629999,8417522561629), powerIntervalFromScaled (266426429241130251/250000000000000000:ℚ) (10971274096264,10972736598820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986)⟩,⟨powerIntervalFromScaled (238462633951529767/250000000000000000:ℚ) (9333996515367,9334920308269), powerIntervalFromScaled (281611685906830251/250000000000000000:ℚ) (11893860464622,11896827154780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82116546911/51394944000:ℚ) (27774894201863,27905352709298), powerIntervalFromScaled (55794477001/34263296000:ℚ) (28949516773321,29091019375892)⟩,⟨powerIntervalFromScaled (275213407443629767/250000000000000000:ℚ) (11502286501209,11504601692958), powerIntervalFromScaled (321257220604480251/250000000000000000:ℚ) (14409363649863,14416934649572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26776535554287,26897787721358), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27928331295645,28060219600597)⟩,⟨powerIntervalFromScaled (473824551955610057/500000000000000000:ℚ) (9245606937171,9246648312534), powerIntervalFromScaled (1131196027389342107/1000000000000000000:ℚ) (11966975112407,11970065526238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012)⟩,⟨powerIntervalFromScaled (503918565422310057/500000000000000000:ℚ) (10114361266522,10114526653850), powerIntervalFromScaled (1186400737730842107/1000000000000000000:ℚ) (12827057105406,12831650222868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55794477001/34263296000:ℚ) (28949516773321,29091019375892), powerIntervalFromScaled (21316721023/12848736000:ℚ) (30150518876005,30303541786523)⟩,⟨powerIntervalFromScaled (582473612907310057/500000000000000000:ℚ) (12490593614019,12494588662738), powerIntervalFromScaled (1355528245981942107/1000000000000000000:ℚ) (15575145784690,15585072751320)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27928331295645,28060219600597), powerIntervalFromScaled (167798991413/102789888000:ℚ) (29106428459629,29249423294487)⟩,⟨powerIntervalFromScaled (503385077394917077/500000000000000000:ℚ) (10098767739999,10098910466120), powerIntervalFromScaled (1196668138610201391/1000000000000000000:ℚ) (12989073373903,12993959033603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823)⟩,⟨powerIntervalFromScaled (530731030220817077/500000000000000000:ℚ) (10907695451629,10909058307800), powerIntervalFromScaled (1246037097443801391/1000000000000000000:ℚ) (13776929026759,13783278120707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21316721023/12848736000:ℚ) (30150518876005,30303541786523), powerIntervalFromScaled (34736821073/20557977600:ℚ) (31377989200718,31543015258125)⟩,⟨powerIntervalFromScaled (614494456412917077/500000000000000000:ℚ) (13503223210923,13509056346014), powerIntervalFromScaled (1426027334974001391/1000000000000000000:ℚ) (16768949788371,16781419703384)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (29106428459629,29249423294487), powerIntervalFromScaled (112916106669/68526592000:ℚ) (29705368218605,29854094812395)⟩,⟨powerIntervalFromScaled (273883921237701909/250000000000000000:ℚ) (11421439237651,11423622286444), powerIntervalFromScaled (1200969762094435531/1000000000000000000:ℚ) (13057140819445,13062150254687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30164320987736,30317477596502)⟩,⟨powerIntervalFromScaled (286109271868976909/250000000000000000:ℚ) (12171559497604,12174999513319), powerIntervalFromScaled (1247308040505135531/1000000000000000000:ℚ) (13797402674028,13803790679418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34736821073/20557977600:ℚ) (31377989200718,31543015258125), powerIntervalFromScaled (350518547911/205579776000:ℚ) (32001677296338,32172888039891)⟩,⟨powerIntervalFromScaled (330672939764926909/250000000000000000:ℚ) (15028623945956,15037430174427), powerIntervalFromScaled (1432849084844035531/1000000000000000000:ℚ) (16885925051854,16898650873098)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (112916106669/68526592000:ℚ) (29705368218605,29854094812395), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30310916932001,30465495388430)⟩,⟨powerIntervalFromScaled (70356601209179433/62500000000000000:ℚ) (11882463622398,11885411085186), powerIntervalFromScaled (1233001439060190491/1000000000000000000:ℚ) (13567488631056,13573442199858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30164320987736,30317477596502), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113)⟩,⟨powerIntervalFromScaled (73225056016248183/62500000000000000:ℚ) (12594645523282,12598824147445), powerIntervalFromScaled (1276233562628490491/1000000000000000000:ℚ) (14265930318599,14273220624615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (350518547911/205579776000:ℚ) (32001677296338,32172888039891), powerIntervalFromScaled (29472407091/17131648000:ℚ) (32632015104641,32809533691723)⟩,⟨powerIntervalFromScaled (84708532945010683/62500000000000000:ℚ) (15571937145125,15581857450274), powerIntervalFromScaled (1467405269389490491/1000000000000000000:ℚ) (17482371168065,17496419821092)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30310916932001,30465495388430), powerIntervalFromScaled (345048994369/205579776000:ℚ) (30923085621310,31083636868357)⟩,⟨powerIntervalFromScaled (577927106686097933/500000000000000000:ℚ) (12348833046587,12352580003122), powerIntervalFromScaled (632510003442089859/500000000000000000:ℚ) (14083714376301,14090651091714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780)⟩,⟨powerIntervalFromScaled (599334598045247933/500000000000000000:ℚ) (13020723562100,13025666711538), powerIntervalFromScaled (652535150113239859/500000000000000000:ℚ) (14737871886705,14746093483298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29472407091/17131648000:ℚ) (32632015104641,32809533691723), powerIntervalFromScaled (356819222273/205579776000:ℚ) (33269013344065,33452963737584)⟩,⟨powerIntervalFromScaled (693982015318097933/500000000000000000:ℚ) (16120967163441,16132041018309), powerIntervalFromScaled (750976346903439859/500000000000000000:ℚ) (18085112321058,18100527562545)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (345048994369/205579776000:ℚ) (30923085621310,31083636868357), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31541885225061,31708531009856)⟩,⟨powerIntervalFromScaled (29649505647006059/25000000000000000:ℚ) (12820435164825,12825016387935), powerIntervalFromScaled (324256025285803127/250000000000000000:ℚ) (14605704050826,14613662612662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181)⟩,⟨powerIntervalFromScaled (30641013969483559/25000000000000000:ℚ) (13449668576091,13455401686046), powerIntervalFromScaled (333454172468928127/250000000000000000:ℚ) (15213098453712,15222279828385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (356819222273/205579776000:ℚ) (33269013344065,33452963737584), powerIntervalFromScaled (179984779727/102789888000:ℚ) (33912682655043,34103189618589)⟩,⟨powerIntervalFromScaled (35514324953893559/25000000000000000:ℚ) (16675605691673,16687872241444), powerIntervalFromScaled (384122490504128127/250000000000000000:ℚ) (18694037898583,18710863152264)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31541885225061,31708531009856), powerIntervalFromScaled (351349668731/205579776000:ℚ) (32167326600191,32340189483969)⟩,⟨powerIntervalFromScaled (1216082443410290071/1000000000000000000:ℚ) (13297160704746,13302610659746), powerIntervalFromScaled (664506194009867129/500000000000000000:ℚ) (15133346586863,15142365380813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603)⟩,⟨powerIntervalFromScaled (1252513585673890071/1000000000000000000:ℚ) (13881358281306,13887906306605), powerIntervalFromScaled (681235600341567129/500000000000000000:ℚ) (15691483771595,15701652910193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179984779727/102789888000:ℚ) (33912682655043,34103189618589), powerIntervalFromScaled (24207993109/13705318400:ℚ) (34563033601247,34760222694318)⟩,⟨powerIntervalFromScaled (1453162186408490071/1000000000000000000:ℚ) (17235746992774,17249245054488), powerIntervalFromScaled (785507854527317129/500000000000000000:ℚ) (19309039783033,19327318139020)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (32167326600191,32340189483969), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32799420523385,32978623876517)⟩,⟨powerIntervalFromScaled (1246159679121393181/1000000000000000000:ℚ) (13778903282146,13785256126380), powerIntervalFromScaled (1360983563112062883/1000000000000000000:ℚ) (15666533683158,15676650780039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603), powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972)⟩,⟨powerIntervalFromScaled (1279286906554293181/1000000000000000000:ℚ) (14315673010677,14323060427007), powerIntervalFromScaled (1391032333057562883/1000000000000000000:ℚ) (16172904140071,16184088527680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24207993109/13705318400:ℚ) (34563033601247,34760222694318), powerIntervalFromScaled (45783779227/25697472000:ℚ) (35220076670811,35424074244107)⟩,⟨powerIntervalFromScaled (1485730379226993181/1000000000000000000:ℚ) (17801287764734,17816055827081), powerIntervalFromScaled (1605528599871062883/1000000000000000000:ℚ) (19930012222460,19949786436660)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32799420523385,32978623876517), powerIntervalFromScaled (119216781031/68526592000:ℚ) (33438177692379,33623845689476)⟩,⟨powerIntervalFromScaled (1276210771783128271/1000000000000000000:ℚ) (14265559232087,14272848814587), powerIntervalFromScaled (348234087577582311/250000000000000000:ℚ) (16205159649126,16216412804235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856)⟩,⟨powerIntervalFromScaled (1305959178587828271/1000000000000000000:ℚ) (14752495587495,14760746392763), powerIntervalFromScaled (354874654387082311/250000000000000000:ℚ) (16657238287455,16669464909387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45783779227/25697472000:ℚ) (35220076670811,35424074244107), powerIntervalFromScaled (369420570997/205579776000:ℚ) (35883822277513,36094755468304)⟩,⟨powerIntervalFromScaled (1518276386525728271/1000000000000000000:ℚ) (18372127014065,18388203237260), powerIntervalFromScaled (410006832048282311/250000000000000000:ℚ) (20556851711340,20578164204964)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (33438177692379,33623845689476), powerIntervalFromScaled (718451023367/411159552000:ℚ) (33760058315820,33949005450383)⟩,⟨powerIntervalFromScaled (26464947478622743/20000000000000000:ℚ) (15037820447439,15046645300913), powerIntervalFromScaled (696091705768720263/500000000000000000:ℚ) (16192401882109,16203627827081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856), powerIntervalFromScaled (24028061697/13705318400:ℚ) (34005451660950,34196908285042)⟩,⟨powerIntervalFromScaled (26990837488974743/20000000000000000:ℚ) (15475054717095,15484774333478), powerIntervalFromScaled (708486847501670263/500000000000000000:ℚ) (16614097686474,16626230642387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (369420570997/205579776000:ℚ) (35883822277513,36094755468304), powerIntervalFromScaled (29679659167/16446382080:ℚ) (36218211766554,36432660687117)⟩,⟨powerIntervalFromScaled (31356236648890743/20000000000000000:ℚ) (19251707377182,19269849062986), powerIntervalFromScaled (820274467605420263/500000000000000000:ℚ) (20566375879284,20587711960114)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (718451023367/411159552000:ℚ) (33760058315820,33949005450383), powerIntervalFromScaled (180400340137/102789888000:ℚ) (34083608727234,34275866342323)⟩,⟨powerIntervalFromScaled (1338422647165156541/1000000000000000000:ℚ) (15289681044553,15299019106151), powerIntervalFromScaled (351992996324355017/250000000000000000:ℚ) (16460581046730,16472382002605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (34005451660950,34196908285042), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454)⟩,⟨powerIntervalFromScaled (1362961981678156541/1000000000000000000:ℚ) (15699717692649,15709904018382), powerIntervalFromScaled (357742774577630017/250000000000000000:ℚ) (16853697045502,16866352244796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29679659167/16446382080:ℚ) (36218211766554,36432660687117), powerIntervalFromScaled (62095151363/34263296000:ℚ) (36554280761944,36772277489491)⟩,⟨powerIntervalFromScaled (1584237992238556541/1000000000000000000:ℚ) (19546212989219,19565059322691), powerIntervalFromScaled (414403275003555017/250000000000000000:ℚ) (20878716436812,20900829554896)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (34083608727234,34275866342323), powerIntervalFromScaled (241583899243/137053184000:ℚ) (34408830242196,34604429780056)⟩,⟨powerIntervalFromScaled (1353590953961122763/1000000000000000000:ℚ) (15542732470568,15552592187497), powerIntervalFromScaled (1423755052383353797/1000000000000000000:ℚ) (16730042689078,16742427747420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34618554904423,34816317102217)⟩,⟨powerIntervalFromScaled (1376356284378522763/1000000000000000000:ℚ) (15924958141549,15935617026892), powerIntervalFromScaled (1444943784599453797/1000000000000000000:ℚ) (17093943067128,17107126848137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62095151363/34263296000:ℚ) (36554280761944,36772277489491), powerIntervalFromScaled (748292153537/411159552000:ℚ) (36892030545006,37113607253795)⟩,⟨powerIntervalFromScaled (1600658157432122763/1000000000000000000:ℚ) (19842008013364,19861568517951), powerIntervalFromScaled (1674672799757253797/1000000000000000000:ℚ) (21192446368876,21215346761603)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (241583899243/137053184000:ℚ) (34408830242196,34604429780056), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34735724171578,34934697173346)⟩,⟨powerIntervalFromScaled (1368752156907698077/1000000000000000000:ℚ) (15796962647290,15807352427821), powerIntervalFromScaled (179941558049769447/125000000000000000:ℚ) (17000774512150,17013752725228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34618554904423,34816317102217), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550)⟩,⟨powerIntervalFromScaled (1389724623130398077/1000000000000000000:ℚ) (16150762206891,16161899442402), powerIntervalFromScaled (182361447739819447/125000000000000000:ℚ) (17334821489439,17348540128992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748292153537/411159552000:ℚ) (36892030545006,37113607253795), powerIntervalFromScaled (22101249727/12092928000:ℚ) (37231462392630,37456651353685)⟩,⟨powerIntervalFromScaled (1617072187188698077/1000000000000000000:ℚ) (20139080565707,20159364723476), powerIntervalFromScaled (211465985304006947/125000000000000000:ℚ) (21507553547514,21531251410608)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34735724171578,34934697173346), powerIntervalFromScaled (731052372091/411159552000:ℚ) (35064291821590,35266669927003)⟩,⟨powerIntervalFromScaled (1383906120002089053/1000000000000000000:ℚ) (16052359632960,16063287846426), powerIntervalFromScaled (727652037231358497/500000000000000000:ℚ) (17272764352846,17286344733616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35237592521748,35441772381797)⟩,⟨powerIntervalFromScaled (1403066840025489053/1000000000000000000:ℚ) (16377116162023,16388737478656), powerIntervalFromScaled (736407159971058497/500000000000000000:ℚ) (17576318179314,17590577892815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22101249727/12092928000:ℚ) (37231462392630,37456651353685), powerIntervalFromScaled (251530942633/137053184000:ℚ) (37572577577303,37801411158140)⟩,⟨powerIntervalFromScaled (1633479942107289053/1000000000000000000:ℚ) (20437418881289,20458436132933), powerIntervalFromScaled (854389098788208497/500000000000000000:ℚ) (21824025962106,21848531449608)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (731052372091/411159552000:ℚ) (35064291821590,35266669927003), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35394534493813,35600349440920)⟩,⟨powerIntervalFromScaled (139905270862482663/100000000000000000:ℚ) (16308911618706,16320386595505), powerIntervalFromScaled (73553486859435433/50000000000000000:ℚ) (17546000178553,17560191700640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35237592521748,35441772381797), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454)⟩,⟨powerIntervalFromScaled (141638277864062663/100000000000000000:ℚ) (16604006407769,16616117476979), powerIntervalFromScaled (74335591497105433/50000000000000000:ℚ) (17818419129726,17833226071235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (251530942633/137053184000:ℚ) (37572577577303,37801411158140), powerIntervalFromScaled (18943579127/10278988800:ℚ) (37915377367145,38147888031501)⟩,⟨powerIntervalFromScaled (164988128419612663/100000000000000000:ℚ) (20737011311310,20758771056162), powerIntervalFromScaled (86291179812340433/50000000000000000:ℚ) (22141851716685,22167174940945)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35394534493813,35600349440920), powerIntervalFromScaled (737353046453/411159552000:ℚ) (35726453485237,35935737110114)⟩,⟨powerIntervalFromScaled (353547947378774851/250000000000000000:ℚ) (16566606925135,16578636956734), powerIntervalFromScaled (743414654326398209/500000000000000000:ℚ) (17820470083857,17835281681543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197)⟩,⟨powerIntervalFromScaled (357418071002949851/250000000000000000:ℚ) (16831419469742,16844025903591), powerIntervalFromScaled (750291972380548209/500000000000000000:ℚ) (18061110457135,18076470719456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18943579127/10278988800:ℚ) (37915377367145,38147888031501), powerIntervalFromScaled (760893502261/411159552000:ℚ) (38259863025945,38496083333498)⟩,⟨powerIntervalFromScaled (416569019212074851/250000000000000000:ℚ) (21037846320466,21060357916501), powerIntervalFromScaled (871431965495598209/500000000000000000:ℚ) (22461019027323,22487170058985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (737353046453/411159552000:ℚ) (35726453485237,35935737110114), powerIntervalFromScaled (370251691817/205579776000:ℚ) (36060050088298,36272834324760)⟩,⟨powerIntervalFromScaled (714661615373406227/500000000000000000:ℚ) (16825433999053,16838027337991), powerIntervalFromScaled (187822830796241503/125000000000000000:ℚ) (18096162287369,18111602855575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197), powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914)⟩,⟨powerIntervalFromScaled (721467601304656227/500000000000000000:ℚ) (17059341995762,17072449347020), powerIntervalFromScaled (189303812348166503/125000000000000000:ℚ) (18304378398973,18320298013739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (760893502261/411159552000:ℚ) (38259863025945,38496083333498), powerIntervalFromScaled (127340639907/68526592000:ℚ) (38606035813188,38845998419295)⟩,⟨powerIntervalFromScaled (841332092408806227/500000000000000000:ℚ) (21339912484360,21363185248212), powerIntervalFromScaled (219987381977929003/125000000000000000:ℚ) (22781516219622,22808505087618)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (36060050088298,36272834324760), powerIntervalFromScaled (49576914721/27410636800:ℚ) (36395325590910,36611642470231)⟩,⟨powerIntervalFromScaled (1444446901705786627/1000000000000000000:ℚ) (17085381410318,17098546270216), powerIntervalFromScaled (1518329609269048127/1000000000000000000:ℚ) (18373065128680,18389143522961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727)⟩,⟨powerIntervalFromScaled (1456171382313986627/1000000000000000000:ℚ) (17287760753357,17301374515617), powerIntervalFromScaled (1528251327918648127/1000000000000000000:ℚ) (18548209311212,18564694248974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127340639907/68526592000:ℚ) (38606035813188,38845998419295), powerIntervalFromScaled (767194176623/411159552000:ℚ) (38953896984090,39197634639516)⟩,⟨powerIntervalFromScaled (1699045474194786627/1000000000000000000:ℚ) (21643198487005,21667241693977), powerIntervalFromScaled (1776928826197548127/1000000000000000000:ℚ) (23103331726276,23131168417820)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (49576914721/27410636800:ℚ) (36395325590910,36611642470231), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36732281276503,36952162927133)⟩,⟨powerIntervalFromScaled (364890668266529879/250000000000000000:ℚ) (17346437848788,17360182404355), powerIntervalFromScaled (1534070057667463867/1000000000000000000:ℚ) (18651167065409,18667892101944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020)⟩,⟨powerIntervalFromScaled (367345168098279879/250000000000000000:ℚ) (17516662627352,17530788235135), powerIntervalFromScaled (1542046269556163867/1000000000000000000:ℚ) (18792589665993,18809645836311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (767194176623/411159552000:ℚ) (38953896984090,39197634639516), powerIntervalFromScaled (192586128451/102789888000:ℚ) (39303447789633,39550993340281)⟩,⟨powerIntervalFromScaled (428854953096029879/250000000000000000:ℚ) (21947693118408,21972516002484), powerIntervalFromScaled (1793953098982263867/1000000000000000000:ℚ) (23426454084712,23455148545291)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36732281276503,36952162927133), powerIntervalFromScaled (749954395177/411159552000:ℚ) (37070918424055,37294397071345)⟩,⟨powerIntervalFromScaled (1474670416769063511/1000000000000000000:ℚ) (17608592121411,17622924508459), powerIntervalFromScaled (1549803853248271391/1000000000000000000:ℚ) (18930456670396,18947837125978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469)⟩,⟨powerIntervalFromScaled (1482562923477663511/1000000000000000000:ℚ) (17746034617536,17760677446400), powerIntervalFromScaled (1555815162560671391/1000000000000000000:ℚ) (19037506049378,19055139300914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192586128451/102789888000:ℚ) (39303447789633,39550993340281), powerIntervalFromScaled (51566323399/27410636800:ℚ) (39654689476591,39906075863242)⟩,⟨powerIntervalFromScaled (1731787068082063511/1000000000000000000:ℚ) (22253385272253,22278997026118), powerIntervalFromScaled (1810971732437971391/1000000000000000000:ℚ) (23750871934835,23780434068210)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (37070918424055,37294397071345), powerIntervalFromScaled (300611825507/164463820800:ℚ) (37240867944538,37466157204870)⟩,⟨powerIntervalFromScaled (374793530549977039/250000000000000000:ℚ) (18036398792866,18051702498169), powerIntervalFromScaled (1548311952117469141/1000000000000000000:ℚ) (18903918224350,18921236144455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469), powerIntervalFromScaled (50132622553/27410636800:ℚ) (37290553695976,37516372979769)⟩,⟨powerIntervalFromScaled (376280525934677039/250000000000000000:ℚ) (18140728230433,18156271043214), powerIntervalFromScaled (1553333529607369141/1000000000000000000:ℚ) (18993290203446,19010818934286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51566323399/27410636800:ℚ) (39654689476591,39906075863242), powerIntervalFromScaled (1550140039151/822319104000:ℚ) (39830944789075,40084263976098)⟩,⟨powerIntervalFromScaled (439387806863377039/250000000000000000:ℚ) (22737259884135,22764132669319), powerIntervalFromScaled (1810122629240269141/1000000000000000000:ℚ) (23734652771972,23764171373875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (300611825507/164463820800:ℚ) (37240867944538,37466157204870), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37411238308129,37638346274052)⟩,⟨powerIntervalFromScaled (753382479024350849/500000000000000000:ℚ) (18169577631126,18185186715262), powerIntervalFromScaled (62245198230493013/40000000000000000:ℚ) (19043117097954,19060763623894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (37290553695976,37516372979769), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069)⟩,⟨powerIntervalFromScaled (755866766596250849/500000000000000000:ℚ) (18256915862783,18272725977845), powerIntervalFromScaled (62406277758561013/40000000000000000:ℚ) (19114942075255,19132758732221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1550140039151/822319104000:ℚ) (39830944789075,40084263976098), powerIntervalFromScaled (388322594083/205579776000:ℚ) (40007623287565,40262883545613)⟩,⟨powerIntervalFromScaled (882886321251200849/500000000000000000:ℚ) (22892350833774,22919630960468), powerIntervalFromScaled (72743347316737013/40000000000000000:ℚ) (23896426778061,23926380287239)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37411238308129,37638346274052), powerIntervalFromScaled (1509359801897/822319104000:ℚ) (37582029673463,37810964449560)⟩,⟨powerIntervalFromScaled (1514353739753989991/1000000000000000000:ℚ) (18303027021529,18318943516107), powerIntervalFromScaled (1563946194151088829/1000000000000000000:ℚ) (19182604132115,19200581415313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069), powerIntervalFromScaled (150991153133/82231910400:ℚ) (37611984289244,37841239835797)⟩,⟨powerIntervalFromScaled (1518338142452589991/1000000000000000000:ℚ) (18373215537660,18389294280040), powerIntervalFromScaled (1566973732774788829/1000000000000000000:ℚ) (19236718657448,19254824653381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (388322594083/205579776000:ℚ) (40007623287565,40262883545613), powerIntervalFromScaled (30518445363/16123904000:ℚ) (40184725126737,40441934738252)⟩,⟨powerIntervalFromScaled (1773992237697589991/1000000000000000000:ℚ) (23047737422068,23075427185970), powerIntervalFromScaled (1827043223020288829/1000000000000000000:ℚ) (24058515800042,24088906647077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (1509359801897/822319104000:ℚ) (37582029673463,37810964449560), powerIntervalFromScaled (756255069539/411159552000:ℚ) (37753242198905,37984011901778)⟩,⟨powerIntervalFromScaled (304388090340637951/200000000000000000:ℚ) (18436745604289,18452971536044), powerIntervalFromScaled (1571760650558218901/1000000000000000000:ℚ) (19322377942307,19340688129285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (37611984289244,37841239835797), powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154)⟩,⟨powerIntervalFromScaled (304987182656257951/200000000000000000:ℚ) (18489625667383,18505974354759), powerIntervalFromScaled (1573783876495818901/1000000000000000000:ℚ) (19358618318643,19377015058841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30518445363/16123904000:ℚ) (40184725126737,40441934738252), powerIntervalFromScaled (779795525347/411159552000:ℚ) (40362250461012,40621417720204)⟩,⟨powerIntervalFromScaled (356441999406117951/200000000000000000:ℚ) (23203418295003,23231519986637), powerIntervalFromScaled (1835501232400818901/1000000000000000000:ℚ) (24220918457778,24251749068054)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (37753242198905,37984011901778), powerIntervalFromScaled (505220158753/274106368000:ℚ) (37924876042547,38157488800799)⟩,⟨powerIntervalFromScaled (1529525078358097041/1000000000000000000:ℚ) (18570732026290,18587269417076), powerIntervalFromScaled (1579573308337107491/1000000000000000000:ℚ) (19462437150601,19481082382974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154), powerIntervalFromScaled (151584438607/82231910400:ℚ) (37934908670941,38167629274115)⟩,⟨powerIntervalFromScaled (1531526827520897041/1000000000000000000:ℚ) (18606144670933,18622764613626), powerIntervalFromScaled (1580587355668707491/1000000000000000000:ℚ) (19480639434087,19499328316310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (779795525347/411159552000:ℚ) (40362250461012,40621417720204), powerIntervalFromScaled (12501931103/6578552832:ℚ) (40540199444557,40801332657388)⟩,⟨powerIntervalFromScaled (1790425904568797041/1000000000000000000:ℚ) (23359392104527,23387908009241), powerIntervalFromScaled (1843957693996007491/1000000000000000000:ℚ) (24383633377045,24414906170752)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (505220158753/274106368000:ℚ) (37924876042547,38157488800799), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (768553802127237231/500000000000000000:ℚ) (18704984941005,18721835807801), powerIntervalFromScaled (1587384150920579251/1000000000000000000:ℚ) (19602780385607,19621762800086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (37934908670941,38167629274115), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (769055433546937231/500000000000000000:ℚ) (18722770973904,18739663474888), powerIntervalFromScaled (1587384150920579251/1000000000000000000:ℚ) (19602780385607,19621762800086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12501931103/6578552832:ℚ) (40540199444557,40801332657388), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40718572231280,40981679715452)⟩,⟨powerIntervalFromScaled (899319972227737231/500000000000000000:ℚ) (23515657508499,23544589906467), powerIntervalFromScaled (1852412590822779251/1000000000000000000:ℚ) (24546659189490,24578376581616)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T6Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T6Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (4253796047/12848736000:ℚ) (888416475522,898291812454)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527105809161501391/1000000000000000000:ℚ) (3929415800903,3934689784516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (19036706708,19589068016), powerIntervalFromScaled (1851033307/6424368000:ℚ) (655373041397,663579154250)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525202138490701391/1000000000000000000:ℚ) (3908731897381,3914007781364)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (888416475522,898291812454), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1651007290215,1664642250655)⟩,⟨powerIntervalFromScaled (179455661708510057/500000000000000000:ℚ) (2243121665591,2247941216763), powerIntervalFromScaled (635976461257797333/1000000000000000000:ℚ) (5167451178461,5172352240228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (403447990767,409405642435), powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364)⟩,⟨powerIntervalFromScaled (213142438823060057/500000000000000000:ℚ) (2882952635539,2888106040339), powerIntervalFromScaled (684473309733297333/1000000000000000000:ℚ) (5752173605320,5756743056584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (655373041397,663579154250), powerIntervalFromScaled (5185280299/12848736000:ℚ) (1370714200667,1383208960929)⟩,⟨powerIntervalFromScaled (193527326194810057/500000000000000000:ℚ) (2504246140690,2509229946008), powerIntervalFromScaled (659280804670297333/1000000000000000000:ℚ) (5445969642936,5450723973181)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1651007290215,1664642250655), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2129481267989,2144574150605)⟩,⟨powerIntervalFromScaled (254231362235458537/500000000000000000:ℚ) (3728340747408,3733626450193), powerIntervalFromScaled (64273064823183311/100000000000000000:ℚ) (5247699066121,5252560010753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (980454432593,990906708364), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1374171330554,1386681654462)⟩,⟨powerIntervalFromScaled (292125987042608537/500000000000000000:ℚ) (4566001551692,4571144309803), powerIntervalFromScaled (70978593399403311/100000000000000000:ℚ) (6065089303002,6069445655462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/12848736000:ℚ) (1370714200667,1383208960929), powerIntervalFromScaled (11853774283/25697472000:ℚ) (1836902440929,1851170533831)⟩,⟨powerIntervalFromScaled (268901543074158537/500000000000000000:ℚ) (4046280554856,4051540888180), powerIntervalFromScaled (67075995718663311/100000000000000000:ℚ) (5584840381312,5589513845391)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2129481267989,2144574150605), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2393676621219,2409355004886)⟩,⟨powerIntervalFromScaled (565050220403895661/1000000000000000000:ℚ) (4348760710236,4353963538268), powerIntervalFromScaled (632517566684733969/1000000000000000000:ℚ) (5126506197259,5131427040662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1374171330554,1386681654462), powerIntervalFromScaled (296642737/685265920:ℚ) (1598307519887,1611745984629)⟩,⟨powerIntervalFromScaled (644811122429595661/1000000000000000000:ℚ) (5272495829181,5277344020081), powerIntervalFromScaled (708048560428233969/1000000000000000000:ℚ) (6043445695282,6047817547083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11853774283/25697472000:ℚ) (1836902440929,1851170533831), powerIntervalFromScaled (25190762251/51394944000:ℚ) (2097987020494,2113000442107)⟩,⟨powerIntervalFromScaled (594685676681795661/1000000000000000000:ℚ) (4685431839895,4690535206493), powerIntervalFromScaled (661775449390733969/1000000000000000000:ℚ) (5476055376372,5480792614141)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2393676621219,2409355004886), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627)⟩,⟨powerIntervalFromScaled (574585358610704321/1000000000000000000:ℚ) (4456221160457,4461396174274), powerIntervalFromScaled (641187461410502759/1000000000000000000:ℚ) (5229329888405,5234200172481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/685265920:ℚ) (1598307519887,1611745984629), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (658151281528304321/1000000000000000000:ℚ) (5432364603596,5437126584973), powerIntervalFromScaled (720724371543702759/1000000000000000000:ℚ) (6201913798604,6206169620067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25190762251/51394944000:ℚ) (2097987020494,2113000442107), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (604307592992104321/1000000000000000000:ℚ) (4796425547946,4801488385268), powerIntervalFromScaled (670756421483002759/1000000000000000000:ℚ) (5584797438588,5589470928446)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2972836562883,2989349168718)⟩,⟨powerIntervalFromScaled (72487655957036771/125000000000000000:ℚ) (4516487908796,4521645689620), powerIntervalFromScaled (161413691528389257/250000000000000000:ℚ) (5282561522271,5287404488275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172)⟩,⟨powerIntervalFromScaled (83387423276361771/125000000000000000:ℚ) (5540436736760,5545136602543), powerIntervalFromScaled (182258323927464257/250000000000000000:ℚ) (6306486035836,6310662098115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (28157189621/51394944000:ℚ) (2677225231200,2693383654882)⟩,⟨powerIntervalFromScaled (76187224879986771/125000000000000000:ℚ) (4856635492953,4861674796701), powerIntervalFromScaled (168831568467514257/250000000000000000:ℚ) (5640386924527,5645026648684)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2972836562883,2989349168718), powerIntervalFromScaled (120928570373/205579776000:ℚ) (3128320790575,3144964848522)⟩,⟨powerIntervalFromScaled (298500234372099461/500000000000000000:ℚ) (4712059440607,4717153424933), powerIntervalFromScaled (631198148145619179/1000000000000000000:ℚ) (5110914471276,5115842724276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2102343242422,2117367783172), powerIntervalFromScaled (2076499159/4111595520:ℚ) (2240133042624,2255488402365)⟩,⟨powerIntervalFromScaled (342974056679949461/500000000000000000:ℚ) (5770261781379,5774819567167), powerIntervalFromScaled (718247480191719179/1000000000000000000:ℚ) (6170847362793,6175126393671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28157189621/51394944000:ℚ) (2677225231200,2693383654882), powerIntervalFromScaled (19265864309/34263296000:ℚ) (2834072763334,2850436711366)⟩,⟨powerIntervalFromScaled (313226641229899461/500000000000000000:ℚ) (5054967446339,5059921723370), powerIntervalFromScaled (660759281313919179/1000000000000000000:ℚ) (5463793968684,5468538201184)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (120928570373/205579776000:ℚ) (3128320790575,3144964848522), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3288121375671,3304863739216)⟩,⟨powerIntervalFromScaled (596412266030999567/1000000000000000000:ℚ) (4705288709470,4710385099999), powerIntervalFromScaled (315192701668515701/500000000000000000:ℚ) (5101317605506,5106250385260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/4111595520:ℚ) (2240133042624,2255488402365), powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518)⟩,⟨powerIntervalFromScaled (687064108400799567/1000000000000000000:ℚ) (5783961104874,5788510001495), powerIntervalFromScaled (359602089066065701/500000000000000000:ℚ) (6182840941356,6187111038488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19265864309/34263296000:ℚ) (2834072763334,2850436711366), powerIntervalFromScaled (14820201653/25697472000:ℚ) (2995784214626,3012318513494)⟩,⟨powerIntervalFromScaled (625666788603199567/1000000000000000000:ℚ) (5045712571867,5050671068443), powerIntervalFromScaled (329905103030565701/500000000000000000:ℚ) (5452349933481,5457100658803)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3288121375671,3304863739216), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3452257016383,3469063416880)⟩,⟨powerIntervalFromScaled (118955965024327449/200000000000000000:ℚ) (4686513925623,4691616915173), powerIntervalFromScaled (628527826407974511/1000000000000000000:ℚ) (5079404704655,5084347723315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2382688515962,2398345315518), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2530035241681,2545962602844)⟩,⟨powerIntervalFromScaled (137417981305047449/200000000000000000:ℚ) (5784277908834,5788826599337), powerIntervalFromScaled (719071112378874511/1000000000000000000:ℚ) (6181172333189,6185443675230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14820201653/25697472000:ℚ) (2995784214626,3012318513494), powerIntervalFromScaled (60764020297/102789888000:ℚ) (3162383059975,3179051137041)⟩,⟨powerIntervalFromScaled (124756210621107449/200000000000000000:ℚ) (5023544377371,5028512881865), powerIntervalFromScaled (657761542512474511/1000000000000000000:ℚ) (5427672704170,5432437312820)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3452257016383,3469063416880), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3620746073264,3637581136313)⟩,⟨powerIntervalFromScaled (592105288259745551/1000000000000000000:ℚ) (4655805016278,4660918566579), powerIntervalFromScaled (39101735673767401/62500000000000000:ℚ) (5045253578031,5050212283242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2530035241681,2545962602844), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040)⟩,⟨powerIntervalFromScaled (686027021687045551/1000000000000000000:ℚ) (5771230079684,5775787238697), powerIntervalFromScaled (44865621765654901/62500000000000000:ℚ) (6165865884881,6170148616523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60764020297/102789888000:ℚ) (3162383059975,3179051137041), powerIntervalFromScaled (10374538997/17131648000:ℚ) (3333892303159,3350656209332)⟩,⟨powerIntervalFromScaled (620797780957845551/1000000000000000000:ℚ) (4988536602738,4993520625442), powerIntervalFromScaled (40913447901317401/62500000000000000:ℚ) (5389841576740,5394627156173)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3620746073264,3637581136313), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3793606582533,3810433843787)⟩,⟨powerIntervalFromScaled (147097735891396751/250000000000000000:ℚ) (4613262550620,4618390250413), powerIntervalFromScaled (621687752354856399/1000000000000000000:ℚ) (4998972082514,5003951516167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2682198229684,2698363802040), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2839201948100,2855571934693)⟩,⟨powerIntervalFromScaled (170969283618746751/250000000000000000:ℚ) (5744866703694,5749440844214), powerIntervalFromScaled (715542536712856399/1000000000000000000:ℚ) (6136976678833,6141280758402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10374538997/17131648000:ℚ) (3333892303159,3350656209332), powerIntervalFromScaled (63730447667/102789888000:ℚ) (3510334497463,3527154928971)⟩,⟨powerIntervalFromScaled (154179708761796751/250000000000000000:ℚ) (4940796227471,4945800843688), powerIntervalFromScaled (650373129365356399/1000000000000000000:ℚ) (5338968465506,5343781643960)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3793606582533,3810433843787), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3970856268612,3987638189031)⟩,⟨powerIntervalFromScaled (291819615859595613/500000000000000000:ℚ) (4559017942895,4564162866753), powerIntervalFromScaled (19272201790363029/31250000000000000:ℚ) (4940698322062,4945702979833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2839201948100,2855571934693), powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748)⟩,⟨powerIntervalFromScaled (340321048773745613/500000000000000000:ℚ) (5705268098425,5709867419218), powerIntervalFromScaled (11127358136483077/15625000000000000:ℚ) (6094590573240,6098925620952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63730447667/102789888000:ℚ) (3510334497463,3527154928971), powerIntervalFromScaled (8151707669/12848736000:ℚ) (3691731764920,3708568084262)⟩,⟨powerIntervalFromScaled (305773121098045613/500000000000000000:ℚ) (4880463754138,4885493447750), powerIntervalFromScaled (20157427056206779/31250000000000000:ℚ) (5275198173589,5280044964464)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3970856268612,3987638189031), powerIntervalFromScaled (137623675727/205579776000:ℚ) (4152512555916,4169210536507)⟩,⟨powerIntervalFromScaled (115570550716658207/200000000000000000:ℚ) (4493233788620,4498398356480), powerIntervalFromScaled (152674687727455681/250000000000000000:ℚ) (4870600969236,4875634660892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3001070348830,3017609530748), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3167826891271,3184498651226)⟩,⟨powerIntervalFromScaled (135264788422278207/200000000000000000:ℚ) (5652545959677,5657178193233), powerIntervalFromScaled (176919335722005681/250000000000000000:ℚ) (6038824349513,6043199496339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/12848736000:ℚ) (3691731764920,3708568084262), powerIntervalFromScaled (22232291679/34263296000:ℚ) (3878105814327,3894916070436)⟩,⟨powerIntervalFromScaled (121056440038078207/200000000000000000:ℚ) (4807713638038,4812772145535), powerIntervalFromScaled (159652800319755681/250000000000000000:ℚ) (5198708797478,5203594444224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (137623675727/205579776000:ℚ) (4152512555916,4169210536507), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4338592579967,4355166976041)⟩,⟨powerIntervalFromScaled (571034278896319711/1000000000000000000:ℚ) (4416104340801,4421290178160), powerIntervalFromScaled (603655687876657037/1000000000000000000:ℚ) (4788879715055,4793945425508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3167826891271,3184498651226), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351)⟩,⟨powerIntervalFromScaled (670924885565319711/1000000000000000000:ℚ) (5586843626662,5591515887669), powerIntervalFromScaled (702124254341157037/1000000000000000000:ℚ) (5969825969811,5974249706919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22232291679/34263296000:ℚ) (3878105814327,3894916070436), powerIntervalFromScaled (34090044361/51394944000:ℚ) (4069477958098,4086218905769)⟩,⟨powerIntervalFromScaled (597929085923519711/1000000000000000000:ℚ) (4722754871746,4727845026652), powerIntervalFromScaled (631096362035557037/1000000000000000000:ℚ) (5109712273342,5114641094826)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4338592579967,4355166976041), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4724090998320,4740295176992)⟩,⟨powerIntervalFromScaled (543709571780233409/1000000000000000000:ℚ) (4111267020339,4116517657147), powerIntervalFromScaled (605540790809816351/1000000000000000000:ℚ) (4810710085256,4815767436998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3339494564390,3356260909351), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286)⟩,⟨powerIntervalFromScaled (646290172550833409/1000000000000000000:ℚ) (5290146676897,5294985687411), powerIntervalFromScaled (705450592367516351/1000000000000000000:ℚ) (6011126530172,6015521319091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34090044361/51394944000:ℚ) (4069477958098,4086218905769), powerIntervalFromScaled (5928876341/8565824000:ℚ) (4467299890443,4483767402103)⟩,⟨powerIntervalFromScaled (569362349269133409/1000000000000000000:ℚ) (4397255967703,4402446710013), powerIntervalFromScaled (632452252996716351/1000000000000000000:ℚ) (5125734026337,5130655238300)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4724090998320,4740295176992), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5548896911744,5563840386803)⟩,⟨powerIntervalFromScaled (240991534579320491/500000000000000000:ℚ) (3448526106512,3453802003624), powerIntervalFromScaled (601120938506085881/1000000000000000000:ℚ) (4759575404686,4764652110889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3697653028449,3714489169286), powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941)⟩,⟨powerIntervalFromScaled (294667105572420491/500000000000000000:ℚ) (4624054684816,4629178848283), powerIntervalFromScaled (703764735493185881/1000000000000000000:ℚ) (5990183361733,5994592881100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/8565824000:ℚ) (4467299890443,4483767402103), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658)⟩,⟨powerIntervalFromScaled (252225308686570491/500000000000000000:ℚ) (3685504461862,3690790677018), powerIntervalFromScaled (626800049293785881/1000000000000000000:ℚ) (5059049634154,5064002042275)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5548896911744,5563840386803), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (286400154412912769/500000000000000000:ℚ) (4436041056255,4441221579773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4473867367061,4490328966941), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (340151631647062769/500000000000000000:ℚ) (5701125569110,5705727501345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (297654092624762769/500000000000000000:ℚ) (4692588037799,4697688904194)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14807682615032,14834371405557)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3557471405557/10000000000000:ℚ) (2214333272810,2219132129405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (987153071411/2500000000000:ℚ) (2578263421106,2583286481004)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14807682615032,14834371405557), powerIntervalFromScaled (15788353/12092928:ℚ) (17883630429217,17931381068964)⟩,⟨powerIntervalFromScaled (44032413747438207/200000000000000000:ℚ) (1099634178873,1103125480638), powerIntervalFromScaled (611288145234485881/1000000000000000000:ℚ) (4877459454372,4882490368860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13674404837991,13694048650862), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16832339687952,16872593634913)⟩,⟨powerIntervalFromScaled (21366858206618207/200000000000000000:ℚ) (382970312491,384768547429), powerIntervalFromScaled (505409401829385881/1000000000000000000:ℚ) (3695727008721,3701013166240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644), powerIntervalFromScaled (17050989779/12848736000:ℚ) (18530981832868,18583491877227)⟩,⟨powerIntervalFromScaled (51805036956358207/200000000000000000:ℚ) (1393903839309,1397853387773), powerIntervalFromScaled (676499226060785881/1000000000000000000:ℚ) (5654683074863,5659313987964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17883630429217,17931381068964), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388)⟩,⟨powerIntervalFromScaled (51477400931224271/125000000000000000:ℚ) (2741362742328,2746461645170), powerIntervalFromScaled (13682352352870577/15625000000000000:ℚ) (8239323302808,8241614888198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16832339687952,16872593634913), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (38336266665411771/125000000000000000:ℚ) (1783368120590,1787788557509), powerIntervalFromScaled (6110479221299351/7812500000000000:ℚ) (6987688186063,6991285553931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17050989779/12848736000:ℚ) (18530981832868,18583491877227), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718)⟩,⟨powerIntervalFromScaled (59569293476861771/125000000000000000:ℚ) (3392013643005,3397283684369), powerIntervalFromScaled (7589693034505601/7812500000000000:ℚ) (9586720011476,9587301028813)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23092250166093,23181072759298)⟩,⟨powerIntervalFromScaled (678203926070395661/1000000000000000000:ℚ) (5675480538396,5680098540953), powerIntervalFromScaled (943282399462202759/1000000000000000000:ℚ) (9183526798470,9184650033760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (296642737/205579776:ℚ) (22241919349039,22323628930391)⟩,⟨powerIntervalFromScaled (585414251421395661/1000000000000000000:ℚ) (4579257606831,4584396211838), powerIntervalFromScaled (857538016571502759/1000000000000000000:ℚ) (7991635508547,7994208568566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718), powerIntervalFromScaled (2267742389/1511616000:ℚ) (24210952664206,24309353047739)⟩,⟨powerIntervalFromScaled (773237269479695661/1000000000000000000:ℚ) (6871951854823,6875654530305), powerIntervalFromScaled (1056110428306302759/1000000000000000000:ℚ) (10827682426061,10828920637242)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23092250166093,23181072759298), powerIntervalFromScaled (153678623413/102789888000:ℚ) (24030648443636,24127488687202)⟩,⟨powerIntervalFromScaled (819587478826256299/1000000000000000000:ℚ) (7481008328316,7484126521408), powerIntervalFromScaled (96520024597353311/100000000000000000:ℚ) (9496448040382,9497152606023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22241919349039,22323628930391), powerIntervalFromScaled (296642737/201548800:ℚ) (23223123731057,23313054078478)⟩,⟨powerIntervalFromScaled (734554397120856299/1000000000000000000:ℚ) (6376275377407,6380396823213), powerIntervalFromScaled (88375678510113311/100000000000000000:ℚ) (8350543864422,8352705563816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267742389/1511616000:ℚ) (24210952664206,24309353047739), powerIntervalFromScaled (78586454911/51394944000:ℚ) (25237801227638,25345203847948)⟩,⟨powerIntervalFromScaled (931457728637556299/1000000000000000000:ℚ) (9016081042214,9017422061996), powerIntervalFromScaled (108697176204813311/100000000000000000:ℚ) (11291620694998,11293593285322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (24030648443636,24127488687202), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24989311932811,25094518045674)⟩,⟨powerIntervalFromScaled (435302491947508537/500000000000000000:ℚ) (8169889290531,8172260872667), powerIntervalFromScaled (102169617872805211/100000000000000000:ℚ) (10317590444777,10318054320314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (23223123731057,23313054078478), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331)⟩,⟨powerIntervalFromScaled (394926256318558537/500000000000000000:ℚ) (7088408834610,7091912317852), powerIntervalFromScaled (94482816189375211/100000000000000000:ℚ) (9205487403019,9206581749262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78586454911/51394944000:ℚ) (25237801227638,25345203847948), powerIntervalFromScaled (6672472383/4282912000:ℚ) (26287775772121,26404583293992)⟩,⟨powerIntervalFromScaled (495660131147608537/500000000000000000:ℚ) (9873639764616,9873820057620), powerIntervalFromScaled (115270270355985211/100000000000000000:ℚ) (12299819342669,12303481065368)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24989311932811,25094518045674), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25968306197775,26082231236786)⟩,⟨powerIntervalFromScaled (921046015233259881/1000000000000000000:ℚ) (8869448493827,8870976567909), powerIntervalFromScaled (1077661232488597333/1000000000000000000:ℚ) (11151013513023,11152760580502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24227295772039,24325837877331), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25254515894431,25362066670779)⟩,⟨powerIntervalFromScaled (844844399156059881/1000000000000000000:ℚ) (7819663650127,7822425683784), powerIntervalFromScaled (1005644775887897333/1000000000000000000:ℚ) (10082328848972,10082447722910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6672472383/4282912000:ℚ) (26287775772121,26404583293992), powerIntervalFromScaled (81552882281/51394944000:ℚ) (27360954265230,27487575125737)⟩,⟨powerIntervalFromScaled (1050892399164259881/1000000000000000000:ℚ) (10749844970496,10750962742898), powerIntervalFromScaled (1218195621383697333/1000000000000000000:ℚ) (13330831296817,13336343550838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25968306197775,26082231236786), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26967695853339,27090697655562)⟩,⟨powerIntervalFromScaled (970894160968474001/1000000000000000000:ℚ) (9578277931002,9578870554209), powerIntervalFromScaled (1133076882120160869/1000000000000000000:ℚ) (11995969445399,11999109101467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25254515894431,25362066670779), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845)⟩,⟨powerIntervalFromScaled (899515130634074001/1000000000000000000:ℚ) (8568631028648,8570531899102), powerIntervalFromScaled (1066189663348460869/1000000000000000000:ℚ) (10978531956615,10980005868171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81552882281/51394944000:ℚ) (27360954265230,27487575125737), powerIntervalFromScaled (41518047983/25697472000:ℚ) (28457413498969,28594261835729)⟩,⟨powerIntervalFromScaled (1110158967713974001/1000000000000000000:ℚ) (11644182244943,11646731337400), powerIntervalFromScaled (1283433300136860869/1000000000000000000:ℚ) (14383309642946,14390829502436)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26967695853339,27090697655562), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27475058892549,27602734743721)⟩,⟨powerIntervalFromScaled (1045815815179184909/1000000000000000000:ℚ) (10674286628004,10675288264478), powerIntervalFromScaled (284050104800205251/250000000000000000:ℚ) (12044168921800,12047390660233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26304863262179,26421825467845), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26838734068275,26960554829250)⟩,⟨powerIntervalFromScaled (979532556063184909/1000000000000000000:ℚ) (9702844979100,9703265274200), powerIntervalFromScaled (267995606938430251/250000000000000000:ℚ) (11065524112247,11067135307697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41518047983/25697472000:ℚ) (28457413498969,28594261835729), powerIntervalFromScaled (167555405617/102789888000:ℚ) (29014397079179,29156516218000)⟩,⟨powerIntervalFromScaled (1194787579742184909/1000000000000000000:ℚ) (12959351098724,12964182871717), powerIntervalFromScaled (322894641657180251/250000000000000000:ℚ) (14516467100455,14524249040321)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27475058892549,27602734743721), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27987544594959,28119985721611)⟩,⟨powerIntervalFromScaled (267717524710779767/250000000000000000:ℚ) (11048803152612,11050387883707), powerIntervalFromScaled (290721150695861213/250000000000000000:ℚ) (12458392743914,12462331234187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26838734068275,26960554829250), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986)⟩,⟨powerIntervalFromScaled (251809404103929767/250000000000000000:ℚ) (10105598619394,10105751268188), powerIntervalFromScaled (275351457355236213/250000000000000000:ℚ) (11510691681314,11513020658202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167555405617/102789888000:ℚ) (29014397079179,29156516218000), powerIntervalFromScaled (28173103217/17131648000:ℚ) (29577229128405,29724724709964)⟩,⟨powerIntervalFromScaled (306200979376529767/250000000000000000:ℚ) (13436297492174,13442005676549), powerIntervalFromScaled (330839625404686213/250000000000000000:ℚ) (15039660037382,15048488617417)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27987544594959,28119985721611), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28505160783534,28642458994215)⟩,⟨powerIntervalFromScaled (547884652404536927/500000000000000000:ℚ) (11424987140936,11427175971443), powerIntervalFromScaled (1189419966751142107/1000000000000000000:ℚ) (12874633375345,12879312094101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27378415823621,27505197987986), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27923918088493,28055765214531)⟩,⟨powerIntervalFromScaled (517428213837636927/500000000000000000:ℚ) (10511741403357,10512495819943), powerIntervalFromScaled (1130750588782742107/1000000000000000000:ℚ) (11960111671627,11963190443805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28173103217/17131648000:ℚ) (29577229128405,29724724709964), powerIntervalFromScaled (170521832987/102789888000:ℚ) (30145918931905,30298897290202)⟩,⟨powerIntervalFromScaled (627368879076836927/500000000000000000:ℚ) (13917278628980,13923895342399), powerIntervalFromScaled (1355063796349842107/1000000000000000000:ℚ) (15567373033549,15577283864754)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28505160783534,28642458994215), powerIntervalFromScaled (20948901401/12848736000:ℚ) (29027915227271,29170162909239)⟩,⟨powerIntervalFromScaled (560255813417960057/500000000000000000:ℚ) (11802687774870,11805501091219), powerIntervalFromScaled (1215804537536006491/1000000000000000000:ℚ) (13292734642338,13298176417142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27923918088493,28055765214531), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012)⟩,⟨powerIntervalFromScaled (531193678665910057/500000000000000000:ℚ) (10921548412605,10922932935059), powerIntervalFromScaled (1160014917013306491/1000000000000000000:ℚ) (12413635694723,12417495771748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170521832987/102789888000:ℚ) (30145918931905,30298897290202), powerIntervalFromScaled (10750315417/6424368000:ℚ) (30720475708366,30879043866623)⟩,⟨powerIntervalFromScaled (642293720836510057/500000000000000000:ℚ) (14402153955877,14409710797209), powerIntervalFromScaled (1386692633274406491/1000000000000000000:ℚ) (16099461645588,16110489802765)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (29027915227271,29170162909239), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29555815642019,29703105757977)⟩,⟨powerIntervalFromScaled (1145095298066975209/1000000000000000000:ℚ) (12181757679526,12185215252604), powerIntervalFromScaled (1242036384959201391/1000000000000000000:ℚ) (13712543730634,13718770742297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28475250352163,28612266704012), powerIntervalFromScaled (33520629281/20557977600:ℚ) (29032422034056,29174712577422)⟩,⟨powerIntervalFromScaled (1089828810556175209/1000000000000000000:ℚ) (11334878314921,11336920795782), powerIntervalFromScaled (1189197066903701391/1000000000000000000:ℚ) (12871119086915,12875791473935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/6424368000:ℚ) (30720475708366,30879043866623), powerIntervalFromScaled (57829420119/34263296000:ℚ) (31300908610955,31465174277573)⟩,⟨powerIntervalFromScaled (1314351346176475209/1000000000000000000:ℚ) (14890786158887,14899314208885), powerIntervalFromScaled (1418243236918801391/1000000000000000000:ℚ) (16635784582530,16647964604450)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29555815642019,29703105757977), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29821697985391,29971544358300)⟩,⟨powerIntervalFromScaled (578020747684483/488281250000000:ℚ) (12785907081680,12790426365216), powerIntervalFromScaled (124113847865778169/100000000000000000:ℚ) (13698106310395,13704306006678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (29032422034056,29174712577422), powerIntervalFromScaled (67337901299/41115955200:ℚ) (29313200581586,29458167800937)⟩,⟨powerIntervalFromScaled (35357722826922537/31250000000000000:ℚ) (11970844721721,11973941701619), powerIntervalFromScaled (118980082292148169/100000000000000000:ℚ) (12880638734098,12885328275978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57829420119/34263296000:ℚ) (31300908610955,31465174277573), powerIntervalFromScaled (348459734399/205579776000:ℚ) (31593331452250,31760486476725)⟩,⟨powerIntervalFromScaled (5305842922466489/3906250000000000:ℚ) (15621486921328,15631510203258), powerIntervalFromScaled (142003269050028169/100000000000000000:ℚ) (16666367902763,16678614367392)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29821697985391,29971544358300), powerIntervalFromScaled (170373728767/102789888000:ℚ) (30088869691282,30241295776154)⟩,⟨powerIntervalFromScaled (598053411882217077/500000000000000000:ℚ) (12980199545571,12985069106685), powerIntervalFromScaled (313496788464216017/250000000000000000:ℚ) (13905153129333,13911746641005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (29313200581586,29458167800937), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823)⟩,⟨powerIntervalFromScaled (572628541691967077/500000000000000000:ℚ) (12184264758448,12187726649639), powerIntervalFromScaled (301042216130941017/250000000000000000:ℚ) (13107834595783,13112936546121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348459734399/205579776000:ℚ) (31593331452250,31760486476725), powerIntervalFromScaled (87485737021/51394944000:ℚ) (31887226728344,32057298292917)⟩,⟨powerIntervalFromScaled (686635085225167077/500000000000000000:ℚ) (15872972491581,15883521899963), powerIntervalFromScaled (358896851383291017/250000000000000000:ℚ) (16932951769724,16945780800664)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (30088869691282,30241295776154), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30357331709580,30512361032456)⟩,⟨powerIntervalFromScaled (151048341608403971/125000000000000000:ℚ) (13174766024678,13179990555946), powerIntervalFromScaled (1266796384100535531/1000000000000000000:ℚ) (14112530844672,14119523253548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29595442484880,29743112882823), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29879148902222,30029549067882)⟩,⟨powerIntervalFromScaled (144880501528378971/125000000000000000:ℚ) (12398504416316,12402338036249), powerIntervalFromScaled (1218515187643135531/1000000000000000000:ℚ) (13335925469873,13341447160068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87485737021/51394944000:ℚ) (31887226728344,32057298292917), powerIntervalFromScaled (117142053923/68526592000:ℚ) (32182595565409,32355610936854)⟩,⟨powerIntervalFromScaled (173527804571678971/125000000000000000:ℚ) (16125339165897,16136422316016), powerIntervalFromScaled (1451121374540335531/1000000000000000000:ℚ) (17200499660512,17213919445836)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30357331709580,30512361032456), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30627084986996,30784741144754)⟩,⟨powerIntervalFromScaled (305156502486476909/250000000000000000:ℚ) (13369589191840,13375173309333), powerIntervalFromScaled (1279565944618926737/1000000000000000000:ℚ) (14320221586728,14327617895469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29879148902222,30029549067882), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30164320987736,30317477596502)⟩,⟨powerIntervalFromScaled (293201932302526909/250000000000000000:ℚ) (12613547276366,12617759381492), powerIntervalFromScaled (1232839589793726737/1000000000000000000:ℚ) (13564894570138,13570843269150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117142053923/68526592000:ℚ) (32182595565409,32355610936854), powerIntervalFromScaled (176454687727/102789888000:ℚ) (32479439085707,32655425615093)⟩,⟨powerIntervalFromScaled (350788098882201909/250000000000000000:ℚ) (16378570815782,16390195257988), powerIntervalFromScaled (1466634391652826737/1000000000000000000:ℚ) (17468995045590,17483013707027)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30627084986996,30784741144754), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30898130467092,31058437127250)⟩,⟨powerIntervalFromScaled (616412224258718249/500000000000000000:ℚ) (13564651899247,13570600142733), powerIntervalFromScaled (1292295612942190491/1000000000000000000:ℚ) (14528207663329,14536012795620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30164320987736,30317477596502), powerIntervalFromScaled (22841490749/13705318400:ℚ) (30450959891421,30606899704692)⟩,⟨powerIntervalFromScaled (593274024295718249/500000000000000000:ℚ) (12829377112251,12833974398082), powerIntervalFromScaled (1247141870686390491/1000000000000000000:ℚ) (13794725299535,13801108213918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176454687727/102789888000:ℚ) (32479439085707,32655425615093), powerIntervalFromScaled (354392589139/205579776000:ℚ) (32777758407625,32956743530073)⟩,⟨powerIntervalFromScaled (709029929194268249/500000000000000000:ℚ) (16632651478599,16644824698378), powerIntervalFromScaled (1482126253224490491/1000000000000000000:ℚ) (17738421559184,17753047152163)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30898130467092,31058437127250), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31170469090298,31333449990825)⟩,⟨powerIntervalFromScaled (77811365262223183/62500000000000000:ℚ) (13759937174582,13766254007739), powerIntervalFromScaled (32624629221376873/25000000000000000:ℚ) (14736471556037,14744690356773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (30450959891421,30606899704692), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113)⟩,⟨powerIntervalFromScaled (75016549164279433/62500000000000000:ℚ) (13045977885047,13050966986217), powerIntervalFromScaled (31535545804596873/25000000000000000:ℚ) (14025401245178,14032225519120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354392589139/205579776000:ℚ) (32777758407625,32956743530073), powerIntervalFromScaled (14828158451/8565824000:ℚ) (33077554645701,33259565880148)⟩,⟨powerIntervalFromScaled (89559039890554433/62500000000000000:ℚ) (16887565353625,16900294771671), powerIntervalFromScaled (37439918944684373/25000000000000000:ℚ) (18008762995427,18024003509120)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31170469090298,31333449990825), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31444101793942,31609780743061)⟩,⟨powerIntervalFromScaled (157137249331182947/125000000000000000:ℚ) (13955428217288,13962118027912), powerIntervalFromScaled (658817197177289859/500000000000000000:ℚ) (14944995916548,14953633152020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30739066759184,30897816624113), powerIntervalFromScaled (69117757721/41115955200:ℚ) (31028642732872,31190229582118)⟩,⟨powerIntervalFromScaled (151744720192257947/125000000000000000:ℚ) (13263333738269,13268721228601), powerIntervalFromScaled (637839639130139859/500000000000000000:ℚ) (14256906173565,14264178888923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14828158451/8565824000:ℚ) (33077554645701,33259565880148), powerIntervalFromScaled (357359016509/205579776000:ℚ) (33378828910655,33563893859612)⟩,⟨powerIntervalFromScaled (180975818773720447/125000000000000000:ℚ) (17143296798238,17156589770526), powerIntervalFromScaled (756522853004839859/500000000000000000:ℚ) (18280003304666,18295866662038)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31444101793942,31609780743061), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31719029512268,31887430388268)⟩,⟨powerIntervalFromScaled (634586349783147933/500000000000000000:ℚ) (14151108395003,14158175495225), powerIntervalFromScaled (1330243073607210239/1000000000000000000:ℚ) (15153763563189,15162823921273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (31028642732872,31190229582118), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780)⟩,⟨powerIntervalFromScaled (613813396729647933/500000000000000000:ℚ) (13481428993116,13487221385686), powerIntervalFromScaled (1289914014958410239/1000000000000000000:ℚ) (14489224025944,14496952202293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357359016509/205579776000:ℚ) (33378828910655,33563893859612), powerIntervalFromScaled (10554183241/6046464000:ℚ) (33681582309416,33869728658739)⟩,⟨powerIntervalFromScaled (731322705618797933/500000000000000000:ℚ) (17399830324265,17413694142131), powerIntervalFromScaled (1528472900654310239/1000000000000000000:ℚ) (18552126589898,18568620647757)⟩⟩])

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31719029512268,31887430388268), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31995253176459,32166399927505)⟩,⟨powerIntervalFromScaled (2001884000956297/1562500000000000:ℚ) (14346961240094,14354409866597), powerIntervalFromScaled (335702748227028127/250000000000000000:ℚ) (15362757477560,15372245567915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31319688950301,31484139801780), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31612206545291,31779548501929)⟩,⟨powerIntervalFromScaled (7757948152595813/6250000000000000:ℚ) (13700248143870,13706451891085), powerIntervalFromScaled (326031462587628127/250000000000000000:ℚ) (14722338913903,14730529508583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10554183241/6046464000:ℚ) (33681582309416,33869728658739), powerIntervalFromScaled (120108481293/68526592000:ℚ) (33985815945154,34177071463805)⟩,⟨powerIntervalFromScaled (144283304719417/97656250000000:ℚ) (17657150594442,17671592484661), powerIntervalFromScaled (385969536634528127/250000000000000000:ℚ) (18825117103324,18842249652377)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31995253176459,32166399927505), powerIntervalFromScaled (82631034913/48371712000:ℚ) (32133851278418,32306379969334)⟩,⟨powerIntervalFromScaled (325258500394233797/250000000000000000:ℚ) (14671524504940,14679613845387), powerIntervalFromScaled (670653450857317961/500000000000000000:ℚ) (15337698466741,15347135053423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31612206545291,31779548501929), powerIntervalFromScaled (46572909709/27410636800:ℚ) (31759017462605,31927815161917)⟩,⟨powerIntervalFromScaled (315682334615033797/250000000000000000:ℚ) (14046582322555,14053447398290), powerIntervalFromScaled (651725210486467961/500000000000000000:ℚ) (14711233558531,14719402002755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120108481293/68526592000:ℚ) (33985815945154,34177071463805), powerIntervalFromScaled (722134101443/411159552000:ℚ) (34138488195609,34331308738192)⟩,⟨powerIntervalFromScaled (375022569611608797/250000000000000000:ℚ) (18052456164178,18067796614070), powerIntervalFromScaled (771899889300217961/500000000000000000:ℚ) (18823725214270,18840854493322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (32133851278418,32306379969334), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32272773714661,32446690358607)⟩,⟨powerIntervalFromScaled (32676419789776059/25000000000000000:ℚ) (14770559632964,14778846547319), powerIntervalFromScaled (673760949254116463/500000000000000000:ℚ) (15441326753880,15450976708712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46572909709/27410636800:ℚ) (31759017462605,31927815161917), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181)⟩,⟨powerIntervalFromScaled (31739335250243559/25000000000000000:ℚ) (14157616855421,14164696571850), powerIntervalFromScaled (655249276182816463/500000000000000000:ℚ) (14827247567322,14835648004411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (722134101443/411159552000:ℚ) (34138488195609,34331308738192), powerIntervalFromScaled (90452164391/51394944000:ℚ) (34291530917306,34485923457122)⟩,⟨powerIntervalFromScaled (37688012082753559/25000000000000000:ℚ) (18182849882209,18198489476854), powerIntervalFromScaled (775722604179866463/500000000000000000:ℚ) (18959667134225,18977116483650)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32272773714661,32446690358607), powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32412020600737,32587331219553)⟩,⟨powerIntervalFromScaled (262613816892487543/200000000000000000:ℚ) (14869630203864,14878115720112), powerIntervalFromScaled (676863280789067129/500000000000000000:ℚ) (15545000666224,15554865085937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31906196647697,32076456897181), powerIntervalFromScaled (140312014601/82231910400:ℚ) (32053744241182,32225473858896)⟩,⟨powerIntervalFromScaled (255282275553207543/200000000000000000:ℚ) (14268825655126,14276121606731), powerIntervalFromScaled (658770412756217129/500000000000000000:ℚ) (14943450051207,14952084169176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90452164391/51394944000:ℚ) (34291530917306,34485923457122), powerIntervalFromScaled (241700176271/137053184000:ℚ) (34444944247098,34640915767770)⟩,⟨powerIntervalFromScaled (302988960945387543/200000000000000000:ℚ) (18313433794355,18329374320775), powerIntervalFromScaled (779542508199917129/500000000000000000:ℚ) (19095815000029,19113586312841)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32412020600737,32587331219553), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32551592052004,32728302676202)⟩,⟨powerIntervalFromScaled (131907085603805571/100000000000000000:ℚ) (14968734213228,14977419349964), powerIntervalFromScaled (1359920865062450069/1000000000000000000:ℚ) (15648718140805,15658798112473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140312014601/82231910400:ℚ) (32053744241182,32225473858896), powerIntervalFromScaled (23434776223/13705318400:ℚ) (32201660383436,32374866197976)⟩,⟨powerIntervalFromScaled (128324322008255571/100000000000000000:ℚ) (14380206841704,14387720615376), powerIntervalFromScaled (1324577217239850069/1000000000000000000:ℚ) (15059839088588,15068708567728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241700176271/137053184000:ℚ) (34444944247098,34640915767770), powerIntervalFromScaled (363291871249/205579776000:ℚ) (34598728321604,34796285817066)⟩,⟨powerIntervalFromScaled (152236322067415571/100000000000000000:ℚ) (18444206033553,18460449270696), powerIntervalFromScaled (1566719179148850069/1000000000000000000:ℚ) (19232166900912,19250262061919)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (219/256:ℚ) (7104394795821,7115493822946)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32551592052004,32728302676202), powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32691488183636,32869604852386)⟩,⟨powerIntervalFromScaled (662531041140301263/500000000000000000:ℚ) (15067869666181,15076755432618), powerIntervalFromScaled (170763097902894777/125000000000000000:ℚ) (15752477124162,15762773725214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (32201660383436,32374866197976), powerIntervalFromScaled (5636212003/3289276416:ℚ) (32349945214586,32524634065078)⟩,⟨powerIntervalFromScaled (645034457711901263/500000000000000000:ℚ) (14491758545014,14499491720061), powerIntervalFromScaled (166450963061544777/125000000000000000:ℚ) (15176412767607,15185519280486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363291871249/205579776000:ℚ) (34598728321604,34796285817066), powerIntervalFromScaled (728066956183/411159552000:ℚ) (34752883277217,34952033751696)⟩,⟨powerIntervalFromScaled (764887854620301263/500000000000000000:ℚ) (18575164741392,18591712460141), powerIntervalFromScaled (196793459144269777/125000000000000000:ℚ) (19368720934711,19387141820516)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7104394795821,7115493822946), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32691488183636,32869604852386), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32831709110621,33011237871741)⟩,⟨powerIntervalFromScaled (1331042739267790071/1000000000000000000:ℚ) (15167034577293,15176121973282), powerIntervalFromScaled (1372278290444161651/1000000000000000000:ℚ) (15856275572230,15866789870464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3289276416:ℚ) (32349945214586,32524634065078), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603)⟩,⟨powerIntervalFromScaled (1296888442362790071/1000000000000000000:ℚ) (14603478904601,14611433052752), powerIntervalFromScaled (1338632264330361651/1000000000000000000:ℚ) (15293169186011,15302514397481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728066956183/411159552000:ℚ) (34752883277217,34952033751696), powerIntervalFromScaled (60795847489/34263296000:ℚ) (34907409250102,35108159718106)⟩,⟨powerIntervalFromScaled (1537182248625890071/1000000000000000000:ℚ) (18706308068031,18723162031211), powerIntervalFromScaled (1581970475080661651/1000000000000000000:ℚ) (19505475207763,19524223686768)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (221/256:ℚ) (7247255213254,7257917582587)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32831709110621,33011237871741), powerIntervalFromScaled (11371381591/6578552832:ℚ) (32972254947761,33153201857703)⟩,⟨powerIntervalFromScaled (1337012803191346597/1000000000000000000:ℚ) (15266226970496,15275516986537), powerIntervalFromScaled (1378441361230662883/1000000000000000000:ℚ) (15960111450266,15970844503861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32498598874520,32674777610603), powerIntervalFromScaled (47166195183/27410636800:ℚ) (32647621502886,32825296984694)⟩,⟨powerIntervalFromScaled (1303701779581246597/1000000000000000000:ℚ) (14715366069596,14723542755009), powerIntervalFromScaled (1345650873929762883/1000000000000000000:ℚ) (15410106451053,15419692018248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60795847489/34263296000:ℚ) (34907409250102,35108159718106), powerIntervalFromScaled (731033383553/411159552000:ℚ) (35062306376194,35264663862499)⟩,⟨powerIntervalFromScaled (1544582817139446597/1000000000000000000:ℚ) (18837634172106,18854796134488), powerIntervalFromScaled (1589587561710262883/1000000000000000000:ℚ) (19642427834828,19661505767238)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7247255213254,7257917582587), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (32972254947761,33153201857703), powerIntervalFromScaled (712102608217/411159552000:ℚ) (33113125809675,33295496933515)⟩,⟨powerIntervalFromScaled (671486125177718967/500000000000000000:ℚ) (15365444878982,15374938496239), powerIntervalFromScaled (692296985104029837/500000000000000000:ℚ) (16063982732758,16074935590287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47166195183/27410636800:ℚ) (32647621502886,32825296984694), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32797013239089,32976192337238)⟩,⟨powerIntervalFromScaled (655254452933968967/500000000000000000:ℚ) (14827418198595,14835818977860), powerIntervalFromScaled (676331755290179837/500000000000000000:ℚ) (15527222679364,15537050251711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (731033383553/411159552000:ℚ) (35062306376194,35264663862499), powerIntervalFromScaled (366258298619/205579776000:ℚ) (35217574791204,35421546330836)⟩,⟨powerIntervalFromScaled (775988696599368967/500000000000000000:ℚ) (18969141220629,18986612928934), powerIntervalFromScaled (798599454970079837/500000000000000000:ℚ) (19779576938985,19798986176815)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (33113125809675,33295496933515), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33254321810796,33438123222225)⟩,⟨powerIntervalFromScaled (1348921057176629183/1000000000000000000:ℚ) (15464686345135,15474384535452), powerIntervalFromScaled (695368046060365059/500000000000000000:ℚ) (16167887403340,16179061103786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32797013239089,32976192337238), powerIntervalFromScaled (142091871023/82231910400:ℚ) (32946774222295,33127463817871)⟩,⟨powerIntervalFromScaled (1317309800118029183/1000000000000000000:ℚ) (14939633459551,14948259881696), powerIntervalFromScaled (679835075842665059/500000000000000000:ℚ) (15644515996858,15654587216078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366258298619/205579776000:ℚ) (35217574791204,35421546330836), powerIntervalFromScaled (244666603641/137053184000:ℚ) (35373214630617,35578807268841)⟩,⟨powerIntervalFromScaled (1559365955329529183/1000000000000000000:ℚ) (19100827388918,19118610581826), powerIntervalFromScaled (802402248391165059/500000000000000000:ℚ) (19916920651561,19936663038635)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33254321810796,33438123222225), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33395843065375,33581080846683)⟩,⟨powerIntervalFromScaled (1354859200181893181/1000000000000000000:ℚ) (15563949420430,15573853146343), powerIntervalFromScaled (1396867701830830489/1000000000000000000:ℚ) (16271823454705,16283219027469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142091871023/82231910400:ℚ) (32946774222295,33127463817871), powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972)⟩,⟨powerIntervalFromScaled (1324104441331793181/1000000000000000000:ℚ) (15052010029659,15060863636155), powerIntervalFromScaled (1366670774759730489/1000000000000000000:ℚ) (15761984538618,15772301038729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (244666603641/137053184000:ℚ) (35373214630617,35578807268841), powerIntervalFromScaled (22983844519/12848736000:ℚ) (35529226029693,35736446821998)⟩,⟨powerIntervalFromScaled (1566748482163993181/1000000000000000000:ℚ) (19232690860500,19250787268652), powerIntervalFromScaled (1612404299362330489/1000000000000000000:ℚ) (20054457112034,20074534483996)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33395843065375,33581080846683), powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33537689687482,33724369929548)⟩,⟨powerIntervalFromScaled (68039332800399779/50000000000000000:ℚ) (15663232165354,15673342380107), powerIntervalFromScaled (350747193579382311/250000000000000000:ℚ) (16375788888526,16387407353447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33096904591432,33279111575972), powerIntervalFromScaled (142685156497/82231910400:ℚ) (33247404485191,33431135760669)⟩,⟨powerIntervalFromScaled (66544640430684779/50000000000000000:ℚ) (15164546095253,15173628420020), powerIntervalFromScaled (343416339357407311/250000000000000000:ℚ) (15879626448785,15890189856110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/12848736000:ℚ) (35529226029693,35736446821998), powerIntervalFromScaled (736966238293/411159552000:ℚ) (35685609123467,35894465135553)⟩,⟨powerIntervalFromScaled (78706247621989779/50000000000000000:ℚ) (19364729827018,19383141173027), powerIntervalFromScaled (404999573729507311/250000000000000000:ℚ) (20192184467953,20212598652266)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33537689687482,33724369929548), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33679861791001,33867990593287)⟩,⟨powerIntervalFromScaled (1366703401400918233/1000000000000000000:ℚ) (15762532649332,15772850296894), powerIntervalFromScaled (35227482116902941/25000000000000000:ℚ) (16479781715381,16491624082743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142685156497/82231910400:ℚ) (33247404485191,33431135760669), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33398274042025,33583536520840)⟩,⟨powerIntervalFromScaled (1337674881171818233/1000000000000000000:ℚ) (15277239851699,15286552421112), powerIntervalFromScaled (34516346935785441/25000000000000000:ℚ) (15997439880469,16008251813635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736966238293/411159552000:ℚ) (35685609123467,35894465135553), powerIntervalFromScaled (123074908663/68526592000:ℚ) (35842364046753,36052862354515)⟩,⟨powerIntervalFromScaled (1581495344999418233/1000000000000000000:ℚ) (19496942488161,19515670486613), powerIntervalFromScaled (40689661519972941/25000000000000000:ℚ) (20330100874856,20350853690809)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33679861791001,33867990593287), powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33822359489639,34011942960170)⟩,⟨powerIntervalFromScaled (85788088325889469/62500000000000000:ℚ) (15861848950635,15872374965709), powerIntervalFromScaled (56607968324650771/40000000000000000:ℚ) (16583799954658,16595867225209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33398274042025,33583536520840), powerIntervalFromScaled (47759480657/27410636800:ℚ) (33549513400152,33736314005110)⟩,⟨powerIntervalFromScaled (84028164894789469/62500000000000000:ℚ) (15390089503294,15399633836190), powerIntervalFromScaled (55505452504410771/40000000000000000:ℚ) (16115422995631,16126485065580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123074908663/68526592000:ℚ) (35842364046753,36052862354515), powerIntervalFromScaled (739932665663/411159552000:ℚ) (35999490934141,36211638623656)⟩,⟨powerIntervalFromScaled (99303727424339469/62500000000000000:ℚ) (19629327051578,19648373409042), powerIntervalFromScaled (65406750978594771/40000000000000000:ℚ) (20468204496187,20489297754898)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33822359489639,34011942960170), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33965182896920,34156227152279)⟩,⟨powerIntervalFromScaled (1378504668408528271/1000000000000000000:ℚ) (15961179156306,15971914464349), powerIntervalFromScaled (710644259980906199/500000000000000000:ℚ) (16687841634494,16700134799455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47759480657/27410636800:ℚ) (33549513400152,33736314005110), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856)⟩,⟨powerIntervalFromScaled (1351220059459828271/1000000000000000000:ℚ) (15503093263159,15512870870840), powerIntervalFromScaled (697306320459756199/500000000000000000:ℚ) (16233573964994,16244887774982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739932665663/411159552000:ℚ) (35999490934141,36211638623656), powerIntervalFromScaled (185353969837/102789888000:ℚ) (36156989920001,36370794087515)⟩,⟨powerIntervalFromScaled (1596217812858728271/1000000000000000000:ℚ) (19761881732788,19781248147817), powerIntervalFromScaled (821372606742706199/500000000000000000:ℚ) (20606493503219,20627929007643)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33965182896920,34156227152279), powerIntervalFromScaled (1443682839347/822319104000:ℚ) (34108332126189,34300843291504)⟩,⟨powerIntervalFromScaled (346097286012649597/250000000000000000:ℚ) (16060521362084,16071466879319), powerIntervalFromScaled (713683597824770263/500000000000000000:ℚ) (16791904791689,16804424832771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33701122697555,33889468361856), powerIntervalFromScaled (28774345489/16446382080:ℚ) (33853102071983,34042999739207)⟩,⟨powerIntervalFromScaled (339495781028524597/250000000000000000:ℚ) (15616249353146,15626261739388), powerIntervalFromScaled (700791420209920263/500000000000000000:ℚ) (16351890967944,16363458113550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185353969837/102789888000:ℚ) (36156989920001,36370794087515), powerIntervalFromScaled (14566648883/8061952000:ℚ) (36314861138480,36530328890394)⟩,⟨powerIntervalFromScaled (400892461589674597/250000000000000000:ℚ) (19894604755116,19914292918258), powerIntervalFromScaled (825157877769270263/500000000000000000:ℚ) (20744966074973,20766745619904)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (1443682839347/822319104000:ℚ) (34108332126189,34300843291504), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34251807290611,34445791499543)⟩,⟨powerIntervalFromScaled (27805256346242743/20000000000000000:ℚ) (16159873672322,16171030305756), powerIntervalFromScaled (716717605363816839/500000000000000000:ℚ) (16895987471625,16908735361041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28774345489/16446382080:ℚ) (33853102071983,34042999739207), powerIntervalFromScaled (24028061697/13705318400:ℚ) (34005451660950,34196908285042)⟩,⟨powerIntervalFromScaled (27294796237830743/20000000000000000:ℚ) (15729556003736,15739804664792), powerIntervalFromScaled (704273444638766839/500000000000000000:ℚ) (16470372192425,16482194261550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14566648883/8061952000:ℚ) (36314861138480,36530328890394), powerIntervalFromScaled (372191153359/205579776000:ℚ) (36473104723507,36690243176363)⟩,⟨powerIntervalFromScaled (32218314370824743/20000000000000000:ℚ) (20027494349595,20047505943398), powerIntervalFromScaled (828940189204816839/500000000000000000:ℚ) (20883620398137,20905745770213)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34251807290611,34445791499543), powerIntervalFromScaled (289849574893/164463820800:ℚ) (34395608503173,34591071897906)⟩,⟨powerIntervalFromScaled (1396125665468968679/1000000000000000000:ℚ) (16259234199914,16270602847349), powerIntervalFromScaled (359873135213930017/250000000000000000:ℚ) (17000087728209,17013064428688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (34005451660950,34196908285042), powerIntervalFromScaled (144465012919/82231910400:ℚ) (34158171601741,34351194146995)⟩,⟨powerIntervalFromScaled (1371490102502868679/1000000000000000000:ℚ) (15843011453938,15853497878546), powerIntervalFromScaled (353876191441155017/250000000000000000:ℚ) (16589015834857,16601094407736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372191153359/205579776000:ℚ) (36473104723507,36690243176363), powerIntervalFromScaled (745865520403/411159552000:ℚ) (36631720808792,36850537089257)⟩,⟨powerIntervalFromScaled (1618255408758568679/1000000000000000000:ℚ) (20160548754904,20180885453921), powerIntervalFromScaled (416359764997705017/250000000000000000:ℚ) (21022454666997,21044927644705)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7984812306472,7993021695609), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (289849574893/164463820800:ℚ) (34395608503173,34591071897906), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34539735876684,34736684607913)⟩,⟨powerIntervalFromScaled (1401977665900456541/1000000000000000000:ℚ) (16358601066224,16370182616274), powerIntervalFromScaled (180692395225344879/125000000000000000:ℚ) (17104203623777,17117410088578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (34158171601741,34351194146995), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454)⟩,⟨powerIntervalFromScaled (1378233975757256541/1000000000000000000:ℚ) (15956613951210,15967339620599), powerIntervalFromScaled (177807056032107379/125000000000000000:ℚ) (16707820100029,16720156749230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745865520403/411159552000:ℚ) (36631720808792,36850537089257), powerIntervalFromScaled (31139530587/17131648000:ℚ) (36790709527826,37011210772683)⟩,⟨powerIntervalFromScaled (1625588896462356541/1000000000000000000:ℚ) (20293766217292,20314429688086), powerIntervalFromScaled (209123972284969879/125000000000000000:ℚ) (21161467083359,21184289437041)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34539735876684,34736684607913), powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34684189523774,34882629750695)⟩,⟨powerIntervalFromScaled (1407818796088263287/1000000000000000000:ℚ) (16457972401009,16469767733117), powerIntervalFromScaled (1451575049447253797/1000000000000000000:ℚ) (17208333229045,17221770401971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34311262031408,34505857472454), powerIntervalFromScaled (48352766131/27410636800:ℚ) (34464723086771,34660898408562)⟩,⟨powerIntervalFromScaled (1384971411560663287/1000000000000000000:ℚ) (16070361751352,16081328139248), powerIntervalFromScaled (1429401915233953797/1000000000000000000:ℚ) (16826783201027,16839379491459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31139530587/17131648000:ℚ) (36790709527826,37011210772683), powerIntervalFromScaled (748831947773/411159552000:ℚ) (36950071013882,37172264370013)⟩,⟨powerIntervalFromScaled (1632916161202463287/1000000000000000000:ℚ) (20427144990494,20448136891648), powerIntervalFromScaled (1680538511379053797/1000000000000000000:ℚ) (21300655856476,21323829348332)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8136993011768,8144656701577), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34684189523774,34882629750695), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34828969556898,35028907447196)⟩,⟨powerIntervalFromScaled (1413649033615122763/1000000000000000000:ℚ) (16557346342341,16569356326791), powerIntervalFromScaled (182200022471941801/125000000000000000:ℚ) (17312474623022,17326143438435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (34464723086771,34660898408562), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34618554904423,34816317102217)⟩,⟨powerIntervalFromScaled (1391702389914822763/1000000000000000000:ℚ) (16184253118415,16195461691046), powerIntervalFromScaled (179542643159704301/125000000000000000:ℚ) (16945903359127,16958760848042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748831947773/411159552000:ℚ) (36950071013882,37172264370013), powerIntervalFromScaled (375157580729/205579776000:ℚ) (37109805400018,37333698024390)⟩,⟨powerIntervalFromScaled (1640237182625922763/1000000000000000000:ℚ) (20560683335657,20582005317777), powerIntervalFromScaled (211009904686866801/125000000000000000:ℚ) (21440019202975,21463545587070)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34828969556898,35028907447196), powerIntervalFromScaled (1460377944701/822319104000:ℚ) (34974076088334,35175517818173)⟩,⟨powerIntervalFromScaled (1419468356165127341/1000000000000000000:ℚ) (16656721036556,16668946534488), powerIntervalFromScaled (182951816110106947/125000000000000000:ℚ) (17416625892944,17430527275778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34618554904423,34816317102217), powerIntervalFromScaled (145651583867/82231910400:ℚ) (34772757620725,34972113700076)⟩,⟨powerIntervalFromScaled (1398426890917627341/1000000000000000000:ℚ) (16298286324627,16309738540731), powerIntervalFromScaled (180409264633894447/125000000000000000:ℚ) (17065178803710,17078299040714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375157580729/205579776000:ℚ) (37109805400018,37333698024390), powerIntervalFromScaled (250599458381/137053184000:ℚ) (37269912819074,37495511878728)⟩,⟨powerIntervalFromScaled (1647551940477127341/1000000000000000000:ℚ) (20694379521285,20716033227009), powerIntervalFromScaled (211951741867044447/125000000000000000:ℚ) (21579555346780,21603436369049)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8290736154940,8297835393811), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (1460377944701/822319104000:ℚ) (34974076088334,35175517818173), powerIntervalFromScaled (73158023113/41115955200:ℚ) (35119509230184,35322460984195)⟩,⟨powerIntervalFromScaled (1425276741521498077/1000000000000000000:ℚ) (16756094638159,16768536501589), powerIntervalFromScaled (73480903648153557/50000000000000000:ℚ) (17520785134213,17534919999987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (34772757620725,34972113700076), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550)⟩,⟨powerIntervalFromScaled (1405144894760598077/1000000000000000000:ℚ) (16412459650280,16424156961111), powerIntervalFromScaled (72510040469928557/50000000000000000:ℚ) (17184607772186,17197992299237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250599458381/137053184000:ℚ) (37269912819074,37495511878728), powerIntervalFromScaled (188320397207/102789888000:ℚ) (37430393403676,37657706075712)⟩,⟨powerIntervalFromScaled (1654860414595498077/1000000000000000000:ℚ) (20828231823144,20850218887147), powerIntervalFromScaled (85157129105738557/50000000000000000:ℚ) (21719262519058,21743499917309)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (35119509230184,35322460984195), powerIntervalFromScaled (1465942979819/822319104000:ℚ) (35265269094376,35469737065646)⟩,⟨powerIntervalFromScaled (715537083783511509/500000000000000000:ℚ) (16855465309782,16868124381611), powerIntervalFromScaled (737805394163508497/500000000000000000:ℚ) (17624950450317,17639319705151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34927331371812,35128288348550), powerIntervalFromScaled (8602639373/4837171200:ℚ) (35082276293593,35284841193814)⟩,⟨powerIntervalFromScaled (705928190864911509/500000000000000000:ℚ) (16526771383676,16538715233008), powerIntervalFromScaled (728560600571908497/500000000000000000:ℚ) (17304188509901,17317838861320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188320397207/102789888000:ℚ) (37430393403676,37657706075712), powerIntervalFromScaled (754764802513/411159552000:ℚ) (37591247286236,37820280757800)⟩,⟨powerIntervalFromScaled (831081292458111509/500000000000000000:ℚ) (20962238524217,20984560573217), powerIntervalFromScaled (855332578771208497/500000000000000000:ℚ) (21859138958135,21883734462056)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8446044275381,8452560149078), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (1465942979819/822319104000:ℚ) (35265269094376,35469737065646), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35411355792662,35617346182725)⟩,⟨powerIntervalFromScaled (1436860612281889053/1000000000000000000:ℚ) (16954831222087,16967708336123), powerIntervalFromScaled (1481592651382060011/1000000000000000000:ℚ) (17729119952774,17743724493404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (35082276293593,35284841193814), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35237592521748,35441772381797)⟩,⟨powerIntervalFromScaled (1418561332203589053/1000000000000000000:ℚ) (16641219821008,16653411645147), powerIntervalFromScaled (1464035271289260011/1000000000000000000:ℚ) (17423919270049,17437836972520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (754764802513/411159552000:ℚ) (37591247286236,37820280757800), powerIntervalFromScaled (126041336033/68526592000:ℚ) (37752474598951,37983236067221)⟩,⟨powerIntervalFromScaled (1669458431467889053/1000000000000000000:ℚ) (21096397914607,21119056567373), powerIntervalFromScaled (1718181639831660011/1000000000000000000:ℚ) (21999182909429,22024138240593)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35411355792662,35617346182725), powerIntervalFromScaled (1471508014937/822319104000:ℚ) (35557769436623,35765288455446)⟩,⟨powerIntervalFromScaled (1442636053744158527/1000000000000000000:ℚ) (17054190553732,17067286534698), powerIntervalFromScaled (74378181932065433/50000000000000000:ℚ) (17833291761066,17848132474855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35237592521748,35441772381797), powerIntervalFromScaled (9789210321/5482127360:ℚ) (35393280191734,35599082058193)⟩,⟨powerIntervalFromScaled (1425259726652758527/1000000000000000000:ℚ) (16755803266308,16768244494091), powerIntervalFromScaled (73547149945800433/50000000000000000:ℚ) (17543798313606,17557984886186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126041336033/68526592000:ℚ) (37752474598951,37983236067221), powerIntervalFromScaled (757731229883/411159552000:ℚ) (37914075473808,38146572145980)⟩,⟨powerIntervalFromScaled (1676747934373058527/1000000000000000000:ℚ) (21230708291499,21253705158856), powerIntervalFromScaled (86284600384735433/50000000000000000:ℚ) (22139392625395,22164709497267)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8602919895039,8608833327617), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (1471508014937/822319104000:ℚ) (35557769436623,35765288455446), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35704510137663,35913564003639)⟩,⟨powerIntervalFromScaled (144840047012812663/100000000000000000:ℚ) (17153541491280,17166857154836), powerIntervalFromScaled (1493523726720247009/1000000000000000000:ℚ) (17937464002566,17952541767522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (35393280191734,35599082058193), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454)⟩,⟨powerIntervalFromScaled (143195154563922663/100000000000000000:ℚ) (16870520031340,16883212084149), powerIntervalFromScaled (1477844363201747009/1000000000000000000:ℚ) (17663823909231,17678280863352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757731229883/411159552000:ℚ) (37914075473808,38146572145980), powerIntervalFromScaled (47450902723/25697472000:ℚ) (38076050042577,38310289135855)⟩,⟨powerIntervalFromScaled (168403107384662663/100000000000000000:ℚ) (21365167959074,21388504643910), powerIntervalFromScaled (1733196239941847009/1000000000000000000:ℚ) (22279766365445,22305446483382)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35704510137663,35913564003639), powerIntervalFromScaled (295414610011/164463820800:ℚ) (35851578007016,36062172946949)⟩,⟨powerIntervalFromScaled (363538459925902157/250000000000000000:ℚ) (17252882229147,17266418381902), powerIntervalFromScaled (749736446168148209/500000000000000000:ℚ) (18041634812482,18056950497270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35549339438780,35756770368454), powerIntervalFromScaled (147431440289/82231910400:ℚ) (35705770397895,35914837457796)⟩,⟨powerIntervalFromScaled (359659192453827157/250000000000000000:ℚ) (16985368435534,16998312727297), powerIntervalFromScaled (742369671710498209/500000000000000000:ℚ) (17783994333200,17798723172678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47450902723/25697472000:ℚ) (38076050042577,38310289135855), powerIntervalFromScaled (253565885751/137053184000:ℚ) (38238398436822,38474387178400)⟩,⟨powerIntervalFromScaled (422826957548752157/250000000000000000:ℚ) (21499775228442,21523453325717), powerIntervalFromScaled (870347157740698209/500000000000000000:ℚ) (22420302395895,22446347457158)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8761365518682,8766657273388), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (295414610011/164463820800:ℚ) (35851578007016,36062172946949), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35998973155744,36211115404842)⟩,⟨powerIntervalFromScaled (364974035208849851/250000000000000000:ℚ) (17352210969536,17365968409064), powerIntervalFromScaled (752705556153974771/500000000000000000:ℚ) (18145802333795,18161356797755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (35705770397895,35914837457796), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197)⟩,⟨powerIntervalFromScaled (361328844980824851/250000000000000000:ℚ) (17100346805905,17113544743106), powerIntervalFromScaled (745813959471724771/500000000000000000:ℚ) (17904307869320,17919310090356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253565885751/137053184000:ℚ) (38238398436822,38474387178400), powerIntervalFromScaled (381090435469/205579776000:ℚ) (38401120787892,38638866414945)⟩,⟨powerIntervalFromScaled (424644545953999851/250000000000000000:ℚ) (21634528417593,21658549514342), powerIntervalFromScaled (874093106659124771/500000000000000000:ℚ) (22560998989890,22587410683644)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35998973155744,36211115404842), powerIntervalFromScaled (1482638085173/822319104000:ℚ) (36146695694736,36360391496598)⟩,⟨powerIntervalFromScaled (366406837995599211/250000000000000000:ℚ) (17451525922375,17465505437233), powerIntervalFromScaled (188917295444216503/125000000000000000:ℚ) (18249964717196,18265758810352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35862573203862,36073283471197), powerIntervalFromScaled (148024725763/82231910400:ℚ) (36019747991243,36232108553401)⟩,⟨powerIntervalFromScaled (362996839198549211/250000000000000000:ℚ) (17215453476970,17228906458653), powerIntervalFromScaled (187313758654254003/125000000000000000:ℚ) (18024762808864,18040039900053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381090435469/205579776000:ℚ) (38401120787892,38638866414945), powerIntervalFromScaled (763664084623/411159552000:ℚ) (38564217226930,38803726986598)⟩,⟨powerIntervalFromScaled (426460528799299211/250000000000000000:ℚ) (21769425851316,21793791526658), powerIntervalFromScaled (219458989069216503/125000000000000000:ℚ) (22701854427355,22728634434680)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8921383634156,8926034314324), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (1482638085173/822319104000:ℚ) (36146695694736,36360391496598), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36294745734712,36510001341318)⟩,⟨powerIntervalFromScaled (735673725848356227/500000000000000000:ℚ) (17550825305259,17565027674999), powerIntervalFromScaled (379313655772915509/250000000000000000:ℚ) (18354120121028,18370154684106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (36019747991243,36232108553401), powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914)⟩,⟨powerIntervalFromScaled (729326340673706227/500000000000000000:ℚ) (17330686790678,17344396208456), powerIntervalFromScaled (376346443462815509/250000000000000000:ℚ) (18145357450482,18160910892816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763664084623/411159552000:ℚ) (38564217226930,38803726986598), powerIntervalFromScaled (63762274859/34263296000:ℚ) (38727687884867,38968969034242)⟩,⟨powerIntervalFromScaled (856549802458056227/500000000000000000:ℚ) (21904465861154,21929177686298), powerIntervalFromScaled (440787848096015509/250000000000000000:ℚ) (22842866994919,22870016988810)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (245/256:ℚ) (9082976712639,9086966762569)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36294745734712,36510001341318), powerIntervalFromScaled (1488203120291/822319104000:ℚ) (36443123386220,36659945057921)⟩,⟨powerIntervalFromScaled (1477056418623056439/1000000000000000000:ℚ) (17650107343382,17664533338570), powerIntervalFromScaled (1523159868038048127/1000000000000000000:ℚ) (18458266711218,18474542575662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36177294894380,36391312848914), powerIntervalFromScaled (49539337079/27410636800:ℚ) (36335214047393,36550896502010)⟩,⟨powerIntervalFromScaled (1465311334589856439/1000000000000000000:ℚ) (17446045096333,17460012334394), powerIntervalFromScaled (1512255012446948127/1000000000000000000:ℚ) (18266090100133,18281921367012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63762274859/34263296000:ℚ) (38727687884867,38968969034242), powerIntervalFromScaled (766630511993/411159552000:ℚ) (38891532892427,39134592698542)⟩,⟨powerIntervalFromScaled (1720350633638556439/1000000000000000000:ℚ) (22039646785325,22064706323577), powerIntervalFromScaled (1770624632100148127/1000000000000000000:ℚ) (22984034985867,23011556631243)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9082976712639,9086966762569), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (1488203120291/822319104000:ℚ) (36443123386220,36659945057921), powerIntervalFromScaled (29819712757/16446382080:ℚ) (36591828759640,36810222765146)⟩,⟨powerIntervalFromScaled (1482754231497986627/1000000000000000000:ℚ) (17749370269490,17764020651719), powerIntervalFromScaled (1529054075607012609/1000000000000000000:ℚ) (18562402661230,18578920649214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (36335214047393,36550896502010), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727)⟩,⟨powerIntervalFromScaled (1471963297615286627/1000000000000000000:ℚ) (17561526750522,17575753185636), powerIntervalFromScaled (1519117764765112609/1000000000000000000:ℚ) (18386959071015,18403069628244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (766630511993/411159552000:ℚ) (38891532892427,39134592698542), powerIntervalFromScaled (22591580167/12092928000:ℚ) (39055752380126,39300598119941)⟩,⟨powerIntervalFromScaled (1727595182118686627/1000000000000000000:ℚ) (22174966968677,22200375775447), powerIntervalFromScaled (1778091611086512609/1000000000000000000:ℚ) (23125356700071,23153251653780)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (36591828759640,36810222765146), powerIntervalFromScaled (1493768155409/822319104000:ℚ) (36740861965181,36960834581551)⟩,⟨powerIntervalFromScaled (1488440869148729703/1000000000000000000:ℚ) (17848612323803,17863487845712), powerIntervalFromScaled (1534937223109263867/1000000000000000000:ℚ) (18666526151995,18683287076440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36493505584180,36710859656727), powerIntervalFromScaled (149211296711/82231910400:ℚ) (36652169638425,36871202456872)⟩,⟨powerIntervalFromScaled (1478608551602729703/1000000000000000000:ℚ) (17677130117027,17691617118554), powerIntervalFromScaled (1525974010641363867/1000000000000000000:ℚ) (18507962683487,18524353989290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22591580167/12092928000:ℚ) (39055752380126,39300598119941), powerIntervalFromScaled (256532313121/137053184000:ℚ) (39220346478272,39466985438660)⟩,⟨powerIntervalFromScaled (1734833231197329703/1000000000000000000:ℚ) (22310424762609,22336184385418), powerIntervalFromScaled (1785552308820163867/1000000000000000000:ℚ) (23266830443928,23295100354752)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (1493768155409/822319104000:ℚ) (36740861965181,36960834581551), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36890223112885,37111780625517)⟩,⟨powerIntervalFromScaled (373529077623304879/250000000000000000:ℚ) (17947831753983,17962933159269), powerIntervalFromScaled (1540809287952270821/1000000000000000000:ℚ) (18770635371873,18787640036459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (36652169638425,36871202456872), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020)⟩,⟨powerIntervalFromScaled (371311769454404879/250000000000000000:ℚ) (17792853566786,17807602496680), powerIntervalFromScaled (1532823730002570821/1000000000000000000:ℚ) (18629099265013,18645772770032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (256532313121/137053184000:ℚ) (39220346478272,39466985438660), powerIntervalFromScaled (96385019131/51394944000:ℚ) (39385315316970,39633754794703)⟩,⟨powerIntervalFromScaled (435516190450579879/250000000000000000:ℚ) (22446018525035,22472130503522), powerIntervalFromScaled (1793006704870870821/1000000000000000000:ℚ) (23408454530321,23437101038981)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (249/256:ℚ) (9410897561490,9413507052024)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36890223112885,37111780625517), powerIntervalFromScaled (88196070031/48371712000:ℚ) (37039912312626,37263061015246)⟩,⟨powerIntervalFromScaled (187472566817350693/125000000000000000:ℚ) (18047026815057,18062354838494), powerIntervalFromScaled (1546670247638371391/1000000000000000000:ℚ) (18874728516579,18891977715763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36811206343589,37031925046020), powerIntervalFromScaled (29960916437/16446382080:ℚ) (36970615832919,37193027567514)⟩,⟨powerIntervalFromScaled (186484857201150693/125000000000000000:ℚ) (17908695477791,17923707690608), powerIntervalFromScaled (1539666902865171391/1000000000000000000:ℚ) (18750367150071,18767324297379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96385019131/51394944000:ℚ) (39385315316970,39633754794703), powerIntervalFromScaled (772563366733/411159552000:ℚ) (39550659026117,39800906327857)⟩,⟨powerIntervalFromScaled (218661219368413193/125000000000000000:ℚ) (22581746620314,22608212486243), powerIntervalFromScaled (1800454778899471391/1000000000000000000:ℚ) (23550227278542,23579252017708)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9410897561490,9413507052024), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (88196070031/48371712000:ℚ) (37039912312626,37263061015246), powerIntervalFromScaled (751057854043/411159552000:ℚ) (37189929674110,37414675868761)⟩,⟨powerIntervalFromScaled (1505433520381363511/1000000000000000000:ℚ) (18146195769365,18161751136819), powerIntervalFromScaled (155252007976443419/100000000000000000:ℚ) (18978803789131,18996298308161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (36970615832919,37193027567514), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469)⟩,⟨powerIntervalFromScaled (1498503872410663511/1000000000000000000:ℚ) (18024654235032,18039931077939), powerIntervalFromScaled (154650350933523419/100000000000000000:ℚ) (18871764680104,18889006905207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772563366733/411159552000:ℚ) (39550659026117,39800906327857), powerIntervalFromScaled (129007763403/68526592000:ℚ) (39716377735404,39968440177688)⟩,⟨powerIntervalFromScaled (1756508191730463511/1000000000000000000:ℚ) (22717607419187,22744428696451), powerIntervalFromScaled (180789651065713419/100000000000000000:ℚ) (23692147014239,23721551608531)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (37189929674110,37414675868761), powerIntervalFromScaled (300979645129/164463820800:ℚ) (37340275306877,37566625303909)⟩,⟨powerIntervalFromScaled (377768811801352039/250000000000000000:ℚ) (18245336886517,18261120314961), powerIntervalFromScaled (1558358762021369141/1000000000000000000:ℚ) (19082859399805,19100600014733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37130398239443,37354510164469), powerIntervalFromScaled (50132622553/27410636800:ℚ) (37290553695976,37516372979769)⟩,⟨powerIntervalFromScaled (376280525934677039/250000000000000000:ℚ) (18140728230433,18156271043214), powerIntervalFromScaled (1553333529607369141/1000000000000000000:ℚ) (18993290203446,19010818934286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129007763403/68526592000:ℚ) (39716377735404,39968440177688), powerIntervalFromScaled (775529794103/411159552000:ℚ) (39882471574322,40136356483547)⟩,⟨powerIntervalFromScaled (440930013333702039/250000000000000000:ℚ) (22853599298731,22880777503365), powerIntervalFromScaled (1815331879985169141/1000000000000000000:ℚ) (23834212069371,23863998135367)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (300979645129/164463820800:ℚ) (37340275306877,37566625303909), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37490949320298,37718909438360)⟩,⟨powerIntervalFromScaled (758352847141300849/500000000000000000:ℚ) (18344448443325,18360460640857), powerIntervalFromScaled (62567450887725013/40000000000000000:ℚ) (19186893566075,19204881043777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (37290553695976,37516372979769), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069)⟩,⟨powerIntervalFromScaled (755866766596250849/500000000000000000:ℚ) (18256915862783,18272725977845), powerIntervalFromScaled (62406277758561013/40000000000000000:ℚ) (19114942075255,19132758732221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (775529794103/411159552000:ℚ) (39882471574322,40136356483547), powerIntervalFromScaled (194253251947/102789888000:ℚ) (40048940672156,40304655384568)⟩,⟨powerIntervalFromScaled (885462660513550849/500000000000000000:ℚ) (22989720642306,23017257282489), powerIntervalFromScaled (72910434672557013/40000000000000000:ℚ) (23976420782141,24006589928383)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37490949320298,37718909438360), powerIntervalFromScaled (1510463260763/822319104000:ℚ) (37641951823583,37871528389606)⟩,⟨powerIntervalFromScaled (1522324840970889991/1000000000000000000:ℚ) (18443528723748,18459770389607), powerIntervalFromScaled (1570002588155688829/1000000000000000000:ℚ) (19290904512558,19309139610742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37451082335115,37678616156069), powerIntervalFromScaled (150991153133/82231910400:ℚ) (37611984289244,37841239835797)⟩,⟨powerIntervalFromScaled (1518338142452589991/1000000000000000000:ℚ) (18373215537660,18389294280040), powerIntervalFromScaled (1566973732774788829/1000000000000000000:ℚ) (19236718657448,19254824653381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194253251947/102789888000:ℚ) (40048940672156,40304655384568), powerIntervalFromScaled (259498740491/137053184000:ℚ) (40215785157988,40473337019672)⟩,⟨powerIntervalFromScaled (1778123976156689991/1000000000000000000:ℚ) (23125969839484,23153866415549), powerIntervalFromScaled (1830183451162288829/1000000000000000000:ℚ) (24118771496955,24149325323954)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (1510463260763/822319104000:ℚ) (37641951823583,37871528389606), powerIntervalFromScaled (756622889161/411159552000:ℚ) (37793282925772,38024482274967)⟩,⟨powerIntervalFromScaled (305586533343037951/200000000000000000:ℚ) (18542576018863,18559047843443), powerIntervalFromScaled (1575807687877118901/1000000000000000000:ℚ) (19394890470973,19413373938201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (150991153133/82231910400:ℚ) (37611984289244,37841239835797), powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154)⟩,⟨powerIntervalFromScaled (304987182656257951/200000000000000000:ℚ) (18489625667383,18505974354759), powerIntervalFromScaled (1573783876495818901/1000000000000000000:ℚ) (19358618318643,19377015058841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (259498740491/137053184000:ℚ) (40215785157988,40473337019672), powerIntervalFromScaled (389989717579/205579776000:ℚ) (40383005160699,40642401527562)⟩,⟨powerIntervalFromScaled (357063200031137951/200000000000000000:ℚ) (23262345286016,23290603290454), powerIntervalFromScaled (1837599613136618901/1000000000000000000:ℚ) (24261262564356,24292202664599)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (37793282925772,38024482274967), powerIntervalFromScaled (1516028295881/822319104000:ℚ) (37944942735744,38177771211586)⟩,⟨powerIntervalFromScaled (1533529151044797041/1000000000000000000:ℚ) (18641588626779,18658291291646), powerIntervalFromScaled (1581601549415807491/1000000000000000000:ℚ) (19498849680072,19517582255771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37773259690533,38004244161154), powerIntervalFromScaled (151584438607/82231910400:ℚ) (37934908670941,38167629274115)⟩,⟨powerIntervalFromScaled (1531526827520897041/1000000000000000000:ℚ) (18606144670933,18622764613626), powerIntervalFromScaled (1580587355668707491/1000000000000000000:ℚ) (19480639434087,19499328316310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (389989717579/205579776000:ℚ) (40383005160699,40642401527562), powerIntervalFromScaled (781462648843/411159552000:ℚ) (40550600808970,40811849046730)⟩,⟨powerIntervalFromScaled (1792501374537497041/1000000000000000000:ℚ) (23398845383760,23427466301233), powerIntervalFromScaled (1845009332930207491/1000000000000000000:ℚ) (24403892340976,24435220298932)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1516028295881/822319104000:ℚ) (37944942735744,38177771211586), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (769557136787087231/500000000000000000:ℚ) (18740564852614,18757499030522), powerIntervalFromScaled (1587384150920579251/1000000000000000000:ℚ) (19602780385607,19621762800086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151584438607/82231910400:ℚ) (37934908670941,38167629274115), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (769055433546937231/500000000000000000:ℚ) (18722770973904,18739663474888), powerIntervalFromScaled (1587384150920579251/1000000000000000000:ℚ) (19602780385607,19621762800086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (781462648843/411159552000:ℚ) (40550600808970,40811849046730), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40718572231280,40981679715452)⟩,⟨powerIntervalFromScaled (899840040448387231/500000000000000000:ℚ) (23535468540646,23564453847986), powerIntervalFromScaled (1852412590822779251/1000000000000000000:ℚ) (24546659189490,24578376581616)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T6Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T6Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T6Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T6Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T6Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T6Pack4Fast.wy smallRowParametersB8T6Pack4Fast.wz smallRowParametersB8T6Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T7Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(5813910273129/8000000000000:ℚ),(3515446273129/8000000000000:ℚ),(3597/15625:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (211099578811,214851361151), powerIntervalFromScaled (18788821/214145600:ℚ) (48482713419,49676960343)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (548590945276601391/1000000000000000000:ℚ) (4165219733535,4170461198661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (559686231/4282912000:ℚ) (116008545850,118393518742)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (535982664954101391/1000000000000000000:ℚ) (4026317007881,4031580020165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (232871063/1606092000:ℚ) (145661837366,148502010276)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (535982664954101391/1000000000000000000:ℚ) (4026317007881,4031580020165)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/214145600:ℚ) (48482713419,49676960343), powerIntervalFromScaled (232871063/1070728000:ℚ) (353985637242,359427479581)⟩,⟨powerIntervalFromScaled (244716400262210057/500000000000000000:ℚ) (3526553229523,3531835030354), powerIntervalFromScaled (719969837468097333/1000000000000000000:ℚ) (6192444851557,6196707770881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (116008545850,118393518742), powerIntervalFromScaled (6508454567/25697472000:ℚ) (494147465853,500980356828)⟩,⟨powerIntervalFromScaled (237638756399860057/500000000000000000:ℚ) (3378764631696,3384033105386), powerIntervalFromScaled (713217254224997333/1000000000000000000:ℚ) (6107906924843,6112232288790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (145661837366,148502010276), powerIntervalFromScaled (882523/3212184:ℚ) (590536986665,598215756045)⟩,⟨powerIntervalFromScaled (232776986439010057/500000000000000000:ℚ) (3278405840064,3283659994720), powerIntervalFromScaled (710251925073397333/1000000000000000000:ℚ) (6070898597904,6075250771350)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1070728000:ℚ) (353985637242,359427479581), powerIntervalFromScaled (151167271/535364000:ℚ) (627004782083,634983977724)⟩,⟨powerIntervalFromScaled (329710870879508537/500000000000000000:ℚ) (5447667972618,5452421344339), powerIntervalFromScaled (77243281352913311/100000000000000000:ℚ) (6861525402486,6865237428307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (494147465853,500980356828), powerIntervalFromScaled (1077816421/3426329600:ℚ) (794323279362,803563374901)⟩,⟨powerIntervalFromScaled (321281901020658537/500000000000000000:ℚ) (5245712051903,5250574011249), powerIntervalFromScaled (75841663066803311/100000000000000000:ℚ) (6680665149551,6684535721916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (590536986665,598215756045), powerIntervalFromScaled (1090913437/3212184000:ℚ) (939437364788,949637663649)⟩,⟨powerIntervalFromScaled (313978186583258537/500000000000000000:ℚ) (5072669527148,5077615665618), powerIntervalFromScaled (74877767858683311/100000000000000000:ℚ) (6557172368691,6561147173284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/535364000:ℚ) (627004782083,634983977724), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (706314712423295661/1000000000000000000:ℚ) (6021870281489,6026257473099), powerIntervalFromScaled (817854645324102759/1000000000000000000:ℚ) (7457947146828,7461088804347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (794323279362,803563374901), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1173061976694,1184597014884)⟩,⟨powerIntervalFromScaled (687526019404095661/1000000000000000000:ℚ) (5789634251253,5794179453064), powerIntervalFromScaled (801122795596202759/1000000000000000000:ℚ) (7236429910072,7239791700939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (939437364788,949637663649), powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793)⟩,⟨powerIntervalFromScaled (666969814713195661/1000000000000000000:ℚ) (5538867045587,5543567835362), powerIntervalFromScaled (786611387053602759/1000000000000000000:ℚ) (7046019167788,7049562415570)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (813059521/2141456000:ℚ) (1199264211632,1210934748858)⟩,⟨powerIntervalFromScaled (94717836205286771/125000000000000000:ℚ) (6672007184259,6675885171717), powerIntervalFromScaled (203626631555614257/250000000000000000:ℚ) (7413452636553,7416639277255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1173061976694,1184597014884), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1392755254935,1405348560678)⟩,⟨powerIntervalFromScaled (92287663557536771/125000000000000000:ℚ) (6423775472601,6427859117726), powerIntervalFromScaled (198955657420989257/250000000000000000:ℚ) (7166699042779,7170128129752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793), powerIntervalFromScaled (561399637/1284873600:ℚ) (1631179182960,1644741130732)⟩,⟨powerIntervalFromScaled (89295256431861771/125000000000000000:ℚ) (6122213298825,6126528212640), powerIntervalFromScaled (193841377015614257/250000000000000000:ℚ) (6899559680662,6903237488206)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (813059521/2141456000:ℚ) (1199264211632,1210934748858), powerIntervalFromScaled (882523/2141456:ℚ) (1435115849962,1447894079299)⟩,⟨powerIntervalFromScaled (383353772833249461/500000000000000000:ℚ) (6787464930169,6791242716515), powerIntervalFromScaled (411645530615665701/500000000000000000:ℚ) (7530371945866,7533439569816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1392755254935,1405348560678), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1633078426166,1646647415111)⟩,⟨powerIntervalFromScaled (373416106042649461/500000000000000000:ℚ) (6532335371224,6536330738076), powerIntervalFromScaled (401970978450515701/500000000000000000:ℚ) (7273606194642,7276931712762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1631179182960,1644741130732), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1908153071074,1922640479829)⟩,⟨powerIntervalFromScaled (359616452806749461/500000000000000000:ℚ) (6183201194707,6187471022977), powerIntervalFromScaled (390049782049265701/500000000000000000:ℚ) (6961095217734,6964717027357)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/2141456:ℚ) (1435115849962,1447894079299), powerIntervalFromScaled (951986479/2141456000:ℚ) (1694136338882,1707926361532)⟩,⟨powerIntervalFromScaled (154178706131287449/200000000000000000:ℚ) (6841588833963,6845318675388), powerIntervalFromScaled (51708867963898651/62500000000000000:ℚ) (7584480590682,7587492251448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1633078426166,1646647415111), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1894318580264,1908764372976)⟩,⟨powerIntervalFromScaled (150161945902407449/200000000000000000:ℚ) (6583146380241,6587099536879), powerIntervalFromScaled (50471601862623651/62500000000000000:ℚ) (7321214967459,7324493636041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1908153071074,1922640479829), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2208876031505,2224159836663)⟩,⟨powerIntervalFromScaled (143854036628667449/200000000000000000:ℚ) (6183668678700,6187938158037), powerIntervalFromScaled (48752385331948651/62500000000000000:ℚ) (6960296027590,6963918569500)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (951986479/2141456000:ℚ) (1694136338882,1707926361532), powerIntervalFromScaled (510724979/1070728000:ℚ) (1976661881779,1991348668234)⟩,⟨powerIntervalFromScaled (192574865280221751/250000000000000000:ℚ) (6833899411906,6837636102449), powerIntervalFromScaled (6458261575443101/7812500000000000:ℚ) (7575330135517,7578351299375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1894318580264,1908764372976), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2176746917563,2191955061475)⟩,⟨powerIntervalFromScaled (187559705449196751/250000000000000000:ℚ) (6575845681967,6579804938229), powerIntervalFromScaled (12603738398726827/15625000000000000:ℚ) (7309231527765,7312522030620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2208876031505,2224159836663), powerIntervalFromScaled (429021187/803046000:ℚ) (2533651709910,2549585208540)⟩,⟨powerIntervalFromScaled (178618951772571751/250000000000000000:ℚ) (6123635462195,6127949334563), powerIntervalFromScaled (24224484762325529/31250000000000000:ℚ) (6897197445156,6900877386708)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/1070728000:ℚ) (1976661881779,1991348668234), powerIntervalFromScaled (1090913437/2141456000:ℚ) (2283009333363,2298459605559)⟩,⟨powerIntervalFromScaled (152985569335618207/200000000000000000:ℚ) (6764494788783,6768292736050), powerIntervalFromScaled (821240755290357037/1000000000000000000:ℚ) (7503031595361,7506127284894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2176746917563,2191955061475), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2480620590335,2496461707175)⟩,⟨powerIntervalFromScaled (149025527303298207/200000000000000000:ℚ) (6510598110396,6514611362109), powerIntervalFromScaled (801232251711957037/1000000000000000000:ℚ) (7237872189928,7241232578669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2533651709910,2549585208540), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2882768228232,2899187804887)⟩,⟨powerIntervalFromScaled (140971005349058207/200000000000000000:ℚ) (6003725274609,6008125281207), powerIntervalFromScaled (765541772477257037/1000000000000000000:ℚ) (6772415812838,6776206820434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/2141456000:ℚ) (2283009333363,2298459605559), powerIntervalFromScaled (290094229/535364000:ℚ) (2613478525592,2629541544542)⟩,⟨powerIntervalFromScaled (754784935025233409/1000000000000000000:ℚ) (6634051374772,6637961678893), powerIntervalFromScaled (811099115470216351/1000000000000000000:ℚ) (7368256236381,7371488177664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2480620590335,2496461707175), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2806184232587,2822514602922)⟩,⟨powerIntervalFromScaled (735487629187233409/1000000000000000000:ℚ) (6388095715114,6392207801573), powerIntervalFromScaled (791337989773016351/1000000000000000000:ℚ) (7107863626201,7111348737575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2882768228232,2899187804887), powerIntervalFromScaled (384895037/642436800:ℚ) (3256499854430,3273225637226)⟩,⟨powerIntervalFromScaled (690416525756833409/1000000000000000000:ℚ) (5825174855152,5829696728847), powerIntervalFromScaled (751123225983316351/1000000000000000000:ℚ) (6587156418252,6591106219620)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (290094229/535364000:ℚ) (2613478525592,2629541544542), powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149)⟩,⟨powerIntervalFromScaled (350949680562020491/500000000000000000:ℚ) (5967036878256,5971462555534), powerIntervalFromScaled (812182185778885881/1000000000000000000:ℚ) (7382612817383,7385830411975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2806184232587,2822514602922), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3523304889872,3540127852837)⟩,⟨powerIntervalFromScaled (342177161277620491/500000000000000000:ℚ) (5750715029729,5755285418109), powerIntervalFromScaled (792911615079385881/1000000000000000000:ℚ) (7128491144974,7131956693601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3256499854430,3273225637226), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171)⟩,⟨powerIntervalFromScaled (314404506660920491/500000000000000000:ℚ) (5082719819631,5087661297983), powerIntervalFromScaled (747880052895085881/1000000000000000000:ℚ) (6545709055463,6549693367202)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (341551153898231759/1000000000000000000:ℚ) (2086626104182,2091326573834), powerIntervalFromScaled (396449622977312769/500000000000000000:ℚ) (7128328933759,7131794636558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3523304889872,3540127852837), powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493)⟩,⟨powerIntervalFromScaled (341551153898231759/1000000000000000000:ℚ) (2086626104182,2091326573834), powerIntervalFromScaled (387679755506512769/500000000000000000:ℚ) (6899481837157,6903159715042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (359902776986862769/500000000000000000:ℚ) (6190383796122,6194648257647)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452432412671468241/1000000000000000000:ℚ) (3144494399645,3149722551624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7301735938810,7312228395493), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12589799644432,12603106920179)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (452432412671468241/1000000000000000000:ℚ) (3144494399645,3149722551624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (859600263119485881/1000000000000000000:ℚ) (8019685508910,8022227239252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12589799644432,12603106920179), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (768343152331485881/1000000000000000000:ℚ) (6808596887236,6812356027536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718)⟩,⟨powerIntervalFromScaled (8238211479749271/125000000000000000:ℚ) (189297312325,190378684757), powerIntervalFromScaled (1048939631209885881/1000000000000000000:ℚ) (10720760791497,10721833769618)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (1622140643/1070728000:ℚ) (24733887103712,24836847321813)⟩,⟨powerIntervalFromScaled (251174335030158537/500000000000000000:ℚ) (3663124714798,3668410913842), powerIntervalFromScaled (1108859855713702759/1000000000000000000:ℚ) (11624339538161,11626855771446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23478036374958,23570134159236)⟩,⟨powerIntervalFromScaled (205897208952658537/500000000000000000:ℚ) (2741122032910,2746220834300), powerIntervalFromScaled (982188539456002759/1000000000000000000:ℚ) (9741246291845,9741612998127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718), powerIntervalFromScaled (252516587/160609200:ℚ) (26817142046702,26938765346372)⟩,⟨powerIntervalFromScaled (345085844059308537/500000000000000000:ℚ) (5822161770948,5826685634467), powerIntervalFromScaled (1319051658169602759/1000000000000000000:ℚ) (14968416880337,14977101376372)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (1622140643/1070728000:ℚ) (24733887103712,24836847321813), powerIntervalFromScaled (845802061/535364000:ℚ) (27101334299922,27225562984469)⟩,⟨powerIntervalFromScaled (847452251562174001/1000000000000000000:ℚ) (7854898479261,7857622232651), powerIntervalFromScaled (1191994407256897333/1000000000000000000:ℚ) (12915244362941,12919996351151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23478036374958,23570134159236), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25650949928119,25762029562504)⟩,⟨powerIntervalFromScaled (721867178686774001/1000000000000000000:ℚ) (6216263998795,6220509023911), powerIntervalFromScaled (1045641065060397333/1000000000000000000:ℚ) (10671688675935,10672686332929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26817142046702,26938765346372), powerIntervalFromScaled (5258722177/3212184000:ℚ) (29288288357285,29433017581894)⟩,⟨powerIntervalFromScaled (1055777745861174001/1000000000000000000:ℚ) (10822714542658,10823945042838), powerIntervalFromScaled (1412739866999397333/1000000000000000000:ℚ) (16541837642178,16553814070380)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/535364000:ℚ) (27101334299922,27225562984469), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29586335048022,29733918024001)⟩,⟨powerIntervalFromScaled (490064489237360057/500000000000000000:ℚ) (9711464148930,9711872434964), powerIntervalFromScaled (337329686807205251/250000000000000000:ℚ) (15471327981713,15481039895707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25650949928119,25762029562504), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27928331295645,28060219600597)⟩,⟨powerIntervalFromScaled (417545270647210057/500000000000000000:ℚ) (7688321398999,7691224112252), powerIntervalFromScaled (295487226222105251/250000000000000000:ℚ) (12757007037522,12761474580815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (29288288357285,29433017581894), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31877744058664,32047721323156)⟩,⟨powerIntervalFromScaled (599412192105510057/500000000000000000:ℚ) (13023179139639,13028126754050), powerIntervalFromScaled (395174769286080251/250000000000000000:ℚ) (19482645175514,19501338869090)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29586335048022,29733918024001), powerIntervalFromScaled (3591598681/2141456000:ℚ) (30873186217832,31033248491282)⟩,⟨powerIntervalFromScaled (586285265013767077/500000000000000000:ℚ) (12609831495269,12614037015351), powerIntervalFromScaled (1375050658289701391/1000000000000000000:ℚ) (15902958341576,15913570867486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27928331295645,28060219600597), powerIntervalFromScaled (167798991413/102789888000:ℚ) (29106428459629,29249423294487)⟩,⟨powerIntervalFromScaled (503385077394917077/500000000000000000:ℚ) (10098767739999,10098910466120), powerIntervalFromScaled (1196668138610201391/1000000000000000000:ℚ) (12989073373903,12993959033603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31877744058664,32047721323156), powerIntervalFromScaled (2228523133/1284873600:ℚ) (33217098537849,33400522614760)⟩,⟨powerIntervalFromScaled (700855715545867077/500000000000000000:ℚ) (16354076284427,16365648120776), powerIntervalFromScaled (1611778070637501391/1000000000000000000:ℚ) (20043112804244,20063162494343)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (3591598681/2141456000:ℚ) (30873186217832,31033248491282), powerIntervalFromScaled (45763277/26768200:ℚ) (32189744155990,32362830930312)⟩,⟨powerIntervalFromScaled (77655463704348183/62500000000000000:ℚ) (13719797702359,13726038446694), powerIntervalFromScaled (1451843373886135531/1000000000000000000:ℚ) (17212966891974,17226414352325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (29106428459629,29249423294487), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30310916932001,30465495388430)⟩,⟨powerIntervalFromScaled (66613227715579433/62500000000000000:ℚ) (10972862572613,10974327571586), powerIntervalFromScaled (1262109819697935531/1000000000000000000:ℚ) (14036545117985,14043390852988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (33217098537849,33400522614760), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34586339829339,34783769444803)⟩,⟨powerIntervalFromScaled (92304915704454433/62500000000000000:ℚ) (17647013225157,17661432238898), powerIntervalFromScaled (1693937225335235531/1000000000000000000:ℚ) (21548479579756,21572281508508)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (45763277/26768200:ℚ) (32189744155990,32362830930312), powerIntervalFromScaled (3730525639/2141456000:ℚ) (33536111475199,33722775652860)⟩,⟨powerIntervalFromScaled (32816151983706059/25000000000000000:ℚ) (14862653137840,14871124636302), powerIntervalFromScaled (764466942667239859/500000000000000000:ℚ) (18560277365162,18576790403248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30310916932001,30465495388430), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31541885225061,31708531009856)⟩,⟨powerIntervalFromScaled (28119083923733559/25000000000000000:ℚ) (11867978670033,11870901718293), powerIntervalFromScaled (663754710517039859/500000000000000000:ℚ) (15108424191069,15117392302716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34586339829339,34783769444803), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35985567785366,36197569193175)⟩,⟨powerIntervalFromScaled (38807641167078559/25000000000000000:ℚ) (18974985610270,18992471114760), powerIntervalFromScaled (888206619682989859/500000000000000000:ℚ) (23093567806702,23121378679654)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (3730525639/2141456000:ℚ) (33536111475199,33722775652860), powerIntervalFromScaled (1899994559/1070728000:ℚ) (34912389203730,35113191288000)⟩,⟨powerIntervalFromScaled (1383038166622193181/1000000000000000000:ℚ) (16037696964343,16048594106353), powerIntervalFromScaled (803156284211417129/500000000000000000:ℚ) (19944189183241,19963997877256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31541885225061,31708531009856), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32799420523385,32978623876517)⟩,⟨powerIntervalFromScaled (1183615541608393181/1000000000000000000:ℚ) (12783217661696,12787732126343), powerIntervalFromScaled (696427913637267129/500000000000000000:ℚ) (16203795119347,16215045363455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35985567785366,36197569193175), powerIntervalFromScaled (367743343/200761500:ℚ) (37414880765959,37642027654493)⟩,⟨powerIntervalFromScaled (1627983797638893181/1000000000000000000:ℚ) (20337330654675,20358101259476), powerIntervalFromScaled (929598102536067129/500000000000000000:ℚ) (24677705589450,24709781499199)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1070728000:ℚ) (34912389203730,35113191288000), powerIntervalFromScaled (1533888343/856582400:ℚ) (35611775622756,35819859198179)⟩,⟨powerIntervalFromScaled (1487507639817628271/1000000000000000000:ℚ) (17832313898771,17847152391514), powerIntervalFromScaled (403134425295157311/250000000000000000:ℚ) (20056873983102,20076957253798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32799420523385,32978623876517), powerIntervalFromScaled (119216781031/68526592000:ℚ) (33438177692379,33623845689476)⟩,⟨powerIntervalFromScaled (1276210771783128271/1000000000000000000:ℚ) (14265559232087,14272848814587), powerIntervalFromScaled (348234087577582311/250000000000000000:ℚ) (16205159649126,16216412804235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (37414880765959,37642027654493), powerIntervalFromScaled (23743964389/12848736000:ℚ) (38140849481966,38375786542545)⟩,⟨powerIntervalFromScaled (1737756796040528271/1000000000000000000:ℚ) (22365211623529,22391113473535), powerIntervalFromScaled (467032608904307311/250000000000000000:ℚ) (24850631105467,24883181640821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (1533888343/856582400:ℚ) (35611775622756,35819859198179), powerIntervalFromScaled (3869452597/2141456000:ℚ) (36318676838720,36534184838405)⟩,⟨powerIntervalFromScaled (1523594377858756541/1000000000000000000:ℚ) (18465937144144,18482230814063), powerIntervalFromScaled (825350675169820263/500000000000000000:ℚ) (20752026755909,20773823879155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (33438177692379,33623845689476), powerIntervalFromScaled (180400340137/102789888000:ℚ) (34083608727234,34275866342323)⟩,⟨powerIntervalFromScaled (1306234584821056541/1000000000000000000:ℚ) (14757027454263,14765287315504), powerIntervalFromScaled (712434750365720263/500000000000000000:ℚ) (16749121261680,16761547914255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (38140849481966,38375786542545), powerIntervalFromScaled (11976177413/6424368000:ℚ) (38874375687557,39117249089466)⟩,⟨powerIntervalFromScaled (1776501763779756541/1000000000000000000:ℚ) (23095244144746,23123059449992), powerIntervalFromScaled (954503887722870263/500000000000000000:ℚ) (25646634947077,25681392452606)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (3869452597/2141456000:ℚ) (36318676838720,36534184838405), powerIntervalFromScaled (7808368673/4282912000:ℚ) (37033105057823,37256181338653)⟩,⟨powerIntervalFromScaled (1559736816560098077/1000000000000000000:ℚ) (19107444763438,19125243643396), powerIntervalFromScaled (1688930208243053797/1000000000000000000:ℚ) (21455764233907,21479330569424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (34083608727234,34275866342323), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34735724171578,34934697173346)⟩,⟨powerIntervalFromScaled (1336230005411498077/1000000000000000000:ℚ) (15253209271077,15262472642825), powerIntervalFromScaled (1456781791712353797/1000000000000000000:ℚ) (17298317633502,17311954906272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (38874375687557,39117249089466), powerIntervalFromScaled (24160745263/12848736000:ℚ) (39615471279303,39866428096182)⟩,⟨powerIntervalFromScaled (1815306701443798077/1000000000000000000:ℚ) (23833730542503,23863515313441), powerIntervalFromScaled (1949954883995953797/1000000000000000000:ℚ) (26451838996887,26488865228143)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (7808368673/4282912000:ℚ) (37033105057823,37256181338653), powerIntervalFromScaled (984729019/535364000:ℚ) (37755072396750,37985861733780)⟩,⟨powerIntervalFromScaled (159593403224812663/100000000000000000:ℚ) (19756764351213,19776118386319), powerIntervalFromScaled (863611627570208497/500000000000000000:ℚ) (22168013461624,22193404291949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34735724171578,34934697173346), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35394534493813,35600349440920)⟩,⟨powerIntervalFromScaled (136619594362362663/100000000000000000:ℚ) (15754008297135,15764308102380), powerIntervalFromScaled (744336012927208497/500000000000000000:ℚ) (17852650091537,17867534790358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (39615471279303,39866428096182), powerIntervalFromScaled (243691357/128487360:ℚ) (40364148069205,40623336273721)⟩,⟨powerIntervalFromScaled (185417065439612663/100000000000000000:ℚ) (24580600600262,24612410752942), powerIntervalFromScaled (995485354567258497/500000000000000000:ℚ) (27266172159492,27305528789333)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (984729019/535364000:ℚ) (37755072396750,37985861733780), powerIntervalFromScaled (7947295631/4282912000:ℚ) (38484590884116,38723238965049)⟩,⟨powerIntervalFromScaled (816092560949056227/500000000000000000:ℚ) (20413825528475,20434784575379), powerIntervalFromScaled (882789747073148209/500000000000000000:ℚ) (22888703442563,22915973972064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35394534493813,35600349440920), powerIntervalFromScaled (370251691817/205579776000:ℚ) (36060050088298,36272834324760)⟩,⟨powerIntervalFromScaled (698065665802206227/500000000000000000:ℚ) (16259330318970,16270699171927), powerIntervalFromScaled (760269515058698209/500000000000000000:ℚ) (18412022064746,18428190678307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (40364148069205,40623336273721), powerIntervalFromScaled (24577526137/12848736000:ℚ) (41120417786011,41387986244616)⟩,⟨powerIntervalFromScaled (946546344571806227/500000000000000000:ℚ) (25335785867298,25369677222746), powerIntervalFromScaled (1016027111051498209/500000000000000000:ℚ) (28089565064594,28131313682257)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (7947295631/4282912000:ℚ) (38484590884116,38723238965049), powerIntervalFromScaled (801675911/428291200:ℚ) (39221672461874,39468325881618)⟩,⟨powerIntervalFromScaled (417122300596679879/250000000000000000:ℚ) (21078559833758,21101173659999), powerIntervalFromScaled (1803997950407748127/1000000000000000000:ℚ) (23617765037081,23646970391040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (36060050088298,36272834324760), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36732281276503,36952162927133)⟩,⟨powerIntervalFromScaled (356508780701229879/250000000000000000:ℚ) (16769083184012,16781553390185), powerIntervalFromScaled (1552381654959248127/1000000000000000000:ℚ) (18976338980204,18993827679809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (41120417786011,41387986244616), powerIntervalFromScaled (12392958287/6424368000:ℚ) (41884292076510,42160390544263)⟩,⟨powerIntervalFromScaled (483017973144054879/250000000000000000:ℚ) (26099219572277,26135247855931), powerIntervalFromScaled (2073204416672248127/1000000000000000000:ℚ) (28921949984727,28966152094948)⟩⟩])

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (801675911/428291200:ℚ) (39221672461874,39468325881618), powerIntervalFromScaled (8086222589/4282912000:ℚ) (39966328986690,40221135241995)⟩,⟨powerIntervalFromScaled (852422704891150849/500000000000000000:ℚ) (21750900622371,21775218905784), powerIntervalFromScaled (1842477670313271391/1000000000000000000:ℚ) (24355130867694,24386326091442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36732281276503,36952162927133), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37411238308129,37638346274052)⟩,⟨powerIntervalFromScaled (727953145622600849/500000000000000000:ℚ) (17283176697883,17296780254197), powerIntervalFromScaled (1584198773518971391/1000000000000000000:ℚ) (19545508166771,19564352806179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (41884292076510,42160390544263), powerIntervalFromScaled (24994307011/12848736000:ℚ) (42655782506794,42940561622260)⟩,⟨powerIntervalFromScaled (985553685622950849/500000000000000000:ℚ) (26870836542820,26909057383994), powerIntervalFromScaled (2114420308339771391/1000000000000000000:ℚ) (29763260758509,29809977780692)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (8086222589/4282912000:ℚ) (39966328986690,40221135241995), powerIntervalFromScaled (16241908657/8565824000:ℚ) (40341501536461,40600439801207)⟩,⟨powerIntervalFromScaled (352074076605177951/200000000000000000:ℚ) (22790403942269,22817416137404), powerIntervalFromScaled (1842893729315788829/1000000000000000000:ℚ) (24363142335928,24394359358137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37411238308129,37638346274052), powerIntervalFromScaled (756255069539/411159552000:ℚ) (37753242198905,37984011901778)⟩,⟨powerIntervalFromScaled (300972263033957951/200000000000000000:ℚ) (18136149965488,18151682267392), powerIntervalFromScaled (1581250939372888829/1000000000000000000:ℚ) (19492553736199,19511271202702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (42655782506794,42940561622260), powerIntervalFromScaled (50197004459/25697472000:ℚ) (43044387366996,43333563570499)⟩,⟨powerIntervalFromScaled (405863147007257951/200000000000000000:ℚ) (28034442005973,28076029390398), powerIntervalFromScaled (2116206106244988829/1000000000000000000:ℚ) (29799883578970,29846710863106)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16241908657/8565824000:ℚ) (40341501536461,40600439801207), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40718572231280,40981679715452)⟩,⟨powerIntervalFromScaled (889385076822937231/500000000000000000:ℚ) (23138212402233,23166141376820), powerIntervalFromScaled (1861992399802407491/1000000000000000000:ℚ) (24731786325655,24764010482645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (37753242198905,37984011901778), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (759972109945137231/500000000000000000:ℚ) (18401531711375,18417676018922), powerIntervalFromScaled (1596963959900207491/1000000000000000000:ℚ) (19775338894624,19794737874212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (43044387366996,43333563570499), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1024529368349687231/500000000000000000:ℚ) (28432607795986,28475363297497), powerIntervalFromScaled (2136675612627707491/1000000000000000000:ℚ) (30220675027143,30268773844850)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T7Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T7Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (211099578811,214851361151), powerIntervalFromScaled (1663145097/4282912000:ℚ) (1259877341113,1271851350099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (505995851280401391/1000000000000000000:ℚ) (3701984111932,3707270214134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (4253796047/12848736000:ℚ) (888416475522,898291812454)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (739617643/2141456000:ℚ) (974704237354,985121671239)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (1663145097/4282912000:ℚ) (1259877341113,1271851350099), powerIntervalFromScaled (4253796047/8565824000:ℚ) (2159018984719,2174184453675)⟩,⟨powerIntervalFromScaled (153978551557510057/500000000000000000:ℚ) (1794125068737,1798556638028), powerIntervalFromScaled (598830374698697333/1000000000000000000:ℚ) (4733142834699,4738229236989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (888416475522,898291812454), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1651007290215,1664642250655)⟩,⟨powerIntervalFromScaled (179455661708510057/500000000000000000:ℚ) (2243121665591,2247941216763), powerIntervalFromScaled (635976461257797333/1000000000000000000:ℚ) (5167451178461,5172352240228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (974704237354,985121671239), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1832854418566,1847109675806)⟩,⟨powerIntervalFromScaled (170332290450960057/500000000000000000:ℚ) (2078729956735,2083423981253), powerIntervalFromScaled (627347685074597333/1000000000000000000:ℚ) (5065498589450,5070448035472)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/8565824000:ℚ) (2159018984719,2174184453675), powerIntervalFromScaled (9435097947/17131648000:ℚ) (2708161267444,2724363478728)⟩,⟨powerIntervalFromScaled (225241895829308537/500000000000000000:ℚ) (3124758107623,3129981742933), powerIntervalFromScaled (59192947878143311/100000000000000000:ℚ) (4653788604726,4658902838317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1651007290215,1664642250655), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2129481267989,2144574150605)⟩,⟨powerIntervalFromScaled (254231362235458537/500000000000000000:ℚ) (3728340747408,3733626450193), powerIntervalFromScaled (64273064823183311/100000000000000000:ℚ) (5247699066121,5252560010753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1832854418566,1847109675806), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2373367516783,2389005825245)⟩,⟨powerIntervalFromScaled (242009778503458537/500000000000000000:ℚ) (3469801349587,3475079105443), powerIntervalFromScaled (62454593539673311/100000000000000000:ℚ) (5032532425573,5037496889266)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (9435097947/17131648000:ℚ) (2708161267444,2724363478728), powerIntervalFromScaled (1164570691/2015488000:ℚ) (3008226618261,3024772342975)⟩,⟨powerIntervalFromScaled (503508486594995661/1000000000000000000:ℚ) (3675468154205,3680754386339), powerIntervalFromScaled (574649566739233969/1000000000000000000:ℚ) (4456947574030,4462122387067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2129481267989,2144574150605), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2393676621219,2409355004886)⟩,⟨powerIntervalFromScaled (565050220403895661/1000000000000000000:ℚ) (4348760710236,4353963538268), powerIntervalFromScaled (632517566684733969/1000000000000000000:ℚ) (5126506197259,5131427040662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2373367516783,2389005825245), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2672257247088,2688408487128)⟩,⟨powerIntervalFromScaled (537144872179695661/1000000000000000000:ℚ) (4039058704782,4044320023587), powerIntervalFromScaled (608128941805333969/1000000000000000000:ℚ) (4840732887208,4845778511294)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1164570691/2015488000:ℚ) (3008226618261,3024772342975), powerIntervalFromScaled (51813019/85658240:ℚ) (3325498493672,3342258665322)⟩,⟨powerIntervalFromScaled (509449036941204321/1000000000000000000:ℚ) (3738895176284,3744180643999), powerIntervalFromScaled (579732461706302759/1000000000000000000:ℚ) (4514570455772,4519728802745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2393676621219,2409355004886), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627)⟩,⟨powerIntervalFromScaled (574585358610704321/1000000000000000000:ℚ) (4456221160457,4461396174274), powerIntervalFromScaled (641187461410502759/1000000000000000000:ℚ) (5229329888405,5234200172481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2672257247088,2688408487128), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868)⟩,⟨powerIntervalFromScaled (542971651286604321/1000000000000000000:ℚ) (4103130219969,4108382152105), powerIntervalFromScaled (613329398823602759/1000000000000000000:ℚ) (4901235935213,4906257114970)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3325498493672,3342258665322), powerIntervalFromScaled (21652713453/34263296000:ℚ) (3660127271083,3676963808037)⟩,⟨powerIntervalFromScaled (63892472965549271/125000000000000000:ℚ) (3757009494636,3762294459255), powerIntervalFromScaled (145144744496539257/250000000000000000:ℚ) (4524189682067,4529345177091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2674740612398,2690895448627), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2972836562883,2989349168718)⟩,⟨powerIntervalFromScaled (72487655957036771/125000000000000000:ℚ) (4516487908796,4521645689620), powerIntervalFromScaled (161413691528389257/250000000000000000:ℚ) (5282561522271,5287404488275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3328295152644,3345056579306)⟩,⟨powerIntervalFromScaled (68041313324686771/125000000000000000:ℚ) (4118117785224,4123367313503), powerIntervalFromScaled (153519628239764257/250000000000000000:ℚ) (4909970717054,4914988278932)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (21652713453/34263296000:ℚ) (3660127271083,3676963808037), powerIntervalFromScaled (11290109653/17131648000:ℚ) (4012257968748,4029024034427)⟩,⟨powerIntervalFromScaled (254297275076849461/500000000000000000:ℚ) (3729750857289,3735036531148), powerIntervalFromScaled (288602377643115701/500000000000000000:ℚ) (4485885696664,4491052373287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2972836562883,2989349168718), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3288121375671,3304863739216)⟩,⟨powerIntervalFromScaled (290505289837399461/500000000000000000:ℚ) (4529096583033,4534250611926), powerIntervalFromScaled (322966913053115701/500000000000000000:ℚ) (5285892375175,5290733606137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3328295152644,3345056579306), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3685815657514,3702652111897)⟩,⟨powerIntervalFromScaled (270615871203349461/500000000000000000:ℚ) (4083964912765,4089219804274), powerIntervalFromScaled (305193983565065701/500000000000000000:ℚ) (4866985757058,4872020907024)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/17131648000:ℚ) (4012257968748,4029024034427), powerIntervalFromScaled (23507725159/34263296000:ℚ) (4382030654751,4398570900040)⟩,⟨powerIntervalFromScaled (100365815361127449/200000000000000000:ℚ) (3657599139274,3662885304164), powerIntervalFromScaled (35601729721486151/62500000000000000:ℚ) (4400245410859,4405435382946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3288121375671,3304863739216), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3620746073264,3637581136313)⟩,⟨powerIntervalFromScaled (115585610635667449/200000000000000000:ℚ) (4494087907015,4499252228639), powerIntervalFromScaled (40127583428217401/62500000000000000:ℚ) (5239491386690,5244356515778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3685815657514,3702652111897), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4063240123321,4079983988503)⟩,⟨powerIntervalFromScaled (106737553591867449/200000000000000000:ℚ) (4001194440818,4006460622329), powerIntervalFromScaled (37641994166698651/62500000000000000:ℚ) (4772874769704,4777946517634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (23507725159/34263296000:ℚ) (4382030654751,4398570900040), powerIntervalFromScaled (6108807753/8565824000:ℚ) (4769580809480,4785731599218)⟩,⟨powerIntervalFromScaled (122715292005621751/250000000000000000:ℚ) (3541576289729,3546858940913), powerIntervalFromScaled (17433376564681779/31250000000000000:ℚ) (4268364807020,4273585956262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3620746073264,3637581136313), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3970856268612,3987638189031)⟩,⟨powerIntervalFromScaled (142667627260296751/250000000000000000:ℚ) (4412001251081,4417188166046), powerIntervalFromScaled (9906195440914327/15625000000000000:ℚ) (5144000767172,5148913215682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4063240123321,4079983988503), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4460737655958,4477211030686)⟩,⟨powerIntervalFromScaled (130428306218921751/250000000000000000:ℚ) (3870913141446,3876192093137), powerIntervalFromScaled (18429596975400529/31250000000000000:ℚ) (4628781169415,4633903772736)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (6108807753/8565824000:ℚ) (4769580809480,4785731599218), powerIntervalFromScaled (5072547373/6852659200:ℚ) (5175039648478,5190629273648)⟩,⟨powerIntervalFromScaled (95142175973838207/200000000000000000:ℚ) (3383259614216,3388528628118), powerIntervalFromScaled (541948862520257037/1000000000000000000:ℚ) (4091860659343,4097114347252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3970856268612,3987638189031), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4338592579967,4355166976041)⟩,⟨powerIntervalFromScaled (111851421925978207/200000000000000000:ℚ) (4283876863360,4289094645602), powerIntervalFromScaled (621821316607057037/1000000000000000000:ℚ) (5000538799897,5005517541877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4460737655958,4477211030686), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4878471495575,4894486484166)⟩,⟨powerIntervalFromScaled (101065031763478207/200000000000000000:ℚ) (3694828454112,3700114618327), powerIntervalFromScaled (572833177872457037/1000000000000000000:ℚ) (4436412382601,4441592805924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/6852659200:ℚ) (5175039648478,5190629273648), powerIntervalFromScaled (13145121359/17131648000:ℚ) (5598534411329,5613383288335)⟩,⟨powerIntervalFromScaled (456400760645933409/1000000000000000000:ℚ) (3184807752398,3190044578477), powerIntervalFromScaled (521896083958716351/1000000000000000000:ℚ) (3872892405118,3878171209371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4338592579967,4355166976041), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4724090998320,4740295176992)⟩,⟨powerIntervalFromScaled (543709571780233409/1000000000000000000:ℚ) (4111267020339,4116517657147), powerIntervalFromScaled (605540790809816351/1000000000000000000:ℚ) (4810710085256,4815767436998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4878471495575,4894486484166), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5316599452766,5331958435650)⟩,⟨powerIntervalFromScaled (484543245914433409/1000000000000000000:ℚ) (3475278989020,3480557193068), powerIntervalFromScaled (551552899249016351/1000000000000000000:ℚ) (4198065179836,4203300569241)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (13145121359/17131648000:ℚ) (5598534411329,5613383288335), powerIntervalFromScaled (3518156803/4282912000:ℚ) (6500122319282,6512920378170)⟩,⟨powerIntervalFromScaled (193537535010970491/500000000000000000:ℚ) (2504438842583,2509422754140), powerIntervalFromScaled (513676597205185881/1000000000000000000:ℚ) (3784239981876,3789523954448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4724090998320,4740295176992), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5548896911744,5563840386803)⟩,⟨powerIntervalFromScaled (240991534579320491/500000000000000000:ℚ) (3448526106512,3453802003624), powerIntervalFromScaled (601120938506085881/1000000000000000000:ℚ) (4759575404686,4764652110889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5316599452766,5331958435650), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325)⟩,⟨powerIntervalFromScaled (205780525553220491/500000000000000000:ℚ) (2738856339444,2743954184434), powerIntervalFromScaled (541870093061485881/1000000000000000000:ℚ) (4090993145254,4096246966474)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/4282912000:ℚ) (6500122319282,6512920378170), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (238838884036012769/500000000000000000:ℚ) (3403684229563,3408955590263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5548896911744,5563840386803), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (286400154412912769/500000000000000000:ℚ) (4436041056255,4441221579773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6254644099793,6268060567325), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (251112795010462769/500000000000000000:ℚ) (3661815592277,3667101784311)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (5373168509/4282912000:ℚ) (16394986183320,16432209683294)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2577654841647/5000000000000:ℚ) (3804184124781,3809467192147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14807682615032,14834371405557)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3557471405557/10000000000000:ℚ) (2214333272810,2219132129405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16805508080725,16845574584569)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5568674584569/10000000000000:ℚ) (4257201862335,4262425384514)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (5373168509/4282912000:ℚ) (16394986183320,16432209683294), powerIntervalFromScaled (11673842871/8565824000:ℚ) (19637646532031,19698533058675)⟩,⟨powerIntervalFromScaled (75778485113198207/200000000000000000:ℚ) (2427585886017,2432525719956), powerIntervalFromScaled (788003344205585881/1000000000000000000:ℚ) (7064214343602,7067740567695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14807682615032,14834371405557), powerIntervalFromScaled (15788353/12092928:ℚ) (17883630429217,17931381068964)⟩,⟨powerIntervalFromScaled (44032413747438207/200000000000000000:ℚ) (1099634178873,1103125480638), powerIntervalFromScaled (611288145234485881/1000000000000000000:ℚ) (4877459454372,4882490368860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16805508080725,16845574584569), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20318351341022,20384534491689)⟩,⟨powerIntervalFromScaled (83988923061298207/200000000000000000:ℚ) (2820618293696,2825748964890), powerIntervalFromScaled (856603487506985881/1000000000000000000:ℚ) (7978934531304,7981521730914)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (11673842871/8565824000:ℚ) (19637646532031,19698533058675), powerIntervalFromScaled (4855038319/3426329600:ℚ) (21378266270493,21452905378048)⟩,⟨powerIntervalFromScaled (130014164002547449/200000000000000000:ℚ) (5335348781419,5340163897143), powerIntervalFromScaled (13843463333589327/15625000000000000:ℚ) (8381227548700,8383353039835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17883630429217,17931381068964), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19539962849563,19600098153253)⟩,⟨powerIntervalFromScaled (94933841946267449/200000000000000000:ℚ) (3372458344143,3377726045460), powerIntervalFromScaled (21896904089694279/31250000000000000:ℚ) (5952181041915,5956617021787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20318351341022,20384534491689), powerIntervalFromScaled (37056471731/25697472000:ℚ) (22210717550010,22292168954043)⟩,⟨powerIntervalFromScaled (143628260182367449/200000000000000000:ℚ) (6169516705039,6173796725034), powerIntervalFromScaled (30309625342163029/31250000000000000:ℚ) (9564089709658,9564701814283)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (4855038319/3426329600:ℚ) (21378266270493,21452905378048), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273)⟩,⟨powerIntervalFromScaled (95160348947174271/125000000000000000:ℚ) (6717525466732,6721364290260), powerIntervalFromScaled (508363442410915701/500000000000000000:ℚ) (10244574987198,10244930953444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19539962849563,19600098153253), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388)⟩,⟨powerIntervalFromScaled (72181556185549271/125000000000000000:ℚ) (4488694022548,4493859895273), powerIntervalFromScaled (411408458716665701/500000000000000000:ℚ) (7524046569779,7527120699572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (22210717550010,22292168954043), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24194615525686,24292874290241)⟩,⟨powerIntervalFromScaled (105565989941136771/125000000000000000:ℚ) (7815391068089,7818157728157), powerIntervalFromScaled (558562455709315701/500000000000000000:ℚ) (11750761177373,11753487593947)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23199166712130,23288894024273), powerIntervalFromScaled (3019582397/2015488000:ℚ) (24139892771208,24237677541932)⟩,⟨powerIntervalFromScaled (908211574686404321/1000000000000000000:ℚ) (8689739794212,8691492369306), powerIntervalFromScaled (1048942877725602759/1000000000000000000:ℚ) (10720809124024,10721882176490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21275982051779,21349794350388), powerIntervalFromScaled (29622717659/20557977600:ℚ) (22174050555163,22255198819584)⟩,⟨powerIntervalFromScaled (715893108651304321/1000000000000000000:ℚ) (6141363153123,6145664003811), powerIntervalFromScaled (850695005490802759/1000000000000000000:ℚ) (7898780910390,7901456671602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24194615525686,24292874290241), powerIntervalFromScaled (4621328501/3023232000:ℚ) (25221092550666,25328347119231)⟩,⟨powerIntervalFromScaled (1007756456042004321/1000000000000000000:ℚ) (10113181965569,10113345637873), powerIntervalFromScaled (1158009835455502759/1000000000000000000:ℚ) (12382393426417,12386198905471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (3019582397/2015488000:ℚ) (24139892771208,24237677541932), powerIntervalFromScaled (26130203301/17131648000:ℚ) (25100891633216,25207082640964)⟩,⟨powerIntervalFromScaled (964594998013295661/1000000000000000000:ℚ) (9487762731662,9488479119513), powerIntervalFromScaled (1110793957580033969/1000000000000000000:ℚ) (11653884973679,11656450151419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (22174050555163,22255198819584), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23092250166093,23181072759298)⟩,⟨powerIntervalFromScaled (768010776408795661/1000000000000000000:ℚ) (6804300934604,6808063873121), powerIntervalFromScaled (908192969413433969/1000000000000000000:ℚ) (8689480122661,8691233018320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (25221092550666,25328347119231), powerIntervalFromScaled (13340966367/8565824000:ℚ) (26270694292077,26387347235941)⟩,⟨powerIntervalFromScaled (1072714975959095661/1000000000000000000:ℚ) (11076540389145,11078169040007), powerIntervalFromScaled (1228820417077733969/1000000000000000000:ℚ) (13500526642768,13506354734095)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (26130203301/17131648000:ℚ) (25100891633216,25207082640964), powerIntervalFromScaled (10637582491/6852659200:ℚ) (26082228751530,26197179605939)⟩,⟨powerIntervalFromScaled (1020451625538556299/1000000000000000000:ℚ) (10299288564058,10299725321219), powerIntervalFromScaled (117216933784723311/100000000000000000:ℚ) (12603547506398,12607741893692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23092250166093,23181072759298), powerIntervalFromScaled (153678623413/102789888000:ℚ) (24030648443636,24127488687202)⟩,⟨powerIntervalFromScaled (819587478826256299/1000000000000000000:ℚ) (7481008328316,7484126521408), powerIntervalFromScaled (96520024597353311/100000000000000000:ℚ) (9496448040382,9497152606023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (26270694292077,26387347235941), powerIntervalFromScaled (81529011887/51394944000:ℚ) (27343498736742,27469958400656)⟩,⟨powerIntervalFromScaled (1137431891424656299/1000000000000000000:ℚ) (12063188483978,12066442688707), powerIntervalFromScaled (129944721731893311/100000000000000000:ℚ) (14645467165338,14653504681492)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (10637582491/6852659200:ℚ) (26082228751530,26197179605939), powerIntervalFromScaled (107303330763/68526592000:ℚ) (26580544351535,26700009226863)⟩,⟨powerIntervalFromScaled (219499615661884699/200000000000000000:ℚ) (11451252153616,11453483835294), powerIntervalFromScaled (118224529684695211/100000000000000000:ℚ) (12761667059231,12766142939068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (24030648443636,24127488687202), powerIntervalFromScaled (62027952877/41115955200:ℚ) (24507442916398,24608422263503)⟩,⟨powerIntervalFromScaled (178468009504004699/200000000000000000:ℚ) (8469112461608,8471133354650), powerIntervalFromScaled (97308660051095211/100000000000000000:ℚ) (9609845314161,9610394485095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (27343498736742,27469958400656), powerIntervalFromScaled (54847079153/34263296000:ℚ) (27888626020986,28020143958727)⟩,⟨powerIntervalFromScaled (244725015366124699/200000000000000000:ℚ) (13417464502649,13423137612203), powerIntervalFromScaled (131425877003335211/100000000000000000:ℚ) (14889258435172,14897783412251)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (107303330763/68526592000:ℚ) (26580544351535,26700009226863), powerIntervalFromScaled (13528854577/8565824000:ℚ) (27083968633709,27208037718094)⟩,⟨powerIntervalFromScaled (562797287342458537/500000000000000000:ℚ) (11880756297661,11883700881414), powerIntervalFromScaled (605985768711867029/500000000000000000:ℚ) (13231735590177,13237064843829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (24507442916398,24608422263503), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24989311932811,25094518045674)⟩,⟨powerIntervalFromScaled (459142215585608537/500000000000000000:ℚ) (8830683005510,8832259952747), powerIntervalFromScaled (500309785090867029/500000000000000000:ℚ) (10009026065856,10009039051025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54847079153/34263296000:ℚ) (27888626020986,28020143958727), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28439582695272,28576263125668)⟩,⟨powerIntervalFromScaled (628201370815008537/500000000000000000:ℚ) (13944187121767,13950855378056), powerIntervalFromScaled (674397039090567029/500000000000000000:ℚ) (15462565916291,15472259726011)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (13528854577/8565824000:ℚ) (27083968633709,27208037718094), powerIntervalFromScaled (109158342469/68526592000:ℚ) (27592509518606,27721273588175)⟩,⟨powerIntervalFromScaled (1153551175537561121/1000000000000000000:ℚ) (12313009150291,12316693782176), powerIntervalFromScaled (1241565467627497333/1000000000000000000:ℚ) (13704971264295,13711183946234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24989311932811,25094518045674), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25476263658002,25585784801736)⟩,⟨powerIntervalFromScaled (944085505447761121/1000000000000000000:ℚ) (9194934444602,9196042682588), powerIntervalFromScaled (1028016588983597333/1000000000000000000:ℚ) (10410692790069,10411295339907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28439582695272,28576263125668), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28996378183489,29138326027211)⟩,⟨powerIntervalFromScaled (1289112581693861121/1000000000000000000:ℚ) (14476112999837,14483815328206), powerIntervalFromScaled (1383270711531097333/1000000000000000000:ℚ) (16041625022536,16052530486546)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (109158342469/68526592000:ℚ) (27592509518606,27721273588175), powerIntervalFromScaled (55042924161/34263296000:ℚ) (28106174871310,28239725286792)⟩,⟨powerIntervalFromScaled (1181365773812759881/1000000000000000000:ℚ) (12747840318478,12752291470129), powerIntervalFromScaled (635512391586437959/500000000000000000:ℚ) (14181198348971,14188323812610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25476263658002,25585784801736), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25968306197775,26082231236786)⟩,⟨powerIntervalFromScaled (969741187752359881/1000000000000000000:ℚ) (9561690197101,9562305593442), powerIntervalFromScaled (527637689086137959/500000000000000000:ℚ) (10815214136521,10816433001019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28996378183489,29138326027211), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29559021840735,29706342716077)⟩,⟨powerIntervalFromScaled (1321752640301059881/1000000000000000000:ℚ) (15013083723233,15021858497655), powerIntervalFromScaled (708843263050687959/500000000000000000:ℚ) (16626273501774,16638432877243)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (55042924161/34263296000:ℚ) (28106174871310,28239725286792), powerIntervalFromScaled (4440534167/2741063680:ℚ) (28624972502297,28763401205673)⟩,⟨powerIntervalFromScaled (1209036314333373317/1000000000000000000:ℚ) (13185083428971,13190326899588), powerIntervalFromScaled (1300347237131260869/1000000000000000000:ℚ) (14660245036834,14668311935853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25968306197775,26082231236786), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26465447599560,26583865993989)⟩,⟨powerIntervalFromScaled (995249446979873317/1000000000000000000:ℚ) (9930778511456,9930877563320), powerIntervalFromScaled (1082393715962860869/1000000000000000000:ℚ) (11222414238025,11224275509531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29559021840735,29706342716077), powerIntervalFromScaled (170474092199/102789888000:ℚ) (30127522954431,30280323173138)⟩,⟨powerIntervalFromScaled (1354321011275873317/1000000000000000000:ℚ) (15554944755356,15564829798365), powerIntervalFromScaled (1452039433877760869/1000000000000000000:ℚ) (17216352875993,17229807854871)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (4440534167/2741063680:ℚ) (28624972502297,28763401205673), powerIntervalFromScaled (27985215007/17131648000:ℚ) (29148910168264,29292309679469)⟩,⟨powerIntervalFromScaled (1236560791420674001/1000000000000000000:ℚ) (13624575920450,13630636838991), powerIntervalFromScaled (664765318627973523/500000000000000000:ℚ) (15141943248810,15150979538696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26465447599560,26583865993989), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26967695853339,27090697655562)⟩,⟨powerIntervalFromScaled (1020608301146974001/1000000000000000000:ℚ) (10301592009793,10302032177455), powerIntervalFromScaled (554684717432623523/500000000000000000:ℚ) (11632121613050,11634650727503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (30127522954431,30280323173138), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30701890745388,30860277308563)⟩,⟨powerIntervalFromScaled (1386815836634074001/1000000000000000000:ℚ) (16101545220281,16112577803095), powerIntervalFromScaled (743163700082673523/500000000000000000:ℚ) (17811708236641,17826499945133)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668)⟩ ![
    ⟨⟨powerIntervalFromScaled (27985215007/17131648000:ℚ) (29148910168264,29292309679469), powerIntervalFromScaled (224809225909/137053184000:ℚ) (29412808923830,29558728713644)⟩,⟨powerIntervalFromScaled (319132206098514327/250000000000000000:ℚ) (14270738121503,14278037802671), powerIntervalFromScaled (332949954048280251/250000000000000000:ℚ) (15179602156813,15188715172978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26967695853339,27090697655562), powerIntervalFromScaled (650887221919/411159552000:ℚ) (27220737531110,27346064990998)⟩,⟨powerIntervalFromScaled (264601848225389327/250000000000000000:ℚ) (10862002053319,10863293623986), powerIntervalFromScaled (277633360982130251/250000000000000000:ℚ) (11649903984319,11652462560925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30701890745388,30860277308563), powerIntervalFromScaled (345397825453/205579776000:ℚ) (30991277508391,31152497583527)⟩,⟨powerIntervalFromScaled (357956720526614327/250000000000000000:ℚ) (16868380702662,16881068067578), powerIntervalFromScaled (372794175795355251/250000000000000000:ℚ) (17896419306883,17911403567409)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (224809225909/137053184000:ℚ) (29412808923830,29558728713644), powerIntervalFromScaled (112868365881/68526592000:ℚ) (29677995572948,29826458986616)⟩,⟨powerIntervalFromScaled (1290327122228284909/1000000000000000000:ℚ) (14495983696400,14503725205908), powerIntervalFromScaled (673068045016424281/500000000000000000:ℚ) (15418200964782,15427803217068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (650887221919/411159552000:ℚ) (27220737531110,27346064990998), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27475058892549,27602734743721)⟩,⟨powerIntervalFromScaled (1071119982956284909/1000000000000000000:ℚ) (11052558817153,11054149489187), powerIntervalFromScaled (561881832871674281/500000000000000000:ℚ) (11852616948563,11855514132314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345397825453/205579776000:ℚ) (30991277508391,31152497583527), powerIntervalFromScaled (57813506523/34263296000:ℚ) (31282134368866,31446214962918)⟩,⟨powerIntervalFromScaled (1448173980684384909/1000000000000000000:ℚ) (17149634484472,17162941493245), powerIntervalFromScaled (754055843831524281/500000000000000000:ℚ) (18193237639728,18208901123694)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278)⟩ ![
    ⟨⟨powerIntervalFromScaled (112868365881/68526592000:ℚ) (29677995572948,29826458986616), powerIntervalFromScaled (45332847523/27410636800:ℚ) (29944471070441,30095501524542)⟩,⟨powerIntervalFromScaled (652044015716439109/500000000000000000:ℚ) (14721717028883,14729906382848), powerIntervalFromScaled (340109045769136213/250000000000000000:ℚ) (15657356367403,15667454336334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27475058892549,27602734743721), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27730660920644,27860707969785)⟩,⟨powerIntervalFromScaled (541897181696489109/500000000000000000:ℚ) (11243573703330,11245468944843), powerIntervalFromScaled (284239206900211213/250000000000000000:ℚ) (12055850211680,12059091884894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (31282134368866,31446214962918), powerIntervalFromScaled (348364252823/205579776000:ℚ) (31574462461148,31741430666107)⟩,⟨powerIntervalFromScaled (732250955512339109/500000000000000000:ℚ) (17432009375765,17445945185777), powerIntervalFromScaled (381257274308261213/250000000000000000:ℚ) (18491271441687,18507623953060)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (45332847523/27410636800:ℚ) (29944471070441,30095501524542), powerIntervalFromScaled (56897935867/34263296000:ℚ) (30212236367919,30365857350172)⟩,⟨powerIntervalFromScaled (329452829158079767/250000000000000000:ℚ) (14947919013912,14956562144940), powerIntervalFromScaled (687349920911018197/500000000000000000:ℚ) (15897048709224,15907648789437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27730660920644,27860707969785), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27987544594959,28119985721611)⟩,⟨powerIntervalFromScaled (274107575413154767/250000000000000000:ℚ) (11435027340492,11437232541251), powerIntervalFromScaled (575056339482968197/500000000000000000:ℚ) (12259583885657,12263175849940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348364252823/205579776000:ℚ) (31574462461148,31741430666107), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31868262915598,32038145908255)⟩,⟨powerIntervalFromScaled (370202613925754767/250000000000000000:ℚ) (17715487688770,17730061388171), powerIntervalFromScaled (770964348815168197/500000000000000000:ℚ) (18790502620739,18807553893167)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607)⟩ ![
    ⟨⟨powerIntervalFromScaled (56897935867/34263296000:ℚ) (30212236367919,30365857350172), powerIntervalFromScaled (228519249321/137053184000:ℚ) (30481292413806,30637527482870)⟩,⟨powerIntervalFromScaled (1331496745098433217/1000000000000000000:ℚ) (15174570743912,15183673501275), powerIntervalFromScaled (1388926815616642107/1000000000000000000:ℚ) (16137258530265,16148367030647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27987544594959,28119985721611), powerIntervalFromScaled (132403458431/82231910400:ℚ) (28245710891658,28380569048010)⟩,⟨powerIntervalFromScaled (1109027567802433217/1000000000000000000:ℚ) (11626900585216,11629421056810), powerIntervalFromScaled (1163230972130642107/1000000000000000000:ℚ) (12463798307091,12467746283470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31868262915598,32038145908255), powerIntervalFromScaled (117110226731/68526592000:ℚ) (32163536858639,32336361900334)⟩,⟨powerIntervalFromScaled (1497099399866333217/1000000000000000000:ℚ) (18000051922171,18015272529917), powerIntervalFromScaled (1558810257363042107/1000000000000000000:ℚ) (19090913268970,19108672965795)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (228519249321/137053184000:ℚ) (30481292413806,30637527482870), powerIntervalFromScaled (114723377587/68526592000:ℚ) (30751640153361,30910512938641)⟩,⟨powerIntervalFromScaled (672572043346886927/500000000000000000:ℚ) (15401653504350,15411221654161), powerIntervalFromScaled (1403116856596497131/1000000000000000000:ℚ) (16377966561699,16389589705539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (28245710891658,28380569048010), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28505160783534,28642458994215)⟩,⟨powerIntervalFromScaled (560792967239486927/500000000000000000:ℚ) (11819174516176,11822015492177), powerIntervalFromScaled (1176311462153897131/1000000000000000000:ℚ) (12668474031553,12672783660619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (32163536858639,32336361900334), powerIntervalFromScaled (176406946939/102789888000:ℚ) (32460285412785,32636079849169)⟩,⟨powerIntervalFromScaled (756684265588536927/500000000000000000:ℚ) (18285684756509,18301561222412), powerIntervalFromScaled (1575673547649297131/1000000000000000000:ℚ) (19392485658124,19410963372395)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (114723377587/68526592000:ℚ) (30751640153361,30910512938641), powerIntervalFromScaled (230374261027/137053184000:ℚ) (31023280528701,31184814730157)⟩,⟨powerIntervalFromScaled (339688278454362467/250000000000000000:ℚ) (15629148769473,15639187994869), powerIntervalFromScaled (1417269719627806491/1000000000000000000:ℚ) (16619153721711,16631297646845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28505160783534,28642458994215), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28765895240030,28905656601907)⟩,⟨powerIntervalFromScaled (283526294208687467/250000000000000000:ℚ) (12011830428572,12014997064712), powerIntervalFromScaled (1189353906802806491/1000000000000000000:ℚ) (12873591828191,12878268670234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (32460285412785,32636079849169), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32758509696672,32937300957461)⟩,⟨powerIntervalFromScaled (382404409939962467/250000000000000000:ℚ) (18572369049785,18588910254561), powerIntervalFromScaled (1592518342358206491/1000000000000000000:ℚ) (19695202235289,19714407489776)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (230374261027/137053184000:ℚ) (31023280528701,31184814730157), powerIntervalFromScaled (1445636043/856582400:ℚ) (31296214478827,31460433866777)⟩,⟨powerIntervalFromScaled (686161800676310057/500000000000000000:ℚ) (15857038198224,15867554099549), powerIntervalFromScaled (1431385162249528603/1000000000000000000:ℚ) (16860801111489,16873471870457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28765895240030,28905656601907), powerIntervalFromScaled (20948901401/12848736000:ℚ) (29027915227271,29170162909239)⟩,⟨powerIntervalFromScaled (573292536242760057/500000000000000000:ℚ) (12204849828783,12208347203132), powerIntervalFromScaled (1202358066495728603/1000000000000000000:ℚ) (13079132674540,13084182209708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32758509696672,32937300957461), powerIntervalFromScaled (3706045013/2141456000:ℚ) (33058210825084,33240026423825)⟩,⟨powerIntervalFromScaled (772923259074860057/500000000000000000:ℚ) (18860087833217,18877302588540), powerIntervalFromScaled (1609344417954328603/1000000000000000000:ℚ) (19999045618767,20018987865985)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (1445636043/856582400:ℚ) (31296214478827,31460433866777), powerIntervalFromScaled (232229272733/137053184000:ℚ) (31570442939645,31737371354574)⟩,⟨powerIntervalFromScaled (1385855326615189831/1000000000000000000:ℚ) (16085303630285,16096301725285), powerIntervalFromScaled (1445462944618901391/1000000000000000000:ℚ) (17102890011392,17116093571595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (29027915227271,29170162909239), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29291221708082,29435978950868)⟩,⟨powerIntervalFromScaled (1159025401459589831/1000000000000000000:ℚ) (12398214429247,12402047542397), powerIntervalFromScaled (1215323704248301391/1000000000000000000:ℚ) (13285077751583,13290505380027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (33058210825084,33240026423825), powerIntervalFromScaled (357263534933/205579776000:ℚ) (33359389908985,33544257442819)⟩,⟨powerIntervalFromScaled (1562054961240889831/1000000000000000000:ℚ) (19148824307145,19166721355705), powerIntervalFromScaled (1626151553443401391/1000000000000000000:ℚ) (20303998594105,20324687216338)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (232229272733/137053184000:ℚ) (31570442939645,31737371354574), powerIntervalFromScaled (116578389293/68526592000:ℚ) (31845966843987,32015628196360)⟩,⟨powerIntervalFromScaled (1399348069304375209/1000000000000000000:ℚ) (16313927082283,16325412806293), powerIntervalFromScaled (36487570736430487/25000000000000000:ℚ) (17345401877223,17359144121090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29291221708082,29435978950868), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29555815642019,29703105757977)⟩,⟨powerIntervalFromScaled (1171425946148075209/1000000000000000000:ℚ) (12591906143542,12596079918788), powerIntervalFromScaled (30706264640472987/25000000000000000:ℚ) (13491408438957,13497219480996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (33359389908985,33544257442819), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33662048055549,33849995204972)⟩,⟨powerIntervalFromScaled (1578242766238375209/1000000000000000000:ℚ) (19438561837106,19457149852666), powerIntervalFromScaled (41073488257960487/25000000000000000:ℚ) (20610044110230,20631488419558)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (116578389293/68526592000:ℚ) (31845966843987,32015628196360), powerIntervalFromScaled (234084284439/137053184000:ℚ) (32122787121637,32295205391708)⟩,⟨powerIntervalFromScaled (2759378147372307/1953125000000000:ℚ) (16542890744130,16554869450271), powerIntervalFromScaled (147350458199858169/100000000000000000:ℚ) (17588318336671,17602605061820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29555815642019,29703105757977), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29821697985391,29971544358300)⟩,⟨powerIntervalFromScaled (578020747684483/488281250000000:ℚ) (12785907081680,12790426365216), powerIntervalFromScaled (124113847865778169/100000000000000000:ℚ) (13698106310395,13704306006678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33662048055549,33849995204972), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33966186368187,34157240896818)⟩,⟨powerIntervalFromScaled (24912652072044081/15625000000000000:ℚ) (19729283950049,19748571537511), powerIntervalFromScaled (165970813250958169/100000000000000000:ℚ) (20917165275776,20939374514109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (234084284439/137053184000:ℚ) (32122787121637,32295205391708), powerIntervalFromScaled (58752947573/34263296000:ℚ) (32400904699349,32576103936973)⟩,⟨powerIntervalFromScaled (713107868694517077/500000000000000000:ℚ) (16772176975487,16784653934865), powerIntervalFromScaled (371866992484691017/250000000000000000:ℚ) (17831621185842,17846458105253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29821697985391,29971544358300), powerIntervalFromScaled (170373728767/102789888000:ℚ) (30088869691282,30241295776154)⟩,⟨powerIntervalFromScaled (598053411882217077/500000000000000000:ℚ) (12980199545571,12985069106685), powerIntervalFromScaled (313496788464216017/250000000000000000:ℚ) (13905153129333,13911746641005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33966186368187,34157240896818), powerIntervalFromScaled (90428293997/51394944000:ℚ) (34271805946574,34465995700922)⟩,⟨powerIntervalFromScaled (805277831022017077/500000000000000000:ℚ) (20020974330680,20040970026146), powerIntervalFromScaled (419114286583416017/250000000000000000:ℚ) (21225345355500,21248328694613)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (58752947573/34263296000:ℚ) (32400904699349,32576103936973), powerIntervalFromScaled (47187859229/27410636800:ℚ) (32680320500872,32858324825321)⟩,⟨powerIntervalFromScaled (179948779209241471/125000000000000000:ℚ) (17001768302359,17014748704270), powerIntervalFromScaled (1501392763387035531/1000000000000000000:ℚ) (18075292385946,18090685128134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (30088869691282,30241295776154), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30357331709580,30512361032456)⟩,⟨powerIntervalFromScaled (151048341608403971/125000000000000000:ℚ) (13174766024678,13179990555946), powerIntervalFromScaled (1266796384100535531/1000000000000000000:ℚ) (14112530844672,14119523253548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (34271805946574,34465995700922), powerIntervalFromScaled (363196389673/205579776000:ℚ) (34578907886680,34776260795914)⟩,⟨powerIntervalFromScaled (203335044799553971/125000000000000000:ℚ) (20313616817933,20334329088779), powerIntervalFromScaled (1693186360446335531/1000000000000000000:ℚ) (21534567766855,21558334308427)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (47187859229/27410636800:ℚ) (32680320500872,32858324825321), powerIntervalFromScaled (6966670647/4030976000:ℚ) (32961035446971,33141869046744)⟩,⟨powerIntervalFromScaled (363231222268776909/250000000000000000:ℚ) (17231647413812,17245136365941), powerIntervalFromScaled (1515278734817926737/1000000000000000000:ℚ) (18319314060069,18335268169262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30357331709580,30512361032456), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30627084986996,30784741144754)⟩,⟨powerIntervalFromScaled (305156502486476909/250000000000000000:ℚ) (13369589191840,13375173309333), powerIntervalFromScaled (1279565944618926737/1000000000000000000:ℚ) (14320221586728,14327617895469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (34578907886680,34776260795914), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34887493280796,35088037356513)⟩,⟨powerIntervalFromScaled (410695906913976909/250000000000000000:ℚ) (20607195401587,20628632646530), powerIntervalFromScaled (1709895565794826737/1000000000000000000:ℚ) (21844816076658,21869374852311)⟩⟩])

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (205/256:ℚ) (6147456038084,6161128868016)⟩ ![
    ⟨⟨powerIntervalFromScaled (6966670647/4030976000:ℚ) (32961035446971,33141869046744), powerIntervalFromScaled (474661109849/274106368000:ℚ) (33101880386164,33284137715871)⟩,⟨powerIntervalFromScaled (92101825211237731/62500000000000000:ℚ) (17590485144226,17604776747989), powerIntervalFromScaled (1514865671804290491/1000000000000000000:ℚ) (18312040407955,18327977716202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30627084986996,30784741144754), powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30762446142859,30921424588970)⟩,⟨powerIntervalFromScaled (77514634836393981/62500000000000000:ℚ) (13683570563656,13689742780673), powerIntervalFromScaled (1278594359114190491/1000000000000000000:ℚ) (14304385810545,14311751169533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34887493280796,35088037356513), powerIntervalFromScaled (730842420401/411159552000:ℚ) (35042342613449,35244492802454)⟩,⟨powerIntervalFromScaled (104142186672643981/62500000000000000:ℚ) (21037826272903,21060337818628), powerIntervalFromScaled (1710901180462590491/1000000000000000000:ℚ) (21863532173243,21888138945430)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6147456038084,6161128868016), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (474661109849/274106368000:ℚ) (33101880386164,33284137715871), powerIntervalFromScaled (237794307851/137053184000:ℚ) (33243050455446,33426737588090)⟩,⟨powerIntervalFromScaled (740151994217118249/500000000000000000:ℚ) (17706662628581,17721216370489), powerIntervalFromScaled (380435322212576351/250000000000000000:ℚ) (18433231387625,18449449169227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30762446142859,30921424588970), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30898130467092,31058437127250)⟩,⟨powerIntervalFromScaled (623180282051868249/500000000000000000:ℚ) (13782138853481,13788497844874), powerIntervalFromScaled (321227810691576351/250000000000000000:ℚ) (14407442226207,14415009452122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (730842420401/411159552000:ℚ) (35042342613449,35244492802454), powerIntervalFromScaled (366162817043/205579776000:ℚ) (35197563217560,35401326553561)⟩,⟨powerIntervalFromScaled (837175105581368249/500000000000000000:ℚ) (21186500331950,21209385741118), powerIntervalFromScaled (429800046349351351/250000000000000000:ℚ) (22018181582782,22043185828100)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (207/256:ℚ) (6279564599801,6292920260660)⟩ ![
    ⟨⟨powerIntervalFromScaled (237794307851/137053184000:ℚ) (33243050455446,33426737588090), powerIntervalFromScaled (95303224311/54821273600:ℚ) (33384545769082,33569668786268)⟩,⟨powerIntervalFromScaled (74348436033511623/50000000000000000:ℚ) (17822904047685,17837721171515), powerIntervalFromScaled (38215176209984373/25000000000000000:ℚ) (18554498370992,18570997951345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30898130467092,31058437127250), powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31034138077151,31195778885852)⟩,⟨powerIntervalFromScaled (62623836091741623/50000000000000000:ℚ) (13880763176128,13887310064573), powerIntervalFromScaled (32280451458944373/25000000000000000:ℚ) (14510565439887,14518335726720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (35197563217560,35401326553561), powerIntervalFromScaled (244602949257/137053184000:ℚ) (35353155228643,35558538755588)⟩,⟨powerIntervalFromScaled (84120999844081623/50000000000000000:ℚ) (21335401705198,21358663056914), powerIntervalFromScaled (43187351133284373/25000000000000000:ℚ) (22173076058433,22198479976445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6279564599801,6292920260660), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (95303224311/54821273600:ℚ) (33384545769082,33569668786268), powerIntervalFromScaled (29840226713/17131648000:ℚ) (33526366441155,33712931433079)⟩,⟨powerIntervalFromScaled (93351460899660683/62500000000000000:ℚ) (17939207291073,17954289030435), powerIntervalFromScaled (1535462922952941031/1000000000000000000:ℚ) (18675839187461,18692621881536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31034138077151,31195778885852), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31170469090298,31333449990825)⟩,⟨powerIntervalFromScaled (78661412825091933/62500000000000000:ℚ) (13979441426418,13986177325063), powerIntervalFromScaled (1297514778727541031/1000000000000000000:ℚ) (14613753288363,14621727820325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (244602949257/137053184000:ℚ) (35353155228643,35558538755588), powerIntervalFromScaled (45955753841/25697472000:ℚ) (35509118781986,35716129554048)⟩,⟨powerIntervalFromScaled (105655270021916933/62500000000000000:ℚ) (21484528441284,21508167806068), powerIntervalFromScaled (1735782735049841031/1000000000000000000:ℚ) (22328213604107,22354019385672)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (209/256:ℚ) (6413200866128,6426222810109)⟩ ![
    ⟨⟨powerIntervalFromScaled (29840226713/17131648000:ℚ) (33526366441155,33712931433079), powerIntervalFromScaled (478371133261/274106368000:ℚ) (33668512585567,33856525651005)⟩,⟨powerIntervalFromScaled (1500267924042318179/1000000000000000000:ℚ) (18055570257747,18070917836101), powerIntervalFromScaled (771154442574489859/500000000000000000:ℚ) (18797251675861,18814318788218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31170469090298,31333449990825), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31307123623603,31471450568015)⟩,⟨powerIntervalFromScaled (1264678188956618179/1000000000000000000:ℚ) (14078171509717,14085097522192), powerIntervalFromScaled (651900688424989859/500000000000000000:ℚ) (14717003618897,14725183570427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (35509118781986,35716129554048), powerIntervalFromScaled (736775275141/411159552000:ℚ) (35665454012655,35874099094219)⟩,⟨powerIntervalFromScaled (1698543158125418179/1000000000000000000:ℚ) (21633878597521,21657898037315), powerIntervalFromScaled (872033114735189859/500000000000000000:ℚ) (22483592232345,22509802059612)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6413200866128,6426222810109), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (478371133261/274106368000:ℚ) (33668512585567,33856525651005), powerIntervalFromScaled (239649319557/137053184000:ℚ) (33810984316036,34000451562332)⟩,⟨powerIntervalFromScaled (188362793022045447/125000000000000000:ℚ) (18171990856105,18187605486770), powerIntervalFromScaled (96821556735050723/62500000000000000:ℚ) (18918733684368,18936086509165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31307123623603,31471450568015), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31444101793942,31609780743061)⟩,⟨powerIntervalFromScaled (158845430997495447/125000000000000000:ℚ) (14176951341833,14184068562264), powerIntervalFromScaled (81879864114606973/62500000000000000:ℚ) (14820314289129,14828700824914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736775275141/411159552000:ℚ) (35665454012655,35874099094219), powerIntervalFromScaled (123043081471/68526592000:ℚ) (35822161055491,36032447521141)⟩,⟨powerIntervalFromScaled (213324560860645447/125000000000000000:ℚ) (21783450239835,21807851808004), powerIntervalFromScaled (109521531477606973/62500000000000000:ℚ) (22639209964225,22665826010642)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (211/256:ℚ) (6548367630672,6561039134145)⟩ ![
    ⟨⟨powerIntervalFromScaled (239649319557/137053184000:ℚ) (33810984316036,34000451562332), powerIntervalFromScaled (480226144967/274106368000:ℚ) (33953781746103,34144709289157)⟩,⟨powerIntervalFromScaled (302705321897040499/200000000000000000:ℚ) (18288467003833,18304349890005), powerIntervalFromScaled (1555970963696110239/1000000000000000000:ℚ) (19040283070419,19057922891427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31444101793942,31609780743061), powerIntervalFromScaled (278719504657/164463820800:ℚ) (31581403717999,31748440641401)⟩,⟨powerIntervalFromScaled (255367671455160499/200000000000000000:ℚ) (14275778848898,14283088361923), powerIntervalFromScaled (1316344098920510239/1000000000000000000:ℚ) (14923683166980,14932277441959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (35822161055491,36032447521141), powerIntervalFromScaled (739741702511/411159552000:ℚ) (35979240045113,36191174979616)⟩,⟨powerIntervalFromScaled (342928856686140499/200000000000000000:ℚ) (21933241442647,21958027183988), powerIntervalFromScaled (1760617532742010239/1000000000000000000:ℚ) (22795064829270,22822089259587)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6548367630672,6561039134145), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (480226144967/274106368000:ℚ) (33953781746103,34144709289157), powerIntervalFromScaled (24057682541/13705318400:ℚ) (34096904989125,34289298953385)⟩,⟨powerIntervalFromScaled (760070347391197933/500000000000000000:ℚ) (18404996627835,18421148962596), powerIntervalFromScaled (97674189124703077/62500000000000000:ℚ) (19161897700626,19179825791239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (278719504657/164463820800:ℚ) (31581403717999,31748440641401), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31719029512268,31887430388268)⟩,⟨powerIntervalFromScaled (641451445985997933/500000000000000000:ℚ) (14374651967265,14382154848044), powerIntervalFromScaled (82662510592721827/62500000000000000:ℚ) (15027108130535,15035911289913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739741702511/411159552000:ℚ) (35979240045113,36191174979616), powerIntervalFromScaled (185306229049/102789888000:ℚ) (36136691115919,36350281614213)⟩,⟨powerIntervalFromScaled (861343262341697933/500000000000000000:ℚ) (22083250288797,22108422239541), powerIntervalFromScaled (110555330754878077/62500000000000000:ℚ) (22951154865368,22978589835640)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (213/256:ℚ) (6685067665467,6697371830089)⟩ ![
    ⟨⟨powerIntervalFromScaled (24057682541/13705318400:ℚ) (34096904989125,34289298953385), powerIntervalFromScaled (482081156673/274106368000:ℚ) (34240354158284,34434220676729)⟩,⟨powerIntervalFromScaled (1526744575005193559/1000000000000000000:ℚ) (18521577664143,18538000630477), powerIntervalFromScaled (392398266957628127/250000000000000000:ℚ) (19283575450700,19301793073948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31719029512268,31887430388268), powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31856979293050,32026750108693)⟩,⟨powerIntervalFromScaled (1288957027319493559/1000000000000000000:ℚ) (14473568643413,14481265957644), powerIntervalFromScaled (332211502756728127/250000000000000000:ℚ) (15130587067952,15139600247218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (36136691115919,36350281614213), powerIntervalFromScaled (247569376627/137053184000:ℚ) (36294514402085,36509767569264)⟩,⟨powerIntervalFromScaled (1730723187684593559/1000000000000000000:ℚ) (22233474869466,22259035057284), powerIntervalFromScaled (444286939271003127/250000000000000000:ℚ) (23107478118687,23135325776277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6685067665467,6697371830089), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (482081156673/274106368000:ℚ) (34240354158284,34434220676729), powerIntervalFromScaled (241504331263/137053184000:ℚ) (34384129366578,34579474580715)⟩,⟨powerIntervalFromScaled (2395840976896297/1562500000000000:ℚ) (18638208057840,18654902828648), powerIntervalFromScaled (1576389062504451877/1000000000000000000:ℚ) (19405314205361,19423822613924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31856979293050,32026750108693), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31995253176459,32166399927505)⟩,⟨powerIntervalFromScaled (4046877308406969/3125000000000000:ℚ) (14572526833833,14580419637765), powerIntervalFromScaled (1335081597183451877/1000000000000000000:ℚ) (15234117877354,15243342202286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247569376627/137053184000:ℚ) (36294514402085,36509767569264), powerIntervalFromScaled (372095671783/205579776000:ℚ) (36452710037569,36669632988868)⟩,⟨powerIntervalFromScaled (10867214059960813/6250000000000000:ℚ) (22383913284077,22409863728088), powerIntervalFromScaled (1785404903319751877/1000000000000000000:ℚ) (23264032643585,23292295127168)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148)⟩ ![
    ⟨⟨powerIntervalFromScaled (241504331263/137053184000:ℚ) (34384129366578,34579474580715), powerIntervalFromScaled (483936168379/274106368000:ℚ) (34528230726832,34725060786677)⟩,⟨powerIntervalFromScaled (384980405147208797/250000000000000000:ℚ) (18754885762972,18771853501085), powerIntervalFromScaled (791587491724467961/500000000000000000:ℚ) (19527111858268,19545912294483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31995253176459,32166399927505), powerIntervalFromScaled (82631034913/48371712000:ℚ) (32133851278418,32306379969334)⟩,⟨powerIntervalFromScaled (325258500394233797/250000000000000000:ℚ) (14671524504940,14679613845387), powerIntervalFromScaled (670653450857317961/500000000000000000:ℚ) (15337698466741,15347135053423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (36452710037569,36669632988868), powerIntervalFromScaled (745674557251/411159552000:ℚ) (36611278156107,36829878016893)⟩,⟨powerIntervalFromScaled (436694921921983797/250000000000000000:ℚ) (22534563640225,22560906350998), powerIntervalFromScaled (896828353235267961/500000000000000000:ℚ) (23420816502541,23449495942110)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6823303721346,6835223475148), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (483936168379/274106368000:ℚ) (34528230726832,34725060786677), powerIntervalFromScaled (60607959279/34263296000:ℚ) (34672658351691,34870979415762)⟩,⟨powerIntervalFromScaled (38662368410811059/25000000000000000:ℚ) (18871608742476,18888850600666), powerIntervalFromScaled (794975402111866463/500000000000000000:ℚ) (19648966311932,19668060007812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (32133851278418,32306379969334), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32272773714661,32446690358607)⟩,⟨powerIntervalFromScaled (32676419789776059/25000000000000000:ℚ) (14770559632964,14778846547319), powerIntervalFromScaled (673760949254116463/500000000000000000:ℚ) (15441326753880,15450976708712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (36611278156107,36829878016893), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36770218891219,36990502796973)⟩,⟨powerIntervalFromScaled (43869986983998559/25000000000000000:ℚ) (22685424053581,22712161033141), powerIntervalFromScaled (900951571172416463/500000000000000000:ℚ) (23577827766058,23606926282924)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765)⟩ ![
    ⟨⟨powerIntervalFromScaled (60607959279/34263296000:ℚ) (34672658351691,34870979415762), powerIntervalFromScaled (97158236017/54821273600:ℚ) (34817412353622,35017230588928)⟩,⟨powerIntervalFromScaled (310611509633087543/200000000000000000:ℚ) (18988374968100,19005892089099), powerIntervalFromScaled (798358249257817129/500000000000000000:ℚ) (19770875477646,19790263654889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32272773714661,32446690358607), powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32412020600737,32587331219553)⟩,⟨powerIntervalFromScaled (262613816892487543/200000000000000000:ℚ) (14869630203864,14878115720112), powerIntervalFromScaled (676863280789067129/500000000000000000:ℚ) (15545000666224,15554865085937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36770218891219,36990502796973), powerIntervalFromScaled (748640984621/411159552000:ℚ) (36929532376207,37151507472510)⟩,⟨powerIntervalFromScaled (352562720423647543/200000000000000000:ℚ) (22836492647827,22863625889663), powerIntervalFromScaled (905072093436917129/500000000000000000:ℚ) (23735064512597,23764584219395)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6963078528299,6974596626765), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (97158236017/54821273600:ℚ) (34817412353622,35017230588928), powerIntervalFromScaled (243359342969/137053184000:ℚ) (34962492844919,35163814426947)⟩,⟨powerIntervalFromScaled (155961003132655571/100000000000000000:ℚ) (19105182420322,19122975936831), powerIntervalFromScaled (1603472040136950069/1000000000000000000:ℚ) (19892837275405,19912521145406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32412020600737,32587331219553), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32551592052004,32728302676202)⟩,⟨powerIntervalFromScaled (131907085603805571/100000000000000000:ℚ) (14968734213228,14977419349964), powerIntervalFromScaled (1359920865062450069/1000000000000000000:ℚ) (15648718140805,15658798112473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (36929532376207,37151507472510), powerIntervalFromScaled (375062099153/205579776000:ℚ) (37089218744156,37312892186679)⟩,⟨powerIntervalFromScaled (177082203358505571/100000000000000000:ℚ) (22987767554567,23015299043635), powerIntervalFromScaled (1818379816110150069/1000000000000000000:ℚ) (23892524828492,23922467829185)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (219/256:ℚ) (7104394795821,7115493822946)⟩ ![
    ⟨⟨powerIntervalFromScaled (243359342969/137053184000:ℚ) (34962492844919,35163814426947), powerIntervalFromScaled (487646191791/274106368000:ℚ) (35107899937696,35310731050404)⟩,⟨powerIntervalFromScaled (783076080786051263/500000000000000000:ℚ) (19222029088284,19240100122991), powerIntervalFromScaled (201277175378119777/125000000000000000:ℚ) (20014849633839,20034830397705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32551592052004,32728302676202), powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32691488183636,32869604852386)⟩,⟨powerIntervalFromScaled (662531041140301263/500000000000000000:ℚ) (15067869666181,15076755432618), powerIntervalFromScaled (170763097902894777/125000000000000000:ℚ) (15752477124162,15762773725214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (37089218744156,37312892186679), powerIntervalFromScaled (250535803997/137053184000:ℚ) (37249278127934,37474657082421)⟩,⟨powerIntervalFromScaled (889412375747901263/500000000000000000:ℚ) (23139246913255,23167178625982), powerIntervalFromScaled (228326250778332277/125000000000000000:ℚ) (24050206807878,24080575197761)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7104394795821,7115493822946), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (487646191791/274106368000:ℚ) (35107899937696,35310731050404), powerIntervalFromScaled (122143424411/68526592000:ℚ) (35253633743896,35457980579697)⟩,⟨powerIntervalFromScaled (1572683914673790071/1000000000000000000:ℚ) (19338912969703,19357262635295), powerIntervalFromScaled (1616952561239761651/1000000000000000000:ℚ) (20136910490124,20157189338684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32691488183636,32869604852386), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32831709110621,33011237871741)⟩,⟨powerIntervalFromScaled (1331042739267790071/1000000000000000000:ℚ) (15167034577293,15176121973282), powerIntervalFromScaled (1372278290444161651/1000000000000000000:ℚ) (15856275572230,15866789870464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (37249278127934,37474657082421), powerIntervalFromScaled (188272656419/102789888000:ℚ) (37409710660194,37636802302451)⟩,⟨powerIntervalFromScaled (1786821733697590071/1000000000000000000:ℚ) (23290928871109,23319262775404), powerIntervalFromScaled (1834834733515161651/1000000000000000000:ℚ) (24208108552606,24238904418310)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (221/256:ℚ) (7247255213254,7257917582587)⟩ ![
    ⟨⟨powerIntervalFromScaled (122143424411/68526592000:ℚ) (35253633743896,35457980579697), powerIntervalFromScaled (28794188441/16123904000:ℚ) (35399694375286,35605563135039)⟩,⟨powerIntervalFromScaled (1579205266518846597/1000000000000000000:ℚ) (19455832070816,19474461469992), powerIntervalFromScaled (1623677488964262883/1000000000000000000:ℚ) (20259017789927,20279595903749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32831709110621,33011237871741), powerIntervalFromScaled (11371381591/6578552832:ℚ) (32972254947761,33153201857703)⟩,⟨powerIntervalFromScaled (1337012803191346597/1000000000000000000:ℚ) (15266226970496,15275516986537), powerIntervalFromScaled (1378441361230662883/1000000000000000000:ℚ) (15960111450266,15970844503861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (37409710660194,37636802302451), powerIntervalFromScaled (44386696433/24185856000:ℚ) (37570516473377,37799327989256)⟩,⟨powerIntervalFromScaled (1794812958148646597/1000000000000000000:ℚ) (23442811583047,23471549638303), powerIntervalFromScaled (1843053974385962883/1000000000000000000:ℚ) (24366228172186,24397453591681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7247255213254,7257917582587), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (28794188441/16123904000:ℚ) (35399694375286,35605563135039), powerIntervalFromScaled (9808574187/5482127360:ℚ) (35546081943458,35753478836460)⟩,⟨powerIntervalFromScaled (792858096553968967/500000000000000000:ℚ) (19572784406289,19591694631779), powerIntervalFromScaled (815196080251279837/500000000000000000:ℚ) (20381169487330,20402048036728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (32972254947761,33153201857703), powerIntervalFromScaled (712102608217/411159552000:ℚ) (33113125809675,33295496933515)⟩,⟨powerIntervalFromScaled (671486125177718967/500000000000000000:ℚ) (15365444878982,15374938496239), powerIntervalFromScaled (692296985104029837/500000000000000000:ℚ) (16063982732758,16074935590287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (37570516473377,37799327989256), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37731695699706,37962234285096)⟩,⟨powerIntervalFromScaled (901399201458518967/500000000000000000:ℚ) (23594893211606,23624037368705), powerIntervalFromScaled (925633852683079837/500000000000000000:ℚ) (24524563783697,24556220826300)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793)⟩ ![
    ⟨⟨powerIntervalFromScaled (9808574187/5482127360:ℚ) (35546081943458,35753478836460), powerIntervalFromScaled (491356215203/274106368000:ℚ) (35692796559833,35901727803803)⟩,⟨powerIntervalFromScaled (1592216670554929183/1000000000000000000:ℚ) (19689767999164,19708960133738), powerIntervalFromScaled (818548275139265059/500000000000000000:ℚ) (20503363544749,20524543689802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (33113125809675,33295496933515), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33254321810796,33438123222225)⟩,⟨powerIntervalFromScaled (1348921057176629183/1000000000000000000:ℚ) (15464686345135,15474384535452), powerIntervalFromScaled (695368046060365059/500000000000000000:ℚ) (16167887403340,16179061103786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37731695699706,37962234285096), powerIntervalFromScaled (757540266731/411159552000:ℚ) (37893248471195,38125521332002)⟩,⟨powerIntervalFromScaled (1810778046179729183/1000000000000000000:ℚ) (23747171926870,23776724128191), powerIntervalFromScaled (929737951549215059/500000000000000000:ℚ) (24683113511718,24715204238092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7391662450119,7401870405793), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (491356215203/274106368000:ℚ) (35692796559833,35901727803803), powerIntervalFromScaled (15383866283/8565824000:ℚ) (35839838335656,36050310156731)⟩,⟨powerIntervalFromScaled (1598706675085593181/1000000000000000000:ℚ) (19806780880778,19826255997264), powerIntervalFromScaled (1643790632835630489/1000000000000000000:ℚ) (20625597932885,20647080823446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33254321810796,33438123222225), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33395843065375,33581080846683)⟩,⟨powerIntervalFromScaled (1354859200181893181/1000000000000000000:ℚ) (15563949420430,15573853146343), powerIntervalFromScaled (1396867701830830489/1000000000000000000:ℚ) (16271823454705,16283219027469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (37893248471195,38125521332002), powerIntervalFromScaled (23719483763/12848736000:ℚ) (38055174919644,38289189271784)⟩,⟨powerIntervalFromScaled (1818751866221793181/1000000000000000000:ℚ) (23899645906405,23929608085828), powerIntervalFromScaled (1867678544340930489/1000000000000000000:ℚ) (24841875488270,24874401950432)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/8565824000:ℚ) (35839838335656,36050310156731), powerIntervalFromScaled (493211226909/274106368000:ℚ) (35987207382005,36199226014720)⟩,⟨powerIntervalFromScaled (80259309151804779/50000000000000000:ℚ) (19923821090690,19943580251986), powerIntervalFromScaled (412618595708682311/250000000000000000:ℚ) (20747870630633,20769657406345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33395843065375,33581080846683), powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33537689687482,33724369929548)⟩,⟨powerIntervalFromScaled (68039332800399779/50000000000000000:ℚ) (15663232165354,15673342380107), powerIntervalFromScaled (350747193579382311/250000000000000000:ℚ) (16375788888526,16387407353447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (38055174919644,38289189271784), powerIntervalFromScaled (253502231367/137053184000:ℚ) (38217475176641,38453238246023)⟩,⟨powerIntervalFromScaled (91335992071744779/50000000000000000:ℚ) (24052313335173,24082687418087), powerIntervalFromScaled (468968901491257311/250000000000000000:ℚ) (25000847852726,25033812094051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7537619156440,7547354774180), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (493211226909/274106368000:ℚ) (35987207382005,36199226014720), powerIntervalFromScaled (247069366381/137053184000:ℚ) (36134903809781,36348475497068)⟩,⟨powerIntervalFromScaled (1611655170853218233/1000000000000000000:ℚ) (20040886676633,20060930935724), powerIntervalFromScaled (41428694376355441/25000000000000000:ℚ) (20870179625040,20892271415345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33537689687482,33724369929548), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33679861791001,33867990593287)⟩,⟨powerIntervalFromScaled (1366703401400918233/1000000000000000000:ℚ) (15762532649332,15772850296894), powerIntervalFromScaled (35227482116902941/25000000000000000:ℚ) (16479781715381,16491624082743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (38217475176641,38453238246023), powerIntervalFromScaled (380994953893/205579776000:ℚ) (38380149373564,38617668396078)⟩,⟨powerIntervalFromScaled (1834681950316818233/1000000000000000000:ℚ) (24205172405476,24235960308784), powerIntervalFromScaled (47101676623880441/25000000000000000:ℚ) (25160028751760,25193432806984)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184)⟩ ![
    ⟨⟨powerIntervalFromScaled (247069366381/137053184000:ℚ) (36134903809781,36348475497068), powerIntervalFromScaled (99013247723/54821273600:ℚ) (36282927729718,36498058722889)⟩,⟨powerIntervalFromScaled (101132100943264469/62500000000000000:ℚ) (20157975694427,20178306094396), powerIntervalFromScaled (66552431375526771/40000000000000000:ℚ) (20992522911220,21014920835376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33679861791001,33867990593287), powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33822359489639,34011942960170)⟩,⟨powerIntervalFromScaled (85788088325889469/62500000000000000:ℚ) (15861848950635,15872374965709), powerIntervalFromScaled (56607968324650771/40000000000000000:ℚ) (16583799954658,16595867225209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (38380149373564,38617668396078), powerIntervalFromScaled (763473121471/411159552000:ℚ) (38543197641582,38782479863086)⟩,⟨powerIntervalFromScaled (115164885716908219/62500000000000000:ℚ) (24358221316885,24389424949008), powerIntervalFromScaled (75690115936314771/40000000000000000:ℚ) (25319416339271,25353262234498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7685127963058,7694373151184), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (99013247723/54821273600:ℚ) (36282927729718,36498058722889), powerIntervalFromScaled (123998436117/68526592000:ℚ) (36431279252378,36647975811117)⟩,⟨powerIntervalFromScaled (1624561492416428271/1000000000000000000:ℚ) (20275086207922,20295703781968), powerIntervalFromScaled (835231692922806199/500000000000000000:ℚ) (21114898492299,21137603659392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33822359489639,34011942960170), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33965182896920,34156227152279)⟩,⟨powerIntervalFromScaled (1378504668408528271/1000000000000000000:ℚ) (15961179156306,15971914464349), powerIntervalFromScaled (710644259980906199/500000000000000000:ℚ) (16687841634494,16700134799455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (38543197641582,38782479863086), powerIntervalFromScaled (63746361263/34263296000:ℚ) (38706620111654,38947672787959)⟩,⟨powerIntervalFromScaled (1850588483602828271/1000000000000000000:ℚ) (24511458276167,24543079537054), powerIntervalFromScaled (950216541764906199/500000000000000000:ℚ) (25479008776315,25513298529019)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348)⟩ ![
    ⟨⟨powerIntervalFromScaled (123998436117/68526592000:ℚ) (36431279252378,36647975811117), powerIntervalFromScaled (496921250321/274106368000:ℚ) (36579958488154,36798226880504)⟩,⟨powerIntervalFromScaled (407749694899099597/250000000000000000:ℚ) (20392216288936,20413122060388), powerIntervalFromScaled (838552777274770263/500000000000000000:ℚ) (21237304379347,21260317888306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33965182896920,34156227152279), powerIntervalFromScaled (1443682839347/822319104000:ℚ) (34108332126189,34300843291504)⟩,⟨powerIntervalFromScaled (346097286012649597/250000000000000000:ℚ) (16060521362084,16071466879319), powerIntervalFromScaled (713683597824770263/500000000000000000:ℚ) (16791904791689,16804424832771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (38706620111654,38947672787959), powerIntervalFromScaled (766439548841/411159552000:ℚ) (38870416914529,39113247311390)⟩,⟨powerIntervalFromScaled (464633216380999597/250000000000000000:ℚ) (24664881497227,24696922278359), powerIntervalFromScaled (954303798819070263/500000000000000000:ℚ) (25638804231049,25673539850081)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7834191481938,7842927982348), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (496921250321/274106368000:ℚ) (36579958488154,36798226880504), powerIntervalFromScaled (248924378087/137053184000:ℚ) (36728965547269,36948812049624)⟩,⟨powerIntervalFromScaled (32748509070172743/20000000000000000:ℚ) (20509364017187,20530558999516), powerIntervalFromScaled (841868632867866839/500000000000000000:ℚ) (21359738591317,21383061530925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1443682839347/822319104000:ℚ) (34108332126189,34300843291504), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34251807290611,34445791499543)⟩,⟨powerIntervalFromScaled (27805256346242743/20000000000000000:ℚ) (16159873672322,16171030305756), powerIntervalFromScaled (716717605363816839/500000000000000000:ℚ) (16895987471625,16908735361041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (38870416914529,39113247311390), powerIntervalFromScaled (383961381263/205579776000:ℚ) (39034588180751,39279203573850)⟩,⟨powerIntervalFromScaled (37329425922922743/20000000000000000:ℚ) (24818489201032,24850951385426), powerIntervalFromScaled (958388209079166839/500000000000000000:ℚ) (25798800878652,25833984364242)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (248924378087/137053184000:ℚ) (36728965547269,36948812049624), powerIntervalFromScaled (12492594197/6852659200:ℚ) (37027963575569,37250985160463)⟩,⟨powerIntervalFromScaled (1635313370310056541/1000000000000000000:ℚ) (20470840999445,20491940770563), powerIntervalFromScaled (426370966777855017/250000000000000000:ℚ) (21762766717158,21787115354238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34251807290611,34445791499543), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34539735876684,34736684607913)⟩,⟨powerIntervalFromScaled (1387597544644256541/1000000000000000000:ℚ) (16114767178334,16125827854432), powerIntervalFromScaled (363513452964105017/250000000000000000:ℚ) (17251153559634,17264685868503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (39034588180751,39279203573850), powerIntervalFromScaled (96361148737/51394944000:ℚ) (39364054624371,39612261876639)⟩,⟨powerIntervalFromScaled (1865875633658256541/1000000000000000000:ℚ) (24806952830467,24839383318573), powerIntervalFromScaled (485402884682255017/250000000000000000:ℚ) (26287139110052,26323698375266)⟩⟩])

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (12492594197/6852659200:ℚ) (37027963575569,37250985160463), powerIntervalFromScaled (250779389793/137053184000:ℚ) (37328274215704,37554496088649)⟩,⟨powerIntervalFromScaled (1648026438794622763/1000000000000000000:ℚ) (20703061587499,20724736878088), powerIntervalFromScaled (1718761683242653797/1000000000000000000:ℚ) (22010001682538,22034984864913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34539735876684,34736684607913), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34828969556898,35028907447196)⟩,⟨powerIntervalFromScaled (1399203668906122763/1000000000000000000:ℚ) (16311474986158,16322955455502), powerIntervalFromScaled (1466202819097353797/1000000000000000000:ℚ) (17461507882992,17475509763353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (39364054624371,39612261876639), powerIntervalFromScaled (128975936211/68526592000:ℚ) (39695020482730,39946848815710)⟩,⟨powerIntervalFromScaled (1881635543674822763/1000000000000000000:ℚ) (25112745057086,25146018316300), powerIntervalFromScaled (1957996955948753797/1000000000000000000:ℚ) (26610896539076,26648375142696)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (250779389793/137053184000:ℚ) (37328274215704,37554496088649), powerIntervalFromScaled (125853447823/68526592000:ℚ) (37629898343433,37859345776362)⟩,⟨powerIntervalFromScaled (1660696554258498077/1000000000000000000:ℚ) (20935312867778,20957567509623), powerIntervalFromScaled (216499665587469447/125000000000000000:ℚ) (22257320862491,22282942812199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34828969556898,35028907447196), powerIntervalFromScaled (73158023113/41115955200:ℚ) (35119509230184,35322460984195)⟩,⟨powerIntervalFromScaled (1410766088377898077/1000000000000000000:ℚ) (16508184317626,16520088002064), powerIntervalFromScaled (184788605685381947/125000000000000000:ℚ) (17671911197204,17686386411909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (39695020482730,39946848815710), powerIntervalFromScaled (194205511159/102789888000:ℚ) (40027486792765,40282965506961)⟩,⟨powerIntervalFromScaled (1897371180961098077/1000000000000000000:ℚ) (25419235363564,25453358705507), powerIntervalFromScaled (246794912219956947/125000000000000000:ℚ) (26935434933772,26973840794332)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (125853447823/68526592000:ℚ) (37629898343433,37859345776362), powerIntervalFromScaled (14860847147/8061952000:ℚ) (37932836831860,38165535162961)⟩,⟨powerIntervalFromScaled (1673323537187589053/1000000000000000000:ℚ) (21167579891833,21190417638944), powerIntervalFromScaled (872595299029258497/500000000000000000:ℚ) (22504708731059,22530973589280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (35119509230184,35322460984195), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35411355792662,35617346182725)⟩,⟨powerIntervalFromScaled (1422284625862689053/1000000000000000000:ℚ) (16704880453120,16717210701855), powerIntervalFromScaled (745185850017458497/500000000000000000:ℚ) (17882348219942,17897300456164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (40027486792765,40282965506961), powerIntervalFromScaled (22934955059/12092928000:ℚ) (40361454588160,40620613062829)⟩,⟨powerIntervalFromScaled (1913082382120789053/1000000000000000000:ℚ) (25726409881422,25761390550579), powerIntervalFromScaled (995349194022658497/500000000000000000:ℚ) (27260739986615,27300080953681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (14860847147/8061952000:ℚ) (37932836831860,38165535162961), powerIntervalFromScaled (31695238419/17131648000:ℚ) (38237090551456,38473065185007)⟩,⟨powerIntervalFromScaled (168590720965182663/100000000000000000:ℚ) (21399847830533,21423272359385), powerIntervalFromScaled (87917065579870433/50000000000000000:ℚ) (22752149881306,22779061708577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35411355792662,35617346182725), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35704510137663,35913564003639)⟩,⟨powerIntervalFromScaled (143375910573202663/100000000000000000:ℚ) (16901548802463,16914308892294), powerIntervalFromScaled (75119559673030433/50000000000000000:ℚ) (18092803797691,18108236667150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (40361454588160,40620613062829), powerIntervalFromScaled (16307393737/8565824000:ℚ) (40696924899367,40959792592319)⟩,⟨powerIntervalFromScaled (192876898528182663/100000000000000000:ℚ) (26034254847933,26070100021752), powerIntervalFromScaled (100350702616430433/50000000000000000:ℚ) (27586797495274,27627081349524)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (31695238419/17131648000:ℚ) (38237090551456,38473065185007), powerIntervalFromScaled (50897882641/27410636800:ℚ) (38542660370075,38781936776281)⟩,⟨powerIntervalFromScaled (424611848819849851/250000000000000000:ℚ) (21632101972295,21656116882073), powerIntervalFromScaled (885724637634748209/500000000000000000:ℚ) (22999629023568,23027191800015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35704510137663,35913564003639), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35998973155744,36211115404842)⟩,⟨powerIntervalFromScaled (361297338475024851/250000000000000000:ℚ) (17098174902789,17111368038364), powerIntervalFromScaled (757183569062798209/500000000000000000:ℚ) (18303262903664,18319179942859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (40696924899367,40959792592319), powerIntervalFromScaled (392860663373/205579776000:ℚ) (41033898753629,41300505201021)⟩,⟨powerIntervalFromScaled (486107707517624851/250000000000000000:ℚ) (26342756604285,26379473393287), powerIntervalFromScaled (1011653058871748209/500000000000000000:ℚ) (27913593360810,27954827814118)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (50897882641/27410636800:ℚ) (38542660370075,38781936776281), powerIntervalFromScaled (127708459529/68526592000:ℚ) (38849547152972,39092150867799)⟩,⟨powerIntervalFromScaled (855471959615306227/500000000000000000:ℚ) (21864327721346,21888936534189), powerIntervalFromScaled (223064287584229003/125000000000000000:ℚ) (23247130983741,23275348609297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35998973155744,36211115404842), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36294745734712,36510001341318)⟩,⟨powerIntervalFromScaled (728287598898756227/500000000000000000:ℚ) (17294744416479,17308373730541), powerIntervalFromScaled (190787418503216503/125000000000000000:ℚ) (18513710635786,18530115306225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (41033898753629,41300505201021), powerIntervalFromScaled (197171938529/102789888000:ℚ) (41372377175000,41642751991138)⟩,⟨powerIntervalFromScaled (980033878793006227/500000000000000000:ℚ) (26651901593801,26689497041684), powerIntervalFromScaled (254946801625966503/125000000000000000:ℚ) (28241113585923,28283306281441)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (127708459529/68526592000:ℚ) (38849547152972,39092150867799), powerIntervalFromScaled (256344424911/137053184000:ℚ) (39157751762820,39403708387834)⟩,⟨powerIntervalFromScaled (1723396608173186627/1000000000000000000:ℚ) (22096510596050,22121716757299), powerIntervalFromScaled (1797536201029348127/1000000000000000000:ℚ) (23494640701642,23523516996279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36294745734712,36510001341318), powerIntervalFromScaled (29819712757/16446382080:ℚ) (36591828759640,36810222765146)⟩,⟨powerIntervalFromScaled (1467916466347186627/1000000000000000000:ℚ) (17491243129177,17505311682817), powerIntervalFromScaled (1538187638760548127/1000000000000000000:ℚ) (18724132214744,18741027903174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (41372377175000,41642751991138), powerIntervalFromScaled (131942363581/68526592000:ℚ) (41712361184371,41986534061507)⟩,⟨powerIntervalFromScaled (1975679610375986627/1000000000000000000:ℚ) (26961676360214,27000157443960), powerIntervalFromScaled (2055818768396648127/1000000000000000000:ℚ) (28569344273257,28612502785505)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (256344424911/137053184000:ℚ) (39157751762820,39403708387834), powerIntervalFromScaled (64317982691/34263296000:ℚ) (39467275059728,39716610261932)⟩,⟨powerIntervalFromScaled (433951322564279879/250000000000000000:ℚ) (22328636227267,22354443105709), powerIntervalFromScaled (1810514791147363867/1000000000000000000:ℚ) (23742143229385,23771681933339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (36591828759640,36810222765146), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36890223112885,37111780625517)⟩,⟨powerIntervalFromScaled (369803247484779879/250000000000000000:ℚ) (17687656947839,17702167730750), powerIntervalFromScaled (1550031827505863867/1000000000000000000:ℚ) (18934512982071,18951903000717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (41712361184371,41986534061507), powerIntervalFromScaled (99327576107/51394944000:ℚ) (42053851799487,42331852507623)⟩,⟨powerIntervalFromScaled (497816558103054879/250000000000000000:ℚ) (27272067545982,27311441175965), powerIntervalFromScaled (2072039015716463867/1000000000000000000:ℚ) (28898271623740,28942403458691)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (64317982691/34263296000:ℚ) (39467275059728,39716610261932), powerIntervalFromScaled (258199436617/137053184000:ℚ) (39778117901255,40030857412931)⟩,⟨powerIntervalFromScaled (1748169795091563511/1000000000000000000:ℚ) (22560690356776,22587101244896), powerIntervalFromScaled (1823449887406871391/1000000000000000000:ℚ) (23989623729839,24019828503842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36890223112885,37111780625517), powerIntervalFromScaled (751057854043/411159552000:ℚ) (37189929674110,37414675868761)⟩,⟨powerIntervalFromScaled (1490464600407263511/1000000000000000000:ℚ) (17883971898875,17898927829603), powerIntervalFromScaled (1561831732989871391/1000000000000000000:ℚ) (19144838398337,19162725985135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (42053851799487,42331852507623), powerIntervalFromScaled (398793518113/205579776000:ℚ) (42396850034972,42678708421659)⟩,⟨powerIntervalFromScaled (2006827469067463511/1000000000000000000:ℚ) (27583061890660,27623334910758), powerIntervalFromScaled (2088234988279671391/1000000000000000000:ℚ) (29227881934984,29272994530154)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (258199436617/137053184000:ℚ) (39778117901255,40030857412931), powerIntervalFromScaled (25912694247/13705318400:ℚ) (40090281142430,40346450760978)⟩,⟨powerIntervalFromScaled (880244976860200849/500000000000000000:ℚ) (22792658835715,22819676949945), powerIntervalFromScaled (1836341307728269141/1000000000000000000:ℚ) (24237067475089,24267941900602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (37189929674110,37414675868761), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37490949320298,37718909438360)⟩,⟨powerIntervalFromScaled (750835565502950849/500000000000000000:ℚ) (18080174126319,18095578052521), powerIntervalFromScaled (1573587175466469141/1000000000000000000:ℚ) (19355094041339,19373482360178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (42396850034972,42678708421659), powerIntervalFromScaled (66712788633/34263296000:ℚ) (42741356902348,43027102892493)⟩,⟨powerIntervalFromScaled (1011181583546050849/500000000000000000:ℚ) (27894646229307,27935825417011), powerIntervalFromScaled (2104406520879769141/1000000000000000000:ℚ) (29558161599720,29604262324257)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (25912694247/13705318400:ℚ) (40090281142430,40346450760978), powerIntervalFromScaled (260054448323/137053184000:ℚ) (40403765635767,40663391223546)⟩,⟨powerIntervalFromScaled (354553119719977951/200000000000000000:ℚ) (23024527623091,23052156104060), powerIntervalFromScaled (1849188871549688829/1000000000000000000:ℚ) (24484459844977,24516007424420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37490949320298,37718909438360), powerIntervalFromScaled (756622889161/411159552000:ℚ) (37793282925772,38024482274967)⟩,⟨powerIntervalFromScaled (302566483277337951/200000000000000000:ℚ) (18276249890063,18292104588765), powerIntervalFromScaled (1585297976691788829/1000000000000000000:ℚ) (19565265604387,19584157745344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (42741356902348,43027102892493), powerIntervalFromScaled (401759945483/205579776000:ℚ) (43087373410058,43377037005726)⟩,⟨powerIntervalFromScaled (407574634918337951/200000000000000000:ℚ) (28206807490943,28248899557467), powerIntervalFromScaled (2120553449767688829/1000000000000000000:ℚ) (29889097104287,29936193259063)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (260054448323/137053184000:ℚ) (40403765635767,40663391223546), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40718572231280,40981679715452)⟩,⟨powerIntervalFromScaled (892498281788237231/500000000000000000:ℚ) (23256282784318,23284524697108), powerIntervalFromScaled (1861992399802407491/1000000000000000000:ℚ) (24731786325655,24764010482645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (37793282925772,38024482274967), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (761974146288487231/500000000000000000:ℚ) (18472185564155,18488493742006), powerIntervalFromScaled (1596963959900207491/1000000000000000000:ℚ) (19775338894624,19794737874212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (43087373410058,43377037005726), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43434900563484,43728511843705)⟩,⟨powerIntervalFromScaled (1026678670502787231/500000000000000000:ℚ) (28519532697054,28562544287451), powerIntervalFromScaled (2136675612627707491/1000000000000000000:ℚ) (30220675027143,30268773844850)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T7Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T7Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T7Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T7Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T7Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T7Pack4Fast.wy smallRowParametersB8T7Pack4Fast.wz smallRowParametersB8T7Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5448457273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4512873273129/8000000000000:ℚ)):ℝ)*|v|^p+(((161427/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5813910273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3515446273129/8000000000000:ℚ)):ℝ)*|v|^p+(((3597/15625:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T6Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T7Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
