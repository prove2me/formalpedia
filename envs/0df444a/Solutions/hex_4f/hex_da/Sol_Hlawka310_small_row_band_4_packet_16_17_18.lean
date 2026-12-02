-- Prove2me | solution 1 for Hlawka310.small_row_band_4_packet_16_17_18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:45:54.254518+00:00
-- url     : https://prove2.me/submissions/76860c1b-c955-4598-aa0b-a426bdb36dbd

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

def smallRowParametersB4T16Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7564068273129/8000000000000:ℚ),(5521900273129/8000000000000:ℚ),(-224347/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (747574441/3212184000:ℚ) (435247379462,441639210356)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458137985980009753/500000000000000000:ℚ) (8795926210321,8797597952266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458137985980009753/500000000000000000:ℚ) (8795926210321,8797597952266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (436803608227359753/500000000000000000:ℚ) (8201511202637,8203920216204)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (435247379462,441639210356), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1034771638123,1045747018943)⟩,⟨powerIntervalFromScaled (383632614520336957/500000000000000000:ℚ) (6779251412827,6783155987908), powerIntervalFromScaled (236819979263711227/250000000000000000:ℚ) (9236063189726,9237150476400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871), powerIntervalFromScaled (1776981197/6424368000:ℚ) (630932222129,639093180596)⟩,⟨powerIntervalFromScaled (403965306437686957/500000000000000000:ℚ) (7312921582295,7316312268848), powerIntervalFromScaled (241771722064061227/250000000000000000:ℚ) (9520805004966,9521497558203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537), powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526)⟩,⟨powerIntervalFromScaled (319736182141186957/500000000000000000:ℚ) (5189007457361,5194052435625), powerIntervalFromScaled (211990559888911227/250000000000000000:ℚ) (7850685759450,7853500279500)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1034771638123,1045747018943), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1228003795644,1240040842765)⟩,⟨powerIntervalFromScaled (54090709579636841/62500000000000000:ℚ) (8089409154580,8091950203217), powerIntervalFromScaled (11383532475144617/12500000000000000:ℚ) (8717253435309,8719026259910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (630932222129,639093180596), powerIntervalFromScaled (310303069/1027898880:ℚ) (761459322086,770634328464)⟩,⟨powerIntervalFromScaled (57024500294018091/62500000000000000:ℚ) (8741272952343,8743015026440), powerIntervalFromScaled (11888331745137117/12500000000000000:ℚ) (9290285946801,9291299054130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391)⟩,⟨powerIntervalFromScaled (45719643775724341/62500000000000000:ℚ) (6320850819084,6325147304470), powerIntervalFromScaled (9792143769143367/12500000000000000:ℚ) (6989079753700,6992789434884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1228003795644,1240040842765), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1439024140026,1452058260660)⟩,⟨powerIntervalFromScaled (867735117812011193/1000000000000000000:ℚ) (8120749869202,8123254234495), powerIntervalFromScaled (912394829334900251/1000000000000000000:ℚ) (8741312659707,8743054682889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/1027898880:ℚ) (761459322086,770634328464), powerIntervalFromScaled (1401204777/4282912000:ℚ) (905189035919,915359430779)⟩,⟨powerIntervalFromScaled (921405000800111193/1000000000000000000:ℚ) (8868265353896,8869843232080), powerIntervalFromScaled (959049276690700251/1000000000000000000:ℚ) (9404925760605,9405780497309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000)⟩,⟨powerIntervalFromScaled (727999345378011193/1000000000000000000:ℚ) (6276336461885,6280668439138), powerIntervalFromScaled (778882166062700251/1000000000000000000:ℚ) (6930389272258,6934154417989)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1439024140026,1452058260660), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1668030715465,1681983376283)⟩,⟨powerIntervalFromScaled (216478684031850363/250000000000000000:ℚ) (8095765160544,8098298784171), powerIntervalFromScaled (455020775838662091/500000000000000000:ℚ) (8708251280268,8710035604487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (905189035919,915359430779), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1062281743291,1073417905032)⟩,⟨powerIntervalFromScaled (231692820813125363/250000000000000000:ℚ) (8944152369506,8945630842308), powerIntervalFromScaled (481712531044012091/500000000000000000:ℚ) (9467955961492,9468722742042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264)⟩,⟨powerIntervalFromScaled (180183699182325363/250000000000000000:ℚ) (6184654436670,6189058037124), powerIntervalFromScaled (385334568195112091/500000000000000000:ℚ) (6823426702660,6827291035516)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (17/64:ℚ) (578333349965,586051183646)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1668030715465,1681983376283), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1789337504261,1803715821294)⟩,⟨powerIntervalFromScaled (872630948270111359/1000000000000000000:ℚ) (8188066560449,8190491529523), powerIntervalFromScaled (179133770982259383/200000000000000000:ℚ) (8507196782546,8509234325708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1062281743291,1073417905032), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1145886503487,1157491178373)⟩,⟨powerIntervalFromScaled (937253412562211359/1000000000000000000:ℚ) (9092977364585,9094258131418), powerIntervalFromScaled (191248750425739383/200000000000000000:ℚ) (9364584700230,9365495403615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3264338044844,3281380135167)⟩,⟨powerIntervalFromScaled (724864516882811359/1000000000000000000:ℚ) (6236720756573,6241083927054), powerIntervalFromScaled (150157648244499383/200000000000000000:ℚ) (6566713244280,6570805428970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (578333349965,586051183646), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1789337504261,1803715821294), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1915209920295,1929989343556)⟩,⟨powerIntervalFromScaled (434301329857912113/500000000000000000:ℚ) (8132665491101,8135155862534), powerIntervalFromScaled (891508193021150551/1000000000000000000:ℚ) (8449274549491,8451383745973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1145886503487,1157491178373), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1232887595901,1244949531296)⟩,⟨powerIntervalFromScaled (468553320470912113/500000000000000000:ℚ) (9090888111017,9092171678386), powerIntervalFromScaled (955853293098550551/1000000000000000000:ℚ) (9358974610348,9359893076488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3264338044844,3281380135167), powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715)⟩,⟨powerIntervalFromScaled (359170726499962113/500000000000000000:ℚ) (6154543545039,6158970231131), powerIntervalFromScaled (744008138962850551/1000000000000000000:ℚ) (6479884420648,6484050339168)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (15/64:ℚ) (441885003486,448342748693)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1915209920295,1929989343556), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2045669672470,2060824092607)⟩,⟨powerIntervalFromScaled (431780190548848207/500000000000000000:ℚ) (8063488062030,8066059314803), powerIntervalFromScaled (443169039006193633/500000000000000000:ℚ) (8377475168973,8379672369778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1232887595901,1244949531296), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1323302408103,1335809135705)⟩,⟨powerIntervalFromScaled (468030938393948207/500000000000000000:ℚ) (9076020599962,9077324075941), powerIntervalFromScaled (477285155225893633/500000000000000000:ℚ) (9340548340214,9341492268011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3570313105834,3587457294741)⟩,⟨powerIntervalFromScaled (355448530442148207/500000000000000000:ℚ) (6061184749325,6065681621538), powerIntervalFromScaled (368154887844243633/500000000000000000:ℚ) (6381743369790,6385990553939)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (441885003486,448342748693), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2045669672470,2060824092607), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2180737902590,2196239685513)⟩,⟨powerIntervalFromScaled (857506868021339083/1000000000000000000:ℚ) (7980686063126,7983352971724), powerIntervalFromScaled (35206466748612969/40000000000000000:ℚ) (8291957247746,8294258079051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1323302408103,1335809135705), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1417147839748,1430085704443)⟩,⟨powerIntervalFromScaled (934122266128339083/1000000000000000000:ℚ) (9048439539109,9049779852553), powerIntervalFromScaled (38095935806080969/40000000000000000:ℚ) (9309381542652,9310368414683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3570313105834,3587457294741), powerIntervalFromScaled (649651937/1027898880:ℚ) (3728809886245,3745958295068)⟩,⟨powerIntervalFromScaled (702535007065839083/1000000000000000000:ℚ) (5956861305555,5961434087262), powerIntervalFromScaled (29107893015156969/40000000000000000:ℚ) (6272516274172,6276851275584)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (13/64:ℚ) (324856277450,330075758247)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2180737902590,2196239685513), powerIntervalFromScaled (52103442127/102789888000:ℚ) (2320435216654,2336255236395)⟩,⟨powerIntervalFromScaled (425222593728116341/500000000000000000:ℚ) (7884438685398,7887215184028), powerIntervalFromScaled (17459649843784819/20000000000000000:ℚ) (8192907025524,8195326253908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1417147839748,1430085704443), powerIntervalFromScaled (21362020883/51394944000:ℚ) (1514440331427,1527794518573)⟩,⟨powerIntervalFromScaled (465645629619216341/500000000000000000:ℚ) (9008230937638,9009624731069), powerIntervalFromScaled (18986829969468819/20000000000000000:ℚ) (9265571587041,9266618563030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3728809886245,3745958295068), powerIntervalFromScaled (649651937/1007744000:ℚ) (3890994443960,3908114736667)⟩,⟨powerIntervalFromScaled (346629618714516341/500000000000000000:ℚ) (5841815612679,5846468968117), powerIntervalFromScaled (14363505876474819/20000000000000000:ℚ) (6152454818176,6156883097593)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (324856277450,330075758247), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (52103442127/102789888000:ℚ) (2320435216654,2336255236395), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2464781713554,2480889383525)⟩,⟨powerIntervalFromScaled (842378748465744057/1000000000000000000:ℚ) (7774953076871,7777852124223), powerIntervalFromScaled (864804483208497189/1000000000000000000:ℚ) (8080538999551,8083090397844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21362020883/51394944000:ℚ) (1514440331427,1527794518573), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1615195890981,1628950452261)⟩,⟨powerIntervalFromScaled (927572641592144057/1000000000000000000:ℚ) (8955502398566,8956965921739), powerIntervalFromScaled (945403971731197189/1000000000000000000:ℚ) (9209237953704,9210361764661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1007744000:ℚ) (3890994443960,3908114736667), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4056877750025,4073936768396)⟩,⟨powerIntervalFromScaled (683074009978644057/1000000000000000000:ℚ) (5716316252940,5721053676241), powerIntervalFromScaled (707748560477897189/1000000000000000000:ℚ) (6021836950725,6026362768479)⟩⟩]))

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def firstLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2464781713554,2480889383525), powerIntervalFromScaled (28276541591/51394944000:ℚ) (2767500272277,2784085787813)⟩,⟨powerIntervalFromScaled (408959396440588609/500000000000000000:ℚ) (7445957526081,7449210963350), powerIntervalFromScaled (430185792663804613/500000000000000000:ℚ) (8019836708181,8022458546169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1615195890981,1628950452261), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1827158223618,1841661274961)⟩,⟨powerIntervalFromScaled (456080622083188609/500000000000000000:ℚ) (8738029220364,8739775452892), powerIntervalFromScaled (472665083792454613/500000000000000000:ℚ) (9208183093311,9209308338168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4056877750025,4073936768396), powerIntervalFromScaled (5846867433/8565824000:ℚ) (4399783590936,4416617355020)⟩,⟨powerIntervalFromScaled (327332818080238609/500000000000000000:ℚ) (5370903753909,5375851215879), powerIntervalFromScaled (350580990840254613/500000000000000000:ℚ) (5939786902346,5944371851720)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (28276541591/51394944000:ℚ) (2767500272277,2784085787813), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3089045181304,3105969386702)⟩,⟨powerIntervalFromScaled (397931174032039299/500000000000000000:ℚ) (7153203106722,7156753833339), powerIntervalFromScaled (419020631704760807/500000000000000000:ℚ) (7716282417987,7719246199462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1827158223618,1841661274961), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2053155111032,2068329845956)⟩,⟨powerIntervalFromScaled (449813151069339299/500000000000000000:ℚ) (8562406785657,8564375487529), powerIntervalFromScaled (466037734137710807/500000000000000000:ℚ) (9019363294654,9020742307872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/8565824000:ℚ) (4399783590936,4416617355020), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238)⟩,⟨powerIntervalFromScaled (314525745505239299/500000000000000000:ℚ) (5065406753787,5070512628172), powerIntervalFromScaled (337406465771810807/500000000000000000:ℚ) (5615165404233,5619967620723)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3089045181304,3105969386702), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (409392740934912769/500000000000000000:ℚ) (7457537218102,7460778541632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2053155111032,2068329845956), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (802856067812071281/1000000000000000000:ℚ) (7245625260135,7249084014381), powerIntervalFromScaled (461187244448512769/500000000000000000:ℚ) (8881960075352,8883520085442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (325964416861912769/500000000000000000:ℚ) (5337991135812,5342956927515)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8463658298199,8470227211579)⟩,⟨powerIntervalFromScaled (2806672788421/10000000000000:ℚ) (1550020626659,1554306989141), powerIntervalFromScaled (364553570625051793/500000000000000000:ℚ) (6290355079328,6294675929609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (837540147/1070728000:ℚ) (5897282319921,5911785316186)⟩,⟨powerIntervalFromScaled (2682557341907/5000000000000:ℚ) (4010643511083,4016074911491), powerIntervalFromScaled (437883141752751793/500000000000000000:ℚ) (8231269650142,8233643231814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292)⟩,⟨powerIntervalFromScaled (258468918677/2500000000000:ℚ) (358046550126,359816842415), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8463658298199,8470227211579), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (268587119622563043/500000000000000000:ℚ) (4017915272788,4023345725225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5897282319921,5911785316186), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937)⟩,⟨powerIntervalFromScaled (217895557859049449/1000000000000000000:ℚ) (1069100778984,1072647250324), powerIntervalFromScaled (396905918536463043/500000000000000000:ℚ) (7126177282997,7129754571014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (179676013616213043/500000000000000000:ℚ) (2227507684703,2232468098522)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16724525688807,16764766900530)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147351953253859753/500000000000000000:ℚ) (1665081039107,1669508496393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11921214221276,11931007810885)⟩,⟨powerIntervalFromScaled (94336001228390247/500000000000000000:ℚ) (865471956785,868614764497), powerIntervalFromScaled (573250505298211923/1000000000000000000:ℚ) (4419990035221,4425338685038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (209391148895659753/500000000000000000:ℚ) (2788350352643,2793630267012)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16724525688807,16764766900530), powerIntervalFromScaled (34161655543/25697472000:ℚ) (18391104270313,18443540416339)⟩,⟨powerIntervalFromScaled (4874035118708827/125000000000000000:ℚ) (85616495144,86222352787), powerIntervalFromScaled (306146455510656177/1000000000000000000:ℚ) (1760796848749,1765332653847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11921214221276,11931007810885), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13141029974088,13157814183049)⟩,⟨powerIntervalFromScaled (222426167818343823/1000000000000000000:ℚ) (1101875564383,1105481310688), powerIntervalFromScaled (55167358225428673/125000000000000000:ℚ) (3011465302208,3016823693038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838)⟩,⟨powerIntervalFromScaled (20272052351196327/125000000000000000:ℚ) (693143384716,695889249793), powerIntervalFromScaled (414538636360556177/1000000000000000000:ℚ) (2746989992575,2752252513240)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (34161655543/25697472000:ℚ) (18391104270313,18443540416339), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20142258988553,20208274944147)⟩,⟨powerIntervalFromScaled (20426988163253547/200000000000000000:ℚ) (351699456719,353447731100), powerIntervalFromScaled (77851749733352027/200000000000000000:ℚ) (2504730422245,2509872055484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13141029974088,13157814183049), powerIntervalFromScaled (762384863/642436800:ℚ) (14424336623141,14449049789084)⟩,⟨powerIntervalFromScaled (37332753367907973/200000000000000000:ℚ) (851988767802,855102501645), powerIntervalFromScaled (84574497761246453/200000000000000000:ℚ) (2828400738450,2833696629055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838)⟩,⟨powerIntervalFromScaled (41940363426093547/200000000000000000:ℚ) (1010633926278,1014070923657), powerIntervalFromScaled (95998303727172027/200000000000000000:ℚ) (3406256001576,3411694259282)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20142258988553,20208274944147), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21978494719317,22059520395127)⟩,⟨powerIntervalFromScaled (81706811424075307/500000000000000000:ℚ) (700915960093,703680992675), powerIntervalFromScaled (9414536791496657/20000000000000000:ℚ) (3310223069257,3315648458035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14424336623141,14449049789084), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15771522479063,15805136915596)⟩,⟨powerIntervalFromScaled (3094230167565343/20000000000000000:ℚ) (646837027768,649465965423), powerIntervalFromScaled (204189306846524693/500000000000000000:ℚ) (2687303541095,2692539330681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668)⟩,⟨powerIntervalFromScaled (126710046930925307/500000000000000000:ℚ) (1334326458060,1338313360813), powerIntervalFromScaled (10836164830578657/20000000000000000:ℚ) (4068875440678,4074298704818)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21978494719317,22059520395127), powerIntervalFromScaled (25246459837/17131648000:ℚ) (22928670844118,23017751294661)⟩,⟨powerIntervalFromScaled (71552879501032193/250000000000000000:ℚ) (1595153854647,1599497022433), powerIntervalFromScaled (452462782199636307/1000000000000000000:ℚ) (3123491106032,3128879543188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15771522479063,15805136915596), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16469187603348,16507627621151)⟩,⟨powerIntervalFromScaled (198549585151363693/1000000000000000000:ℚ) (932760997894,936044333193), powerIntervalFromScaled (83621426505317807/250000000000000000:ℚ) (2005044834086,2009823061862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921)⟩,⟨powerIntervalFromScaled (89174302879707193/250000000000000000:ℚ) (2203403186953,2208345513270), powerIntervalFromScaled (512965883325636307/1000000000000000000:ℚ) (3755050738856,3760502788811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (22928670844118,23017751294661), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23900298574108,23997807552678)⟩,⟨powerIntervalFromScaled (39722500654873093/125000000000000000:ℚ) (1859839346520,1864479143739), powerIntervalFromScaled (244736795272042407/500000000000000000:ℚ) (3505443240526,3510890579881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16469187603348,16507627621151), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17182961867976,17226482814800)⟩,⟨powerIntervalFromScaled (93829441621857593/500000000000000000:ℚ) (858661500126,861789661696), powerIntervalFromScaled (41021039854751907/125000000000000000:ℚ) (1949726042138,1954453434494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921), powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738)⟩,⟨powerIntervalFromScaled (47220624860573093/125000000000000000:ℚ) (2396965433993,2402042320099), powerIntervalFromScaled (269446869625042407/500000000000000000:ℚ) (4036800758378,4042228657883)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23900298574108,23997807552678), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24893436235642,24999752756646)⟩,⟨powerIntervalFromScaled (21803550740962179/62500000000000000:ℚ) (2132705796702,2137592802447), powerIntervalFromScaled (263009491233961971/500000000000000000:ℚ) (3896083420404,3901527154823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17182961867976,17226482814800), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17912890050173,17961751237411)⟩,⟨powerIntervalFromScaled (88890584727788029/500000000000000000:ℚ) (793167818652,796150943100), powerIntervalFromScaled (20179803672362821/62500000000000000:ℚ) (1903771929781,1908455325546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781)⟩,⟨powerIntervalFromScaled (24865306060093429/62500000000000000:ℚ) (2586212234610,2591398244207), powerIntervalFromScaled (281924701990711971/500000000000000000:ℚ) (4314040445873,4319416118958)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24893436235642,24999752756646), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25908141199366,26023649464131)⟩,⟨powerIntervalFromScaled (189717391041798461/500000000000000000:ℚ) (2412527381667,2417614053853), powerIntervalFromScaled (562090691775507253/1000000000000000000:ℚ) (4294310997202,4299691279648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17912890050173,17961751237411), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18659016177416,18713480823147)⟩,⟨powerIntervalFromScaled (168926172322892747/1000000000000000000:ℚ) (735881122075,738730817336), powerIntervalFromScaled (159309918231651539/500000000000000000:ℚ) (1867055814925,1871702878405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816)⟩,⟨powerIntervalFromScaled (208463901024048461/500000000000000000:ℚ) (2770251509697,2775523925445), powerIntervalFromScaled (587822531544007253/1000000000000000000:ℚ) (4585823798048,4591122633287)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25908141199366,26023649464131), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26944469913447,27069559238425)⟩,⟨powerIntervalFromScaled (799818445986653/1953125000000000:ℚ) (2698206004532,2703446822259), powerIntervalFromScaled (7471009842036637/12500000000000000:ℚ) (4699110907777,4704370587212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18659016177416,18713480823147), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19421383554065,19481718727969)⟩,⟨powerIntervalFromScaled (2013790796033363/12500000000000000:ℚ) (686423822309,689153012397), powerIntervalFromScaled (4928210278903651/15625000000000000:ℚ) (1839483663149,1844102739976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659)⟩,⟨powerIntervalFromScaled (424809506751139/976562500000000:ℚ) (2948263069065,2953601798259), powerIntervalFromScaled (7635039408579137/12500000000000000:ℚ) (4851266518464,4856467261156)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26944469913447,27069559238425), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (219533495672237231/500000000000000000:ℚ) (2988746639688,2994098191394), powerIntervalFromScaled (63278164925119619/100000000000000000:ℚ) (5109540613894,5114625251183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19421383554065,19481718727969), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (15432148331750381/100000000000000000:ℚ) (644445779632,647068548433), powerIntervalFromScaled (156620822296862769/500000000000000000:ℚ) (1820996731252,1825596700595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (226033909619537231/500000000000000000:ℚ) (3119491280411,3124878748551), powerIntervalFromScaled (63278164925119619/100000000000000000:ℚ) (5109540613894,5114625251183)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T16Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T16Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1414356026345,1427281494025)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9562207107154657/20000000000000000:ℚ) (3386686131202,3392122095578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (120138137/321218400:ℚ) (1206960420652,1218889185756)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9562207107154657/20000000000000000:ℚ) (3386686131202,3392122095578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (321841982500,327027211729)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1414356026345,1427281494025), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046)⟩,⟨powerIntervalFromScaled (42199528276073547/200000000000000000:ℚ) (1019810478572,1023264983126), powerIntervalFromScaled (366085806910109753/500000000000000000:ℚ) (6329186330299,6333476118000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1206960420652,1218889185756), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (54534906701433547/200000000000000000:ℚ) (1485686209951,1489888216163), powerIntervalFromScaled (376455587194759753/500000000000000000:ℚ) (6593975982107,6598044664078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (321841982500,327027211729), powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537)⟩,⟨powerIntervalFromScaled (74852666146253547/200000000000000000:ℚ) (2364435156888,2369491101578), powerIntervalFromScaled (420711509102359753/500000000000000000:ℚ) (7762013310848,7764926691739)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3573780654385,3590925280611)⟩,⟨powerIntervalFromScaled (256373701436936957/500000000000000000:ℚ) (3752704282048,3758156404803), powerIntervalFromScaled (631298442505536511/1000000000000000000:ℚ) (5091977256451,5097070413066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (713423611/1284873600:ℚ) (2822586148060,2839241505731)⟩,⟨powerIntervalFromScaled (293957890180936957/500000000000000000:ℚ) (4586891245342,4592189730816), powerIntervalFromScaled (692891897776536511/1000000000000000000:ℚ) (5837274292832,5841930760467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1840073236737,1854618041758)⟩,⟨powerIntervalFromScaled (343189063379586957/500000000000000000:ℚ) (5756933443373,5761644100688), powerIntervalFromScaled (794173112495836511/1000000000000000000:ℚ) (7130936543961,7134509165490)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3573780654385,3590925280611), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3848314403473,3865445197719)⟩,⟨powerIntervalFromScaled (274444104925325717/500000000000000000:ℚ) (4147127694087,4152538084026), powerIntervalFromScaled (607721315985614249/1000000000000000000:ℚ) (4815393607084,4820608889925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2822586148060,2839241505731), powerIntervalFromScaled (2455702391/4282912000:ℚ) (3024395973325,3041265149856)⟩,⟨powerIntervalFromScaled (315653107318475717/500000000000000000:ℚ) (5092069239754,5097162351984), powerIntervalFromScaled (682840766618114249/1000000000000000000:ℚ) (5713452477241,5718191771630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1840073236737,1854618041758), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2066899997724,2082111703910)⟩,⟨powerIntervalFromScaled (363610779615775717/500000000000000000:ℚ) (6266499910560,6270839667699), powerIntervalFromScaled (781092057750414249/1000000000000000000:ℚ) (6959260176801,6962998130054)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3848314403473,3865445197719), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4133742777037,4150762630874)⟩,⟨powerIntervalFromScaled (68568988454274689/125000000000000000:ℚ) (4143399942807,4148810995978), powerIntervalFromScaled (151493303663436227/250000000000000000:ℚ) (4795083244606,4800306584474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2455702391/4282912000:ℚ) (3024395973325,3041265149856), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515)⟩,⟨powerIntervalFromScaled (79819746433762189/125000000000000000:ℚ) (5178124021135,5183174538035), powerIntervalFromScaled (172091264417136227/250000000000000000:ℚ) (5781402650760,5786096978368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2066899997724,2082111703910), powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526)⟩,⟨powerIntervalFromScaled (91407575508624689/125000000000000000:ℚ) (6317634585324,6321933650645), powerIntervalFromScaled (196028663807161227/250000000000000000:ℚ) (6998810428977,7002510843684)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4133742777037,4150762630874), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4280559547359,4297486231160)⟩,⟨powerIntervalFromScaled (34981675902168091/62500000000000000:ℚ) (4267614394678,4273000700384), powerIntervalFromScaled (294699923905552453/500000000000000000:ℚ) (4603890457379,4609183323302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515), powerIntervalFromScaled (1028855169/1713164800:ℚ) (3341130723142,3358210513341)⟩,⟨powerIntervalFromScaled (40852149138536841/62500000000000000:ℚ) (5358494441349,5363448849493), powerIntervalFromScaled (339703198159102453/500000000000000000:ℚ) (5671338033847,5676104598353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2433716710015,2449765882679)⟩,⟨powerIntervalFromScaled (46529928080174341/62500000000000000:ℚ) (6485900635717,6490061500610), powerIntervalFromScaled (385992932611202453/500000000000000000:ℚ) (6840539462867,6844388092679)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4280559547359,4297486231160), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4430120302542,4446928010445)⟩,⟨powerIntervalFromScaled (278398192785262809/500000000000000000:ℚ) (4235093012743,4240486321585), powerIntervalFromScaled (7326297588599617/12500000000000000:ℚ) (4566163218203,4571468429627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1028855169/1713164800:ℚ) (3341130723142,3358210513341), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3450465067556,3467584406775)⟩,⟨powerIntervalFromScaled (327365372968762809/500000000000000000:ℚ) (5371687544416,5376634566229), powerIntervalFromScaled (8500583618870867/12500000000000000:ℚ) (5679182190595,5683943710801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2433716710015,2449765882679), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391)⟩,⟨powerIntervalFromScaled (371774024737962809/500000000000000000:ℚ) (6474005670572,6478176519262), powerIntervalFromScaled (9634851135279617/12500000000000000:ℚ) (6824972123371,6828835040722)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4430120302542,4446928010445), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4582431625356,4599094054387)⟩,⟨powerIntervalFromScaled (553031538439311193/1000000000000000000:ℚ) (4193142015348,4198543811236), powerIntervalFromScaled (116390682935449861/200000000000000000:ℚ) (4518797745659,4524117802506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3450465067556,3467584406775), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3561684555551,3578827588222)⟩,⟨powerIntervalFromScaled (655058185055811193/1000000000000000000:ℚ) (5375629803690,5380574609065), powerIntervalFromScaled (135983787635169861/200000000000000000:ℚ) (5677616848280,5682379376384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2696136721439,2712624148191)⟩,⟨powerIntervalFromScaled (741678529058911193/1000000000000000000:ℚ) (6450135539443,6454326325399), powerIntervalFromScaled (153730480418969861/200000000000000000:ℚ) (6797242859984,6801131096716)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4582431625356,4599094054387), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4737500010492,4753990366258)⟩,⟨powerIntervalFromScaled (548415284366383643/1000000000000000000:ℚ) (4141885843380,4147297164517), powerIntervalFromScaled (576952046363700251/1000000000000000000:ℚ) (4461930115344,4467267023885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3561684555551,3578827588222), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3674793364348,3691943923347)⟩,⟨powerIntervalFromScaled (654619928657483643/1000000000000000000:ℚ) (5370353549443,5375301320292), powerIntervalFromScaled (679026753344200251/1000000000000000000:ℚ) (5666688703187,5671458249934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2696136721439,2712624148191), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000)⟩,⟨powerIntervalFromScaled (738872722492183643/1000000000000000000:ℚ) (6414363603925,6418584023071), powerIntervalFromScaled (765581536755400251/1000000000000000000:ℚ) (6757434564733,6761358857264)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4737500010492,4753990366258), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4895331867079,4911622869321)⟩,⟨powerIntervalFromScaled (135737696705900363/250000000000000000:ℚ) (4081471419854,4086892761082), powerIntervalFromScaled (11422065071674861/20000000000000000:ℚ) (4395718615886,4401073791721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3674793364348,3691943923347), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3789795619477,3806937229420)⟩,⟨powerIntervalFromScaled (163354837703425363/250000000000000000:ℚ) (5355908013610,5360863864165), powerIntervalFromScaled (13547478363962861/20000000000000000:ℚ) (5646461272836,5651243728368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2972977597677,2989798420574)⟩,⟨powerIntervalFromScaled (183783307924575363/250000000000000000:ℚ) (6366786503944,6371045877805), powerIntervalFromScaled (15231568506864861/20000000000000000:ℚ) (6705653311622,6709623984643)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4895331867079,4911622869321), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5055933521102,5071997409103)⟩,⟨powerIntervalFromScaled (134160343564440583/250000000000000000:ℚ) (4012068476388,4017499692571), powerIntervalFromScaled (282205389486012091/500000000000000000:ℚ) (4320344080291,4325718252471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3789795619477,3806937229420), powerIntervalFromScaled (331943657/513949440:ℚ) (3906695396151,3923811276607)⟩,⟨powerIntervalFromScaled (162864996876840583/250000000000000000:ℚ) (5332359287368,5337328185516), powerIntervalFromScaled (337482201866112091/500000000000000000:ℚ) (5617014888782,5621815944629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2972977597677,2989798420574), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264)⟩,⟨powerIntervalFromScaled (182615709535415583/250000000000000000:ℚ) (6307524310772,6311831470363), powerIntervalFromScaled (378323102956112091/500000000000000000:ℚ) (6642028528330,6646055379340)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (17/64:ℚ) (578333349965,586051183646)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5055933521102,5071997409103), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5219311217718,5235119755562)⟩,⟨powerIntervalFromScaled (529490554843311359/1000000000000000000:ℚ) (3933869976216,3939310186716), powerIntervalFromScaled (111375714869519383/200000000000000000:ℚ) (4236010309623,4241403425989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3906695396151,3923811276607), powerIntervalFromScaled (5610017971/8565824000:ℚ) (4025496720580,4042569789210)⟩,⟨powerIntervalFromScaled (648745551478511359/1000000000000000000:ℚ) (5299790332223,5304777021923), powerIntervalFromScaled (134360477368539383/200000000000000000:ℚ) (5578446744140,5583271816363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3264338044844,3281380135167)⟩,⟨powerIntervalFromScaled (724864516882811359/1000000000000000000:ℚ) (6236720756573,6241083927054), powerIntervalFromScaled (150157648244499383/200000000000000000:ℚ) (6566713244280,6570805428970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (578333349965,586051183646), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5219311217718,5235119755562), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5385471123464,5400995605176)⟩,⟨powerIntervalFromScaled (260751016776912113/500000000000000000:ℚ) (3847092642037,3852540136385), powerIntervalFromScaled (548510821675450551/1000000000000000000:ℚ) (4142944597540,4148355731385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (4025496720580,4042569789210), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860)⟩,⟨powerIntervalFromScaled (322639974692712113/500000000000000000:ℚ) (5258301046664,5263309971453), powerIntervalFromScaled (667892271389250551/1000000000000000000:ℚ) (5530870999265,5535725152809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3264338044844,3281380135167), powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715)⟩,⟨powerIntervalFromScaled (359170726499962113/500000000000000000:ℚ) (6154543545039,6158970231131), powerIntervalFromScaled (744008138962850551/1000000000000000000:ℚ) (6479884420648,6484050339168)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (15/64:ℚ) (441885003486,448342748693)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5385471123464,5400995605176), powerIntervalFromScaled (15638952979/20557977600:ℚ) (5554419328387,5569630582934)⟩,⟨powerIntervalFromScaled (256339866032498207/500000000000000000:ℚ) (3751977599511,3757429744371), powerIntervalFromScaled (269655978847743633/500000000000000000:ℚ) (4041398366644,4046825624816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4268819880074,4285754885654)⟩,⟨powerIntervalFromScaled (320533650896498207/500000000000000000:ℚ) (5208008391745,5213043619373), powerIntervalFromScaled (331619356459093633/500000000000000000:ℚ) (5474418950679,5479306824958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3570313105834,3587457294741)⟩,⟨powerIntervalFromScaled (355448530442148207/500000000000000000:ℚ) (6061184749325,6065681621538), powerIntervalFromScaled (368154887844243633/500000000000000000:ℚ) (6381743369790,6385990553939)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (441885003486,448342748693), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (15638952979/20557977600:ℚ) (5554419328387,5569630582934), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5726161848074,5741030244247)⟩,⟨powerIntervalFromScaled (503027812147939083/1000000000000000000:ℚ) (3648791150076,3654244297681), powerIntervalFromScaled (21171468124944969/40000000000000000:ℚ) (3931647930612,3937088363265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4268819880074,4285754885654), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4393349533686,4410188699258)⟩,⟨powerIntervalFromScaled (636111966646839083/1000000000000000000:ℚ) (5149046580536,5154111728786), powerIntervalFromScaled (26313865918196969/40000000000000000:ℚ) (5409239270484,5414165006287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3570313105834,3587457294741), powerIntervalFromScaled (649651937/1027898880:ℚ) (3728809886245,3745958295068)⟩,⟨powerIntervalFromScaled (702535007065839083/1000000000000000000:ℚ) (5956861305555,5961434087262), powerIntervalFromScaled (29107893015156969/40000000000000000:ℚ) (6272516274172,6276851275584)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5726161848074,5741030244247), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6078053533446,6092145502244)⟩,⟨powerIntervalFromScaled (237428080435666341/500000000000000000:ℚ) (3352917446572,3358349059205), powerIntervalFromScaled (524231820066497189/1000000000000000000:ℚ) (3876676276342,3882121609989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4393349533686,4410188699258), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4648164201556,4664756619701)⟩,⟨powerIntervalFromScaled (308797524562816341/500000000000000000:ℚ) (4930623553569,4935790739620), powerIntervalFromScaled (657513051505297189/1000000000000000000:ℚ) (5405214905542,5410142941048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3728809886245,3745958295068), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4056877750025,4073936768396)⟩,⟨powerIntervalFromScaled (338338517128066341/500000000000000000:ℚ) (5637939699407,5642727561164), powerIntervalFromScaled (723967016249397189/1000000000000000000:ℚ) (6225393508451,6229765529587)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6078053533446,6092145502244), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6815625543845,6827789350742)⟩,⟨powerIntervalFromScaled (206774218294138609/500000000000000000:ℚ) (2737367486185,2742625828377), powerIntervalFromScaled (253492968646310807/500000000000000000:ℚ) (3690995672786,3696448925833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4648164201556,4664756619701), powerIntervalFromScaled (157715779/214145600:ℚ) (5180919904950,5196790608886)⟩,⟨powerIntervalFromScaled (288324155386938609/500000000000000000:ℚ) (4458483909807,4463821805214), powerIntervalFromScaled (324987435240810807/500000000000000000:ℚ) (5314532350214,5319511023341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4056877750025,4073936768396), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238)⟩,⟨powerIntervalFromScaled (309459787969338609/500000000000000000:ℚ) (4946147143119,4951307542807), powerIntervalFromScaled (354551757817360807/500000000000000000:ℚ) (6038760246561,6043273661475)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6815625543845,6827789350742), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (223063722807862769/500000000000000000:ℚ) (3059529949846,3064901975201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5180919904950,5196790608886), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (304799004752612769/500000000000000000:ℚ) (4837228427112,4842434906716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (325964416861912769/500000000000000000:ℚ) (5337991135812,5342956927515)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12193734828114,12205041333519)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895)⟩,⟨powerIntervalFromScaled (447202017221/2000000000000:ℚ) (1110425772679,1114046742800), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292)⟩,⟨powerIntervalFromScaled (258468918677/2500000000000:ℚ) (358046550126,359816842415), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12193734828114,12205041333519), powerIntervalFromScaled (894817157/755808000:ℚ) (14351947290063,14376198439810)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (252681787428250551/1000000000000000000:ℚ) (1328626420698,1332604742406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10575086722519,10577850236717)⟩,⟨powerIntervalFromScaled (127153032881049449/1000000000000000000:ℚ) (485051452326,487230539437), powerIntervalFromScaled (22641339880781909/62500000000000000:ℚ) (2254019509727,2258999371091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12559144204522,12572524111411)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (15108532538544409/62500000000000000:ℚ) (1245043277450,1248891519602)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14351947290063,14376198439810), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15501521083517,15533306613771)⟩,⟨powerIntervalFromScaled (57623729314425717/500000000000000000:ℚ) (419895613192,421872120495), powerIntervalFromScaled (72188829094536227/250000000000000000:ℚ) (1615999413073,1620368174679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10575086722519,10577850236717), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11390361688027,11397292885124)⟩,⟨powerIntervalFromScaled (31211514121638773/250000000000000000:ℚ) (472193577714,474333776976), powerIntervalFromScaled (131219299062774283/500000000000000000:ℚ) (1404576281325,1408666021453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12559144204522,12572524111411), powerIntervalFromScaled (14941994551/12848736000:ℚ) (13812525066390,13833388083155)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29690865829136227/250000000000000000:ℚ) (438825305597,440862121038)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15501521083517,15533306613771), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131)⟩,⟨powerIntervalFromScaled (83306019643336957/500000000000000000:ℚ) (721136989643,723951292042), powerIntervalFromScaled (355480424654336511/1000000000000000000:ℚ) (2192383274215,2197317201477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11390361688027,11397292885124), powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357)⟩,⟨powerIntervalFromScaled (93412502623063489/1000000000000000000:ℚ) (308521796856,310115601516), powerIntervalFromScaled (122251950131163043/500000000000000000:ℚ) (1266012606280,1269894243880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/12848736000:ℚ) (13812525066390,13833388083155), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (197526208825536511/1000000000000000000:ℚ) (925715221869,928984189691)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17314638026068,17359111718030)⟩,⟨powerIntervalFromScaled (250856684351259007/1000000000000000000:ℚ) (1314569255873,1318526260030), powerIntervalFromScaled (177069194128859753/500000000000000000:ℚ) (2180249456881,2185174041105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12673937373857,12687979022124)⟩,⟨powerIntervalFromScaled (56487440666440247/500000000000000000:ℚ) (407802673390,409739993369), powerIntervalFromScaled (195186117746740993/1000000000000000000:ℚ) (909668180358,912904127604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (31832944913/25697472000:ℚ) (15812150184247,15846041711835)⟩,⟨powerIntervalFromScaled (93977811721259007/1000000000000000000:ℚ) (311265238195,312869112475), powerIntervalFromScaled (101415693819109753/500000000000000000:ℚ) (962424224635,965767188572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17314638026068,17359111718030), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17942793616009,17991876606418)⟩,⟨powerIntervalFromScaled (274579783228876459/1000000000000000000:ℚ) (1500942812893,1505165191025), powerIntervalFromScaled (191020863461529293/500000000000000000:ℚ) (2436887454761,2441989147322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12673937373857,12687979022124), powerIntervalFromScaled (429003239/377904000:ℚ) (13118048619083,13134696043254)⟩,⟨powerIntervalFromScaled (51838164696670707/500000000000000000:ℚ) (359514834412,361290196215), powerIntervalFromScaled (189490281992223541/1000000000000000000:ℚ) (870985142580,874139748308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/25697472000:ℚ) (15812150184247,15846041711835), powerIntervalFromScaled (649651937/513949440:ℚ) (16510762436776,16549494467697)⟩,⟨powerIntervalFromScaled (124330999046776459/1000000000000000000:ℚ) (469337975856,471469468423), powerIntervalFromScaled (118901756525479293/500000000000000000:ℚ) (1215434262110,1219234454957)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17942793616009,17991876606418), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18582887518070,18636773900850)⟩,⟨powerIntervalFromScaled (580108009715373/1953125000000000:ℚ) (1684278042456,1688727869764), powerIntervalFromScaled (408681996613796429/1000000000000000000:ℚ) (2690233328464,2695470475678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13118048619083,13134696043254), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13570317021381,13589690717559)⟩,⟨powerIntervalFromScaled (96026321715303571/1000000000000000000:ℚ) (321271158337,322911456364), powerIntervalFromScaled (2897799979973891/15625000000000000:ℚ) (843933777320,847029991322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16510762436776,16549494467697), powerIntervalFromScaled (649651937/503872000:ℚ) (17225486487055,17269314604022)⟩,⟨powerIntervalFromScaled (4806630720342843/31250000000000000:ℚ) (641327503517,643942208103), powerIntervalFromScaled (271936066930996429/1000000000000000000:ℚ) (1479786180142,1483980245949)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18582887518070,18636773900850), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18907419916422,18963781543520)⟩,⟨powerIntervalFromScaled (67979852423148569/200000000000000000:ℚ) (2052839512573,2057659836908), powerIntervalFromScaled (80207131810452601/200000000000000000:ℚ) (2616703297245,2621904927969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13570317021381,13589690717559), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13799515825096,13820298338303)⟩,⟨powerIntervalFromScaled (22662532293887399/200000000000000000:ℚ) (409592954683,411536109323), powerIntervalFromScaled (32271557510631431/200000000000000000:ℚ) (688015637479,690748786544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/503872000:ℚ) (17225486487055,17269314604022), powerIntervalFromScaled (66914149511/51394944000:ℚ) (17588904444744,17635377688067)⟩,⟨powerIntervalFromScaled (40831831802848569/200000000000000000:ℚ) (971682573251,975043868344), powerIntervalFromScaled (53639054701392601/200000000000000000:ℚ) (1450014028437,1454167490993)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18907419916422,18963781543520), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19234947141163,19293833447894)⟩,⟨powerIntervalFromScaled (350600416616388077/1000000000000000000:ℚ) (2148364437941,2153263992095), powerIntervalFromScaled (206462144276967309/500000000000000000:ℚ) (2731307704331,2736563389414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13799515825096,13820298338303), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14030760689821,14052982735778)⟩,⟨powerIntervalFromScaled (55580391328832691/500000000000000000:ℚ) (398230560108,400136484404), powerIntervalFromScaled (160189992516211923/1000000000000000000:ℚ) (680721819264,683436782922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66914149511/51394944000:ℚ) (17588904444744,17635377688067), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366)⟩,⟨powerIntervalFromScaled (218748869448588077/1000000000000000000:ℚ) (1075249583772,1078807287822), powerIntervalFromScaled (142048012550567309/500000000000000000:ℚ) (1577883896928,1582205555171)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19234947141163,19293833447894), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19565472559070,19626933280925)⟩,⟨powerIntervalFromScaled (72194434432172449/200000000000000000:ℚ) (2242258829581,2247230121359), powerIntervalFromScaled (424485741969256177/1000000000000000000:ℚ) (2844247356325,2849549335495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14030760689821,14052982735778), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14264053841260,14287746330556)⟩,⟨powerIntervalFromScaled (109432953067643823/1000000000000000000:ℚ) (389181253706,391057182758), powerIntervalFromScaled (31889294594667551/200000000000000000:ℚ) (676090860290,678794217595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366), powerIntervalFromScaled (4547563559/3426329600:ℚ) (18327879829903,18379839940945)⟩,⟨powerIntervalFromScaled (46622832957032449/200000000000000000:ℚ) (1180429356458,1184171360871), powerIntervalFromScaled (299776407971256177/1000000000000000000:ℚ) (1707301725264,1711777954141)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19565472559070,19626933280925), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19898999513854,19963084684733)⟩,⟨powerIntervalFromScaled (185506343726035397/500000000000000000:ℚ) (2334363889097,2339399885491), powerIntervalFromScaled (435717978718181591/1000000000000000000:ℚ) (2955356729264,2960697764461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14264053841260,14287746330556), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14499397490357,14524591527351)⟩,⟨powerIntervalFromScaled (108131337020018409/1000000000000000000:ℚ) (382408092632,384261366814), powerIntervalFromScaled (79564592164464603/500000000000000000:ℚ) (674117717507,676816115326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3426329600:ℚ) (18327879829903,18379839940945), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18703448162010,18758250983304)⟩,⟨powerIntervalFromScaled (123626707267685397/500000000000000000:ℚ) (1286956691621,1290871170084), powerIntervalFromScaled (315234608575281591/1000000000000000000:ℚ) (1838021820019,1842639396001)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19898999513854,19963084684733), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20235531326502,20302291276973)⟩,⟨powerIntervalFromScaled (5948752564207529/15625000000000000:ℚ) (2424528635219,2429622752690), powerIntervalFromScaled (111654751588413739/250000000000000000:ℚ) (3064477618390,3069850983441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14499397490357,14524591527351), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14736793833510,14763520715231)⟩,⟨powerIntervalFromScaled (26814512455136261/250000000000000000:ℚ) (377885088123,379723134664), powerIntervalFromScaled (4976251195013067/31250000000000000:ℚ) (674806882922,677507013928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18703448162010,18758250983304), powerIntervalFromScaled (69512757259/51394944000:ℚ) (19083077449207,19140789805273)⟩,⟨powerIntervalFromScaled (4080703576951279/15625000000000000:ℚ) (1394586340424,1398661780573), powerIntervalFromScaled (82617214795913739/250000000000000000:ℚ) (1969813849726,1974559967518)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376), powerIntervalFromScaled (87/128:ℚ) (4359783851002,4376650483887)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20235531326502,20302291276973), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20404925086200,20473041392669)⟩,⟨powerIntervalFromScaled (402312634232746897/1000000000000000000:ℚ) (2628937977443,2634145727841), powerIntervalFromScaled (440035352485796409/1000000000000000000:ℚ) (2998423515974,3003778011935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14736793833510,14763520715231), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14856262447804,14883767548191)⟩,⟨powerIntervalFromScaled (118892031962003591/1000000000000000000:ℚ) (439522525163,441561538381), powerIntervalFromScaled (147561115066453103/1000000000000000000:ℚ) (603449669517,605964586259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69512757259/51394944000:ℚ) (19083077449207,19140789805273), powerIntervalFromScaled (27935033291/20557977600:ℚ) (19274416622006,19333608953540)⟩,⟨powerIntervalFromScaled (287067246503246897/1000000000000000000:ℚ) (1602156634221,1606508444703), powerIntervalFromScaled (326092108572896409/1000000000000000000:ℚ) (1931653427874,1936363711179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4359783851002,4376650483887), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20404925086200,20473041392669), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20575071295603,20644556651187)⟩,⟨powerIntervalFromScaled (50879027586121327/125000000000000000:ℚ) (2674313617735,2679543330860), powerIntervalFromScaled (222558600012527731/500000000000000000:ℚ) (3049369599718,3054738836731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14856262447804,14883767548191), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14976245052773,15004536267849)⟩,⟨powerIntervalFromScaled (59442419154372269/500000000000000000:ℚ) (439483505131,441522395393), powerIntervalFromScaled (18479255393828673/125000000000000000:ℚ) (605088072780,607607377357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/20557977600:ℚ) (19274416622006,19333608953540), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838)⟩,⟨powerIntervalFromScaled (36747671783696327/125000000000000000:ℚ) (1659094530256,1663514944579), powerIntervalFromScaled (166703878695077731/500000000000000000:ℚ) (1995570839237,2000340523185)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (89/128:ℚ) (4578119024787,4594785894648)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20575071295603,20644556651187), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20745970363590,20816837498008)⟩,⟨powerIntervalFromScaled (51458464875842461/125000000000000000:ℚ) (2719120796028,2724371076993), powerIntervalFromScaled (90023000810572027/200000000000000000:ℚ) (3099738951143,3105121522391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14976245052773,15004536267849), powerIntervalFromScaled (48865293/40309760:ℚ) (15096741918965,15125827168537)⟩,⟨powerIntervalFromScaled (23797205778847973/200000000000000000:ℚ) (440032487552,442073107232), powerIntervalFromScaled (18526863159532539/125000000000000000:ℚ) (607376773563,609902196522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838), powerIntervalFromScaled (140974470329/102789888000:ℚ) (19660147344623,19722350339230)⟩,⟨powerIntervalFromScaled (37604736598992461/125000000000000000:ℚ) (1716179444711,1720665730448), powerIntervalFromScaled (68133257635012027/200000000000000000:ℚ) (2059640306259,2064466485614)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4578119024787,4594785894648), powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20745970363590,20816837498008), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20917622697677,20989884377150)⟩,⟨powerIntervalFromScaled (416218917814888487/1000000000000000000:ℚ) (2763343118483,2768612625837), powerIntervalFromScaled (455028533408794797/1000000000000000000:ℚ) (3149514400370,3154908957178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15096741918965,15125827168537), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15217753316058,15247640543650)⟩,⟨powerIntervalFromScaled (119195849941205203/1000000000000000000:ℚ) (441171510666,443215715281), powerIntervalFromScaled (148703926647611513/1000000000000000000:ℚ) (610319463349,612852734182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140974470329/102789888000:ℚ) (19660147344623,19722350339230), powerIntervalFromScaled (70812061133/51394944000:ℚ) (19854540213952,19918274013948)⟩,⟨powerIntervalFromScaled (307636615918188487/1000000000000000000:ℚ) (1773386743848,1777936216903), powerIntervalFromScaled (347867497088594797/1000000000000000000:ℚ) (2123837379631,2128717202949)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777), powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20917622697677,20989884377150), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21090028704035,21163697731178)⟩,⟨powerIntervalFromScaled (420685608031612577/1000000000000000000:ℚ) (2806964581102,2812252026040), powerIntervalFromScaled (459857559435636551/1000000000000000000:ℚ) (3198679158274,3204084409315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15217753316058,15247640543650), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15339279512864,15369976685653)⟩,⟨powerIntervalFromScaled (119514545116863449/1000000000000000000:ℚ) (442903354703,444953001714), powerIntervalFromScaled (149301330130287423/1000000000000000000:ℚ) (613920483697,616463329449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (19854540213952,19918274013948), powerIntervalFromScaled (47424591401/34263296000:ℚ) (20049952297280,20115233963421)⟩,⟨powerIntervalFromScaled (314377359659112577/1000000000000000000:ℚ) (1830692504288,1835302529389), powerIntervalFromScaled (355011182659936551/1000000000000000000:ℚ) (2188138256168,2193068926116)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21090028704035,21163697731178), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21263188787491,21338278001213)⟩,⟨powerIntervalFromScaled (425067582817214197/1000000000000000000:ℚ) (2849969560729,2855273706288), powerIntervalFromScaled (116150463981587913/250000000000000000:ℚ) (3247216807967,3252631518461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15339279512864,15369976685653), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15461320777334,15492835886086)⟩,⟨powerIntervalFromScaled (29985588896587087/250000000000000000:ℚ) (445231544219,447288491820), powerIntervalFromScaled (150007336299885803/1000000000000000000:ℚ) (618184825220,620738969070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47424591401/34263296000:ℚ) (20049952297280,20115233963421), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20246384247862,20313230899300)⟩,⟨powerIntervalFromScaled (321059942141714197/1000000000000000000:ℚ) (1888073474524,1892741465624), powerIntervalFromScaled (90524286433762913/250000000000000000:ℚ) (2252519746244,2257498519854)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21263188787491,21338278001213), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21437103351542,21513625626942)⟩,⟨powerIntervalFromScaled (13417644922653819/31250000000000000:ℚ) (2892342806545,2897662466779), powerIntervalFromScaled (469261199071643001/1000000000000000000:ℚ) (3295111296762,3300534287651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15461320777334,15492835886086), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15583877376568,15616218435571)⟩,⟨powerIntervalFromScaled (120479520065456999/1000000000000000000:ℚ) (448160348523,450226454402), powerIntervalFromScaled (2356596304543403/15625000000000000:ℚ) (623118125256,625685285078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20246384247862,20313230899300), powerIntervalFromScaled (8445475181/6046464000:ℚ) (20443836716394,20512265530475)⟩,⟨powerIntervalFromScaled (5120065368156597/15625000000000000:ℚ) (1945507039645,1950230460248), powerIntervalFromScaled (369125189424943001/1000000000000000000:ℚ) (2316959243789,2321983432641)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21437103351542,21513625626942), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21611772798364,21689741046630)⟩,⟨powerIntervalFromScaled (216788284827972017/500000000000000000:ℚ) (2934069432077,2939403471223), powerIntervalFromScaled (473835367409727481/1000000000000000000:ℚ) (3342346928590,3347777075703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15583877376568,15616218435571), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15706949576816,15740124623819)⟩,⟨powerIntervalFromScaled (121126274871372519/1000000000000000000:ℚ) (451694780217,453771900299), powerIntervalFromScaled (75873013920727983/500000000000000000:ℚ) (628726664263,631308551167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6046464000:ℚ) (20443836716394,20512265530475), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20642310351032,20712338563106)⟩,⟨powerIntervalFromScaled (167124953070572017/500000000000000000:ℚ) (2002971188977,2007747552385), powerIntervalFromScaled (376095119057327481/1000000000000000000:ℚ) (2381434698622,2386501668973)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21611772798364,21689741046630), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21787197528823,21866624697129)⟩,⟨powerIntervalFromScaled (109425794703758131/250000000000000000:ℚ) (2975134907669,2980482239301), powerIntervalFromScaled (478324141777166521/1000000000000000000:ℚ) (3388908356841,3394344590046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15706949576816,15740124623819), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15830537643488,15864554739635)⟩,⟨powerIntervalFromScaled (121882853972233479/1000000000000000000:ℚ) (455840591889,457930579045), powerIntervalFromScaled (38194785834941869/250000000000000000:ℚ) (635017361009,637615677850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20642310351032,20712338563106), powerIntervalFromScaled (144872381951/102789888000:ℚ) (20841805797417,20913450700641)⟩,⟨powerIntervalFromScaled (85189233520458131/250000000000000000:ℚ) (2060444486307,2065271355803), powerIntervalFromScaled (383006742128366521/1000000000000000000:ℚ) (2445924590852,2451031763715)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21787197528823,21866624697129), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21963377942480,22044277013888)⟩,⟨powerIntervalFromScaled (88348853333453547/200000000000000000:ℚ) (3015525053384,3020884639544), powerIntervalFromScaled (241363652631138789/500000000000000000:ℚ) (3434780577610,3440221879954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15830537643488,15864554739635), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15954641841157,15989509070925)⟩,⟨powerIntervalFromScaled (61374744517011211/500000000000000000:ℚ) (460604271031,462708973751), powerIntervalFromScaled (30784344373246453/200000000000000000:ℚ) (641997766587,644614206445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144872381951/102789888000:ℚ) (20841805797417,20913450700641), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838)⟩,⟨powerIntervalFromScaled (69441018705333547/200000000000000000:ℚ) (2117906042435,2122781031410), powerIntervalFromScaled (194929934128638789/500000000000000000:ℚ) (2510407907196,2515552758366)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21963377942480,22044277013888), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22140314437603,22222698430961)⟩,⟨powerIntervalFromScaled (1782798547583721/4000000000000000:ℚ) (3055226032300,3060596882628), powerIntervalFromScaled (9740892863164657/20000000000000000:ℚ) (3479948923304,3485394330138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15954641841157,15989509070925), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16079262433564,16114987904702)⟩,⟨powerIntervalFromScaled (2474528189353343/20000000000000000:ℚ) (465993033244,468114294283), powerIntervalFromScaled (620695892945479/4000000000000000:ℚ) (649676057329,652312301965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838), powerIntervalFromScaled (1948955811/1370531840:ℚ) (21243864695519,21318795090791)⟩,⟨powerIntervalFromScaled (1414376850067721/4000000000000000:ℚ) (2175335489831,2180256261852), powerIntervalFromScaled (7933086182824657/20000000000000000:ℚ) (2574864118992,2580044179034)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22140314437603,22222698430961), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22318007411175,22401889381020)⟩,⟨powerIntervalFromScaled (89913819032462991/200000000000000000:ℚ) (3094224344204,3099605515050), powerIntervalFromScaled (98255188583872889/200000000000000000:ℚ) (3524399056617,3529847654713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16079262433564,16114987904702), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16204399683628,16240991527091)⟩,⟨powerIntervalFromScaled (24962768494707111/200000000000000000:ℚ) (472014813836,474154468803), powerIntervalFromScaled (31307221048317009/200000000000000000:ℚ) (658061026687,660718744963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/1370531840:ℚ) (21243864695519,21318795090791), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21446429426117,21523028736951)⟩,⟨powerIntervalFromScaled (71984824190782991/200000000000000000:ℚ) (2232712959182,2237677228019), powerIntervalFromScaled (80677975702492889/200000000000000000:ℚ) (2639273161783,2644486015980)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22318007411175,22401889381020), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22496457258904,22581850295363)⟩,⟨powerIntervalFromScaled (18134097962655411/40000000000000000:ℚ) (3132506819638,3137897413166), powerIntervalFromScaled (247710497058935851/500000000000000000:ℚ) (3568116964825,3573567891482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16204399683628,16240991527091), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16330053853446,16367520223336)⟩,⟨powerIntervalFromScaled (63006006542414149/500000000000000000:ℚ) (478678257891,480838133814), powerIntervalFromScaled (6320332947532589/40000000000000000:ℚ) (667162076141,669842922409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21446429426117,21523028736951), powerIntervalFromScaled (147470989699/102789888000:ℚ) (21650018526262,21728304275143)⟩,⟨powerIntervalFromScaled (14647786022423411/40000000000000000:ℚ) (2290019057671,2295024587269), powerIntervalFromScaled (205033196047935851/500000000000000000:ℚ) (2703615416305,2708858704567)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22496457258904,22581850295363), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22675664375233,22762581603923)⟩,⟨powerIntervalFromScaled (457049508108416793/1000000000000000000:ℚ) (3170060614274,3175459777551), powerIntervalFromScaled (499479588401643433/1000000000000000000:ℚ) (3611088954396,3616541396532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16330053853446,16367520223336), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16456225204303,16494574277806)⟩,⟨powerIntervalFromScaled (127321144210056567/1000000000000000000:ℚ) (485992708951,488174622777), powerIntervalFromScaled (159590832437383207/1000000000000000000:ℚ) (676989205236,679694817692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (21650018526262,21728304275143), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21854632629315,21934622395595)⟩,⟨powerIntervalFromScaled (372405634844216793/1000000000000000000:ℚ) (2347234848788,2352279453215), powerIntervalFromScaled (416683667568843433/1000000000000000000:ℚ) (2767871690786,2773143107530)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22675664375233,22762581603923), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22855629153342,22944083735275)⟩,⟨powerIntervalFromScaled (92132016730443927/200000000000000000:ℚ) (3206873203620,3212280127699), powerIntervalFromScaled (503451519453458931/1000000000000000000:ℚ) (3653301645889,3658754839128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16456225204303,16494574277806), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16582913996676,16622153974000)⟩,⟨powerIntervalFromScaled (128741456674041069/1000000000000000000:ℚ) (493968196397,496173953462), powerIntervalFromScaled (32256766688156073/200000000000000000:ℚ) (687553000792,690284999805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21854632629315,21934622395595), powerIntervalFromScaled (148770293573/102789888000:ℚ) (22060272366246,22141983785953)⟩,⟨powerIntervalFromScaled (75711381812083927/200000000000000000:ℚ) (2404341833582,2409423376922), powerIntervalFromScaled (423241524521258931/1000000000000000000:ℚ) (2832023204412,2837320498409)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22855629153342,22944083735275), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23036351985168,23126357116653)⟩,⟨powerIntervalFromScaled (232091994444400657/500000000000000000:ℚ) (3242932378011,3248346297007), powerIntervalFromScaled (507336582952429437/1000000000000000000:ℚ) (3694741969152,3700195196895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16582913996676,16622153974000), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16710120490236,16750259594553)⟩,⟨powerIntervalFromScaled (130273169257570563/1000000000000000000:ℚ) (502615421682,504846814120), powerIntervalFromScaled (81543763388899343/500000000000000000:ℚ) (698864625402,701624611795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (22060272366246,22141983785953), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22266938365647,22350389131305)⟩,⟨powerIntervalFromScaled (192324155089600657/500000000000000000:ℚ) (2461321933198,2466438329427), powerIntervalFromScaled (429739784417629437/1000000000000000000:ℚ) (2896051571881,2901372546078)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23036351985168,23126357116653), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23217833261401,23309402173949)⟩,⟨powerIntervalFromScaled (233810519400914787/500000000000000000:ℚ) (3278226237900,3283646428046), powerIntervalFromScaled (511134576534541759/1000000000000000000:ℚ) (3735397158748,3740849751245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16710120490236,16750259594553), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16837844943860,16878891421242)⟩,⟨powerIntervalFromScaled (131916498736158241/1000000000000000000:ℚ) (511945743529,514204548633), powerIntervalFromScaled (82501055345685213/500000000000000000:ℚ) (710935805289,713725358595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22266938365647,22350389131305), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22474631253753,22559839114199)⟩,⟨powerIntervalFromScaled (195339838424864787/500000000000000000:ℚ) (2518157472576,2523306685398), powerIntervalFromScaled (436178270559541759/1000000000000000000:ℚ) (2959938788950,2965281300265)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23217833261401,23309402173949), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23400073371503,23493219331731)⟩,⟨powerIntervalFromScaled (235485525066475307/500000000000000000:ℚ) (3312743189397,3318168968102), powerIntervalFromScaled (10296905995126847/20000000000000000:ℚ) (3775254749668,3780706083068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16837844943860,16878891421242), powerIntervalFromScaled (548302621/428291200:ℚ) (16966087615631,17008049734993)⟩,⟨powerIntervalFromScaled (2673433198349153/20000000000000000:ℚ) (521971162223,524259140760), powerIntervalFromScaled (83513890810574693/500000000000000000:ℚ) (723778817582,726599494266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22474631253753,22559839114199), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668)⟩,⟨powerIntervalFromScaled (198325424684075307/500000000000000000:ℚ) (2574831165250,2580011207907), powerIntervalFromScaled (8851136161000847/20000000000000000:ℚ) (3023667218898,3029029177992)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23400073371503,23493219331731), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23583072703709,23677809013246)⟩,⟨powerIntervalFromScaled (474233841349971157/1000000000000000000:ℚ) (3346471940086,3351902664984), powerIntervalFromScaled (518468554058136307/1000000000000000000:ℚ) (3814302573249,3819752068655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16966087615631,17008049734993), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17094848762844,17137734815883)⟩,⟨powerIntervalFromScaled (135538865678163693/1000000000000000000:ℚ) (532704303144,535023197616), powerIntervalFromScaled (169164734237228843/1000000000000000000:ℚ) (737406477131,740259808775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668), powerIntervalFromScaled (151368901321/102789888000:ℚ) (22893100189360,22981875710246)⟩,⟨powerIntervalFromScaled (402561669646071157/1000000000000000000:ℚ) (2631326099129,2636535034189), powerIntervalFromScaled (448875223758136307/1000000000000000000:ℚ) (3087219579818,3092598950847)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23583072703709,23677809013246), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23766831645042,23863171640432)⟩,⟨powerIntervalFromScaled (477409232613466057/1000000000000000000:ℚ) (3379401495061,3384836563040), powerIntervalFromScaled (522004142729101291/1000000000000000000:ℚ) (3852528753342,3857975875846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17094848762844,17137734815883), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17224128642014,17267946943149)⟩,⟨powerIntervalFromScaled (137518326999198709/1000000000000000000:ℚ) (544158399655,546509932508), powerIntervalFromScaled (171413161473033943/1000000000000000000:ℚ) (751832122922,754719614379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (22893100189360,22981875710246), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23103877477721,23194463675989)⟩,⟨powerIntervalFromScaled (408411981178566057/1000000000000000000:ℚ) (2687625723174,2692861662287), powerIntervalFromScaled (455133346284801291/1000000000000000000:ℚ) (3150578932691,3155973733034)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23766831645042,23863171640432), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23951350581313,24049307633925)⟩,⟨powerIntervalFromScaled (480497045746477441/1000000000000000000:ℚ) (3411521153207,3416959999444), powerIntervalFromScaled (32840741929557273/62500000000000000:ℚ) (3889921702670,3895365960387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17224128642014,17267946943149), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17353927508877,17398686395192)⟩,⟨powerIntervalFromScaled (8725640812523977/62500000000000000:ℚ) (556347275470,558733147256), powerIntervalFromScaled (173773254556322559/1000000000000000000:ℚ) (767069604155,769992731672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23103877477721,23194463675989), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23315684136548,23408098984494)⟩,⟨powerIntervalFromScaled (414201629014377441/1000000000000000000:ℚ) (2743713834917,2748974938562), powerIntervalFromScaled (28833187870613523/62500000000000000:ℚ) (3213728670172,3219136970146)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23951350581313,24049307633925), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24136629897137,24236217413069)⟩,⟨powerIntervalFromScaled (120874276050932193/250000000000000000:ℚ) (3442820503686,3448262600668), powerIntervalFromScaled (26440577268740927/50000000000000000:ℚ) (3926470119414,3931911062507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17353927508877,17398686395192), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17484245618399,17529953449581)⟩,⟨powerIntervalFromScaled (7090742548699073/50000000000000000:ℚ) (569285326635,571707214126), powerIntervalFromScaled (44061300759967807/250000000000000000:ℚ) (783133266090,786093475397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23315684136548,23408098984494), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921)⟩,⟨powerIntervalFromScaled (104982614931807193/250000000000000000:ℚ) (2799574568759,2804859045958), powerIntervalFromScaled (23373401733000927/50000000000000000:ℚ) (3276652506039,3282072428594)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24136629897137,24236217413069), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24322669975937,24423901395925)⟩,⟨powerIntervalFromScaled (243204616521106687/500000000000000000:ℚ) (3473289422647,3478734279183), powerIntervalFromScaled (266041487434392407/500000000000000000:ℚ) (3962162983968,3967600203664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17484245618399,17529953449581), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17615083224778,17661748383063)⟩,⟨powerIntervalFromScaled (72066163208707593/500000000000000000:ℚ) (582987503226,585447057480), powerIntervalFromScaled (89414597415793313/500000000000000000:ℚ) (800037935709,803036640080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23742388022291,23838514308009)⟩,⟨powerIntervalFromScaled (212799160692956687/500000000000000000:ℚ) (2855192384948,2860498492972), powerIntervalFromScaled (236772133038592407/500000000000000000:ℚ) (3339334465244,3344764185641)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24322669975937,24423901395925), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24509471199950,24612359999277)⟩,⟨powerIntervalFromScaled (489233258892612799/1000000000000000000:ℚ) (3502918070119,3508365230349), powerIntervalFromScaled (267632984853278441/500000000000000000:ℚ) (3996989555902,4002422683501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17615083224778,17661748383063), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17746440581451,17794071471562)⟩,⟨powerIntervalFromScaled (73281441532471559/500000000000000000:ℚ) (597469290880,599968135262), powerIntervalFromScaled (181525416223287201/1000000000000000000:ℚ) (817798907268,820837485555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23742388022291,23838514308009), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23957286471961,24055295656097)⟩,⟨powerIntervalFromScaled (431205063528012799/1000000000000000000:ℚ) (2910552059249,2915878103297), powerIntervalFromScaled (239779767694278441/500000000000000000:ℚ) (3401758874549,3407196620027)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24509471199950,24612359999277), powerIntervalFromScaled (313660092673/205579776000:ℚ) (24697033950241,24801593638644)⟩,⟨powerIntervalFromScaled (19678760397232097/40000000000000000:ℚ) (3531696887100,3537145929492), powerIntervalFromScaled (134590085481675489/250000000000000000:ℚ) (4030939371085,4036368076963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17746440581451,17794071471562), powerIntervalFromScaled (67426411961/51394944000:ℚ) (17878317941098,17926922990190)⟩,⟨powerIntervalFromScaled (37276680729674511/250000000000000000:ℚ) (612746692255,615286420414), powerIntervalFromScaled (7373362076763903/40000000000000000:ℚ) (836431927811,839511722447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23957286471961,24055295656097), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24173216737634,24273127013142)⟩,⟨powerIntervalFromScaled (17470021485276097/40000000000000000:ℚ) (2965638673184,2970983006059), powerIntervalFromScaled (121378419844125489/250000000000000000:ℚ) (3463910353668,3469354403092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (24697033950241,24801593638644), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24885358606705,24991602728284)⟩,⟨powerIntervalFromScaled (61827039481410593/125000000000000000:ℚ) (3559616592833,3565067129179), powerIntervalFromScaled (541365905224677907/1000000000000000000:ℚ) (4064002238981,4069426231585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (17878317941098,17926922990190), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18010715555648,18060303213249)⟩,⟨powerIntervalFromScaled (151764046278822093/1000000000000000000:ℚ) (628836208515,631418382322), powerIntervalFromScaled (23406910632876907/125000000000000000:ℚ) (855953182685,859075497668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24173216737634,24273127013142), powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738)⟩,⟨powerIntervalFromScaled (55279324323823093/125000000000000000:ℚ) (3020437604860,3025798626615), powerIntervalFromScaled (491406536370077907/1000000000000000000:ℚ) (3525773806913,3531222490415)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24885358606705,24991602728284), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25264295151945,25373948909180)⟩,⟨powerIntervalFromScaled (48073622441257287/100000000000000000:ℚ) (3414013142447,3419452263037), powerIntervalFromScaled (281719298860661971/500000000000000000:ℚ) (4309429393344,4314806155690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18010715555648,18060303213249), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18277072553433,18328650865852)⟩,⟨powerIntervalFromScaled (70545603305738029/500000000000000000:ℚ) (565028060728,567438145955), powerIntervalFromScaled (20672808069312713/100000000000000000:ℚ) (989675192067,993071738460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24827204478396,24932927732244)⟩,⟨powerIntervalFromScaled (43121830625897287/100000000000000000:ℚ) (2910683215219,2916009304635), powerIntervalFromScaled (259668240013861971/500000000000000000:ℚ) (3823675194299,3829124160187)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25264295151945,25373948909180), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25646283851770,25759401831181)⟩,⟨powerIntervalFromScaled (30328529352443429/62500000000000000:ℚ) (3461218107983,3466661918781), powerIntervalFromScaled (284579701818376601/500000000000000000:ℚ) (4373783085404,4379143988489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18277072553433,18328650865852), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18545513575373,18599116607795)⟩,⟨powerIntervalFromScaled (73434559350923399/500000000000000000:ℚ) (599301922094,601805701107), powerIntervalFromScaled (13341611888256571/62500000000000000:ℚ) (1037361887178,1040849536177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24827204478396,24932927732244), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781)⟩,⟨powerIntervalFromScaled (27596712642762179/62500000000000000:ℚ) (3013553403408,3018912410059), powerIntervalFromScaled (265512458848376601/500000000000000000:ℚ) (3950607820629,3956046298072)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25646283851770,25759401831181), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26031327704085,26147964763888)⟩,⟨powerIntervalFromScaled (244709733504732757/500000000000000000:ℚ) (3504874512696,3510321811943), powerIntervalFromScaled (574522221751207253/1000000000000000000:ℚ) (4434384912529,4439729598590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18545513575373,18599116607795), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18816040610304,18871702604881)⟩,⟨powerIntervalFromScaled (153103994149492747/1000000000000000000:ℚ) (636999513107,639602987681), powerIntervalFromScaled (110328780315117243/500000000000000000:ℚ) (1089043834748,1092626548914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25713670065464,25827401959845)⟩,⟨powerIntervalFromScaled (225813862680582757/500000000000000000:ℚ) (3115036333078,3120422712998), powerIntervalFromScaled (542465941346907253/1000000000000000000:ℚ) (4076124731380,4081546895881)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26031327704085,26147964763888), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26419429688831,26539640957536)⟩,⟨powerIntervalFromScaled (246611964463948461/500000000000000000:ℚ) (3544923111372,3550372902085), powerIntervalFromScaled (579525629502256797/1000000000000000000:ℚ) (4491164176783,4496492555535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18816040610304,18871702604881), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19088655635485,19146411010447)⟩,⟨powerIntervalFromScaled (159797365206643203/1000000000000000000:ℚ) (678275113282,680983950727), powerIntervalFromScaled (114152390225101539/500000000000000000:ℚ) (1144868646465,1148549960961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25713670065464,25827401959845), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816)⟩,⟨powerIntervalFromScaled (230729082532898461/500000000000000000:ℚ) (3215028504411,3220437062817), powerIntervalFromScaled (553658319930256797/1000000000000000000:ℚ) (4200116894291,4205517322015)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26419429688831,26539640957536), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26810592768217,26934433643248)⟩,⟨powerIntervalFromScaled (496668588976291253/1000000000000000000:ℚ) (3581308929095,3586760402112), powerIntervalFromScaled (7302102848065387/12500000000000000:ℚ) (4544054259344,4549366491227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19088655635485,19146411010447), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19363360616737,19423243965523)⟩,⟨powerIntervalFromScaled (2086884249090863/12500000000000000:ℚ) (723289025180,726108521160), powerIntervalFromScaled (236408816358308747/1000000000000000000:ℚ) (1204989159578,1208772148156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816), powerIntervalFromScaled (649651937/411159552:ℚ) (26616721257152,26738759807500)⟩,⟨powerIntervalFromScaled (471037630597791253/1000000000000000000:ℚ) (3313430369536,3318856254073), powerIntervalFromScaled (7057510553380387/12500000000000000:ℚ) (4322478972294,4327852633064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26810592768217,26934433643248), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27204819886949,27332346033272)⟩,⟨powerIntervalFromScaled (15617256288445823/31250000000000000:ℚ) (3613981218706,3619433735534), powerIntervalFromScaled (294224320242075611/500000000000000000:ℚ) (4592992573227,4598289052456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19363360616737,19423243965523), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19640157508588,19702203598980)⟩,⟨powerIntervalFromScaled (87282801472524389/500000000000000000:ℚ) (772207034486,775142075213), powerIntervalFromScaled (7655344184929177/31250000000000000:ℚ) (1269563064638,1273450305400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26616721257152,26738759807500), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659)⟩,⟨powerIntervalFromScaled (7505703908183849/15625000000000000:ℚ) (3410146146319,3415584840022), powerIntervalFromScaled (287646163161425611/500000000000000000:ℚ) (4443109162350,4448451412419)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27204819886949,27332346033272), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (232550994347337231/500000000000000000:ℚ) (3252347083930,3257762731167), powerIntervalFromScaled (63278164925119619/100000000000000000:ℚ) (5109540613894,5114625251183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19640157508588,19702203598980), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (15432148331750381/100000000000000000:ℚ) (644445779632,647068548433), powerIntervalFromScaled (145682124570712769/500000000000000000:ℚ) (1637468043493,1641862747107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (226033909619537231/500000000000000000:ℚ) (3119491280411,3124878748551), powerIntervalFromScaled (63278164925119619/100000000000000000:ℚ) (5109540613894,5114625251183)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T16Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T16Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T16Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T16Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T16Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T16Pack4Fast.wy smallRowParametersB4T16Pack4Fast.wz smallRowParametersB4T16Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T17Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(7854810273129/8000000000000:ℚ),(4590514273129/8000000000000:ℚ),(-136993/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (31885837/160609200:ℚ) (309263677613,314304531103)⟩,⟨powerIntervalFromScaled (15463183880537231/500000000000000000:ℚ) (60936167787,61398296078), powerIntervalFromScaled (14164449599582657/20000000000000000:ℚ) (6027754452338,6032275941234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (85987307/3212184000:ℚ) (4163062741,4316548422)⟩,⟨powerIntervalFromScaled (208153136937231/500000000000000000:ℚ) (109571947,111441486), powerIntervalFromScaled (11256471111348657/20000000000000000:ℚ) (4302528852471,4307907231269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (3978399/2141456000:ℚ) (13438419,14310615)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11256471111348657/20000000000000000:ℚ) (4302528852471,4307907231269)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (309263677613,314304531103), powerIntervalFromScaled (12240313/200761500:ℚ) (24433798991,25126955805)⟩,⟨powerIntervalFromScaled (103178363640893547/200000000000000000:ℚ) (3786519936744,3791970801014), powerIntervalFromScaled (452518834782509753/500000000000000000:ℚ) (8638084131343,8639957616187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/3212184000:ℚ) (4163062741,4316548422), powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871)⟩,⟨powerIntervalFromScaled (98854077399573547/200000000000000000:ℚ) (3555964292656,3561414652068), powerIntervalFromScaled (437019435648459753/500000000000000000:ℚ) (8207457960991,8209859906804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (13438419,14310615), powerIntervalFromScaled (747574441/3212184000:ℚ) (435247379462,441639210356)⟩,⟨powerIntervalFromScaled (94848118549873547/200000000000000000:ℚ) (3346541844688,3351972579312), powerIntervalFromScaled (436802936306409753/500000000000000000:ℚ) (8201492691139,8203901726697)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (24433798991,25126955805), powerIntervalFromScaled (306312941/1606092000:ℚ) (283693308011,288433129555)⟩,⟨powerIntervalFromScaled (421498308989736957/500000000000000000:ℚ) (7783322151248,7786211911101), powerIntervalFromScaled (247090318775486227/250000000000000000:ℚ) (9829691540185,9829941654328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871), powerIntervalFromScaled (1776981197/6424368000:ℚ) (630932222129,639093180596)⟩,⟨powerIntervalFromScaled (403965306437686957/500000000000000000:ℚ) (7312921582295,7316312268848), powerIntervalFromScaled (241771722064061227/250000000000000000:ℚ) (9520805004966,9521497558203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (435247379462,441639210356), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1034771638123,1045747018943)⟩,⟨powerIntervalFromScaled (383632614520336957/500000000000000000:ℚ) (6779251412827,6783155987908), powerIntervalFromScaled (236819979263711227/250000000000000000:ℚ) (9236063189726,9237150476400)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (283693308011,288433129555), powerIntervalFromScaled (1433642201/6424368000:ℚ) (397660347357,403669729724)⟩,⟨powerIntervalFromScaled (59318029036143091/62500000000000000:ℚ) (9261948178713,9263000112045), powerIntervalFromScaled (12322380387784617/12500000000000000:ℚ) (9792198415033,9792503007830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (630932222129,639093180596), powerIntervalFromScaled (310303069/1027898880:ℚ) (761459322086,770634328464)⟩,⟨powerIntervalFromScaled (57024500294018091/62500000000000000:ℚ) (8741272952343,8743015026440), powerIntervalFromScaled (11888331745137117/12500000000000000:ℚ) (9290285946801,9291299054130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1034771638123,1045747018943), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1228003795644,1240040842765)⟩,⟨powerIntervalFromScaled (54090709579636841/62500000000000000:ℚ) (8089409154580,8091950203217), powerIntervalFromScaled (11383532475144617/12500000000000000:ℚ) (8717253435309,8719026259910)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/6424368000:ℚ) (397660347357,403669729724), powerIntervalFromScaled (821016319/3212184000:ℚ) (532396824165,539709350641)⟩,⟨powerIntervalFromScaled (958970008813911193/1000000000000000000:ℚ) (9403785197910,9404641520481), powerIntervalFromScaled (995429174163600251/1000000000000000000:ℚ) (9933004425110,9933103330436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/1027898880:ℚ) (761459322086,770634328464), powerIntervalFromScaled (1401204777/4282912000:ℚ) (905189035919,915359430779)⟩,⟨powerIntervalFromScaled (921405000800111193/1000000000000000000:ℚ) (8868265353896,8869843232080), powerIntervalFromScaled (959049276690700251/1000000000000000000:ℚ) (9404925760605,9405780497309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1228003795644,1240040842765), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1439024140026,1452058260660)⟩,⟨powerIntervalFromScaled (867735117812011193/1000000000000000000:ℚ) (8120749869202,8123254234495), powerIntervalFromScaled (912394829334900251/1000000000000000000:ℚ) (8741312659707,8743054682889)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (532396824165,539709350641), powerIntervalFromScaled (3492455713/12848736000:ℚ) (607689285059,615657073790)⟩,⟨powerIntervalFromScaled (243136841594175363/250000000000000000:ℚ) (9599786746708,9600367560745), powerIntervalFromScaled (19832271444328861/20000000000000000:ℚ) (9877188283565,9877369079881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (905189035919,915359430779), powerIntervalFromScaled (17464109261/51394944000:ℚ) (982055408083,992713050261)⟩,⟨powerIntervalFromScaled (233710442182400363/250000000000000000:ℚ) (9058667671651,9059994338816), powerIntervalFromScaled (19086687020820861/20000000000000000:ℚ) (9337160736946,9338109339928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1439024140026,1452058260660), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1551267243709,1564771294225)⟩,⟨powerIntervalFromScaled (219408986083300363/250000000000000000:ℚ) (8257066923399,8259409660726), powerIntervalFromScaled (18019016812606861/20000000000000000:ℚ) (8580910695480,8582856206845)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772), powerIntervalFromScaled (37/128:ℚ) (693637033170,702299492296)⟩ ![
    ⟨⟨powerIntervalFromScaled (3492455713/12848736000:ℚ) (607689285059,615657073790), powerIntervalFromScaled (7193301863/25697472000:ℚ) (647338520348,655633403299)⟩,⟨powerIntervalFromScaled (244569443709540583/250000000000000000:ℚ) (9682895951130,9683358148946), powerIntervalFromScaled (98870031690055227/100000000000000000:ℚ) (9834639521958,9834882430715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17464109261/51394944000:ℚ) (982055408083,992713050261), powerIntervalFromScaled (11859290153/34263296000:ℚ) (1021747412999,1032645486628)⟩,⟨powerIntervalFromScaled (235144141626315583/250000000000000000:ℚ) (9140322440475,9141539553613), powerIntervalFromScaled (95126370459815227/100000000000000000:ℚ) (9293112029608,9294121257860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1551267243709,1564771294225), powerIntervalFromScaled (87891533719/205579776000:ℚ) (1609082483833,1622813607534)⟩,⟨powerIntervalFromScaled (220389938603665583/250000000000000000:ℚ) (8311290520427,8313568037372), powerIntervalFromScaled (89434252103555227/100000000000000000:ℚ) (8488718678156,8490779143421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/128:ℚ) (693637033170,702299492296), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (7193301863/25697472000:ℚ) (647338520348,655633403299), powerIntervalFromScaled (74016923/256974720:ℚ) (688331024281,696952111465)⟩,⟨powerIntervalFromScaled (122349647175846547/125000000000000000:ℚ) (9690440215726,9690891593744), powerIntervalFromScaled (494605056822562091/500000000000000000:ℚ) (9842080996801,9842313062147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11859290153/34263296000:ℚ) (1021747412999,1032645486628), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1062281743291,1073417905032)⟩,⟨powerIntervalFromScaled (117643824756259047/125000000000000000:ℚ) (9148508613348,9149714683643), powerIntervalFromScaled (475884612190012091/500000000000000000:ℚ) (9300359195301,9301358470296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87891533719/205579776000:ℚ) (1609082483833,1622813607534), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1668030715465,1681983376283)⟩,⟨powerIntervalFromScaled (110036756365621547/125000000000000000:ℚ) (8293787265761,8296085893068), powerIntervalFromScaled (446517858648312091/500000000000000000:ℚ) (8470525181600,8472608157773)⟩⟩]))

private theorem firstLRLRRLChecked : firstLRLRRL.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def firstLRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (35/128:ℚ) (615523814848,623557173617)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (688331024281,696952111465), powerIntervalFromScaled (7610082737/25697472000:ℚ) (730672564103,739618576723)⟩,⟨powerIntervalFromScaled (979040672727211359/1000000000000000000:ℚ) (9693977602382,9694423904175), powerIntervalFromScaled (30920152890478309/31250000000000000:ℚ) (9845508653469,9845735721376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1062281743291,1073417905032), powerIntervalFromScaled (2169245549/6046464000:ℚ) (1103660688490,1115032436232)⟩,⟨powerIntervalFromScaled (941499286776311359/1000000000000000000:ℚ) (9153482347284,9154681702905), powerIntervalFromScaled (29751556893572059/31250000000000000:ℚ) (9304382617974,9305376363594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1668030715465,1681983376283), powerIntervalFromScaled (90857961089/205579776000:ℚ) (1728114786330,1742283245141)⟩,⟨powerIntervalFromScaled (878774205885411359/1000000000000000000:ℚ) (8272785054168,8275108939727), powerIntervalFromScaled (27858591355528309/31250000000000000:ℚ) (8448811897614,8450921664065)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/128:ℚ) (615523814848,623557173617), powerIntervalFromScaled (17/64:ℚ) (578333349965,586051183646)⟩ ![
    ⟨⟨powerIntervalFromScaled (7610082737/25697472000:ℚ) (730672564103,739618576723), powerIntervalFromScaled (3909236587/12848736000:ℚ) (774368770621,783638048787)⟩,⟨powerIntervalFromScaled (979008276209684527/1000000000000000000:ℚ) (9693506937145,9693953914463), powerIntervalFromScaled (197880934009499383/200000000000000000:ℚ) (9844921398374,9845149322609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169245549/6046464000:ℚ) (1103660688490,1115032436232), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1145886503487,1157491178373)⟩,⟨powerIntervalFromScaled (941622963251084527/1000000000000000000:ℚ) (9155246688804,9156443661555), powerIntervalFromScaled (190421171521759383/200000000000000000:ℚ) (9305186189838,9306178830804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90857961089/205579776000:ℚ) (1728114786330,1742283245141), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1789337504261,1803715821294)⟩,⟨powerIntervalFromScaled (877000498958984527/1000000000000000000:ℚ) (8248296268657,8250649505958), powerIntervalFromScaled (177932089564959383/200000000000000000:ℚ) (8423591794838,8425732574702)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (578333349965,586051183646), powerIntervalFromScaled (33/128:ℚ) (542379836694,549781974002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3909236587/12848736000:ℚ) (774368770621,783638048787), powerIntervalFromScaled (8026863611/25697472000:ℚ) (819425145041,829015655137)⟩,⟨powerIntervalFromScaled (489350014278862113/500000000000000000:ℚ) (9689028997226,9689482399839), powerIntervalFromScaled (494544745566877157/500000000000000000:ℚ) (9840320114800,9840554746783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1145886503487,1157491178373), powerIntervalFromScaled (38176478207/102789888000:ℚ) (1188961409651,1200796198046)⟩,⟨powerIntervalFromScaled (470760987133412113/500000000000000000:ℚ) (9153805993947,9155004912498), powerIntervalFromScaled (475968858923577157/500000000000000000:ℚ) (9302775128760,9303771083856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1789337504261,1803715821294), powerIntervalFromScaled (31274796153/68526592000:ℚ) (1851701638390,1866283675579)⟩,⟨powerIntervalFromScaled (437486613256762113/500000000000000000:ℚ) (8220334947708,8222721567312), powerIntervalFromScaled (443796308884877157/500000000000000000:ℚ) (8394879510995,8397055462639)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/128:ℚ) (542379836694,549781974002), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (8026863611/25697472000:ℚ) (819425145041,829015655137), powerIntervalFromScaled (257351689/803046000:ℚ) (865847065289,875756407014)⟩,⟨powerIntervalFromScaled (489057997936184231/500000000000000000:ℚ) (9680546511844,9681012077394), powerIntervalFromScaled (988499428943150551/1000000000000000000:ℚ) (9831707663960,9831954842613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38176478207/102789888000:ℚ) (1188961409651,1200796198046), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1232887595901,1244949531296)⟩,⟨powerIntervalFromScaled (470598341722084231/500000000000000000:ℚ) (9149165931049,9150371114177), powerIntervalFromScaled (951545802482150551/1000000000000000000:ℚ) (9297155982034,9298159657353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31274796153/68526592000:ℚ) (1851701638390,1866283675579), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1915209920295,1929989343556)⟩,⟨powerIntervalFromScaled (436346351109084231/500000000000000000:ℚ) (8188916794584,8191340755604), powerIntervalFromScaled (885271779608250551/1000000000000000000:ℚ) (8362691362820,8364906571328)⟩⟩]))

private theorem firstLRLRRRChecked : firstLRLRRR.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split firstLRLRRL firstLRLRRR

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split firstLRLRRLChecked firstLRLRRRChecked

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (31/128:ℚ) (474161411439,480933123852)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (865847065289,875756407014), powerIntervalFromScaled (1688728897/5139494400:ℚ) (913639791873,923865204970)⟩,⟨powerIntervalFromScaled (488628134930698207/500000000000000000:ℚ) (9668064165060,9668547608904), powerIntervalFromScaled (987634585264535409/1000000000000000000:ℚ) (9819088888168,9819354429773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1232887595901,1244949531296), powerIntervalFromScaled (13158594027/34263296000:ℚ) (1277667219716,1289953184585)⟩,⟨powerIntervalFromScaled (470323735949948207/500000000000000000:ℚ) (9141333484726,9142549234590), powerIntervalFromScaled (950930532203335409/1000000000000000000:ℚ) (9288336631441,9289352413656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1915209920295,1929989343556), powerIntervalFromScaled (96790815829/205579776000:ℚ) (1979865045091,1994835326545)⟩,⟨powerIntervalFromScaled (435079628851948207/500000000000000000:ℚ) (8154059188119,8156524369724), powerIntervalFromScaled (882698299763935409/1000000000000000000:ℚ) (8327045357534,8329303826212)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/128:ℚ) (474161411439,480933123852), powerIntervalFromScaled (15/64:ℚ) (441885003486,448342748693)⟩ ![
    ⟨⟨powerIntervalFromScaled (1688728897/5139494400:ℚ) (913639791873,923865204970), powerIntervalFromScaled (4326017461/12848736000:ℚ) (962808473320,973346844028)⟩,⟨powerIntervalFromScaled (244030242038383453/250000000000000000:ℚ) (9651588600575,9652095605644), powerIntervalFromScaled (493247545427293633/500000000000000000:ℚ) (9802470616177,9802760304237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13158594027/34263296000:ℚ) (1277667219716,1289953184585), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1323302408103,1335809135705)⟩,⟨powerIntervalFromScaled (234968684746458453/250000000000000000:ℚ) (9130316961140,9131547556569), powerIntervalFromScaled (475046174035143633/500000000000000000:ℚ) (9276326299737,9277358549392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96790815829/205579776000:ℚ) (1979865045091,1994835326545), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2045669672470,2060824092607)⟩,⟨powerIntervalFromScaled (216843310823908453/250000000000000000:ℚ) (8115781195085,8118291388013), powerIntervalFromScaled (439936282766393633/500000000000000000:ℚ) (8287961205990,8290266847887)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (441885003486,448342748693), powerIntervalFromScaled (29/128:ℚ) (410822537501,416967667726)⟩ ![
    ⟨⟨powerIntervalFromScaled (4326017461/12848736000:ℚ) (962808473320,973346844028), powerIntervalFromScaled (8860425359/25697472000:ℚ) (1013358151243,1024206018477)⟩,⟨powerIntervalFromScaled (974710234724939083/1000000000000000000:ℚ) (9631128428607,9631664635256), powerIntervalFromScaled (985081105936549731/1000000000000000000:ℚ) (9781861670758,9782181245855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1323302408103,1335809135705), powerIntervalFromScaled (8155017191/20557977600:ℚ) (1369795258519,1382519334649)⟩,⟨powerIntervalFromScaled (938878903107739083/1000000000000000000:ℚ) (9116125994632,9117375684436), powerIntervalFromScaled (949031712458249731/1000000000000000000:ℚ) (9261135558634,9262188603460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2045669672470,2060824092607), powerIntervalFromScaled (99757243199/205579776000:ℚ) (2112626427702,2127958077487)⟩,⟨powerIntervalFromScaled (864335028823939083/1000000000000000000:ℚ) (8074103584217,8076662482307), powerIntervalFromScaled (876794986021549731/1000000000000000000:ℚ) (8245460337572,8247816967017)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/128:ℚ) (410822537501,416967667726), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (8860425359/25697472000:ℚ) (1013358151243,1024206018477), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1065293765053,1076447326336)⟩,⟨powerIntervalFromScaled (486512120222303353/500000000000000000:ℚ) (9606694234914,9607265230779), powerIntervalFromScaled (39335712833520969/40000000000000000:ℚ) (9757272878603,9757628028264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8155017191/20557977600:ℚ) (1369795258519,1382519334649), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1417147839748,1430085704443)⟩,⟨powerIntervalFromScaled (468830201316953353/500000000000000000:ℚ) (9098771555836,9100044552139), powerIntervalFromScaled (37909964404416969/40000000000000000:ℚ) (9242776338431,9243854466678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99757243199/205579776000:ℚ) (2112626427702,2127958077487), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2180737902590,2196239685513)⟩,⟨powerIntervalFromScaled (430522502263453353/500000000000000000:ℚ) (8029048842022,8031660033762), powerIntervalFromScaled (34938639727684969/40000000000000000:ℚ) (8199565916997,8201977241162)⟩⟩]))

private theorem firstLRRLLLChecked : firstLRRLLL.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) false)=true :=
  by decide +kernel

private def firstLRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (13/64:ℚ) (324856277450,330075758247)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1065293765053,1076447326336), powerIntervalFromScaled (948559667/2569747200:ℚ) (1173342073137,1185094277798)⟩,⟨powerIntervalFromScaled (482780641657966341/500000000000000000:ℚ) (9498775436526,9499498983518), powerIntervalFromScaled (19690538118858819/20000000000000000:ℚ) (9773787929586,9774119195699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1417147839748,1430085704443), powerIntervalFromScaled (21362020883/51394944000:ℚ) (1514440331427,1527794518573)⟩,⟨powerIntervalFromScaled (465645629619216341/500000000000000000:ℚ) (9008230937638,9009624731069), powerIntervalFromScaled (18986829969468819/20000000000000000:ℚ) (9265571587041,9266618563030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2180737902590,2196239685513), powerIntervalFromScaled (52103442127/102789888000:ℚ) (2320435216654,2336255236395)⟩,⟨powerIntervalFromScaled (425222593728116341/500000000000000000:ℚ) (7884438685398,7887215184028), powerIntervalFromScaled (17459649843784819/20000000000000000:ℚ) (8192907025524,8195326253908)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (324856277450,330075758247), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (948559667/2569747200:ℚ) (1173342073137,1185094277798), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1286991029319,1299322709143)⟩,⟨powerIntervalFromScaled (960535415903944057/1000000000000000000:ℚ) (9426317543626,9427142498779), powerIntervalFromScaled (979513797560197189/1000000000000000000:ℚ) (9700852115184,9701288546445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21362020883/51394944000:ℚ) (1514440331427,1527794518573), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1615195890981,1628950452261)⟩,⟨powerIntervalFromScaled (927572641592144057/1000000000000000000:ℚ) (8955502398566,8956965921739), powerIntervalFromScaled (945403971731197189/1000000000000000000:ℚ) (9209237953704,9210361764661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52103442127/102789888000:ℚ) (2320435216654,2336255236395), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2464781713554,2480889383525)⟩,⟨powerIntervalFromScaled (842378748465744057/1000000000000000000:ℚ) (7774953076871,7777852124223), powerIntervalFromScaled (864804483208497189/1000000000000000000:ℚ) (8080538999551,8083090397844)⟩⟩])

private theorem firstLRRLLRChecked : firstLRRLLR.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) true)=true :=
  by decide +kernel

private def firstLRRLL : SmallRowFastTree := .split firstLRRLLL firstLRRLLR

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRRLLLChecked firstLRRLLRChecked

private def firstLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1286991029319,1299322709143), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1531234613930,1544657656392)⟩,⟨powerIntervalFromScaled (470930803011638609/500000000000000000:ℚ) (9158651420427,9159843793423), powerIntervalFromScaled (489075326875554613/500000000000000000:ℚ) (9681049816517,9681514660691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1615195890981,1628950452261), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1827158223618,1841661274961)⟩,⟨powerIntervalFromScaled (456080622083188609/500000000000000000:ℚ) (8738029220364,8739775452892), powerIntervalFromScaled (472665083792454613/500000000000000000:ℚ) (9208183093311,9209308338168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2464781713554,2480889383525), powerIntervalFromScaled (28276541591/51394944000:ℚ) (2767500272277,2784085787813)⟩,⟨powerIntervalFromScaled (408959396440588609/500000000000000000:ℚ) (7445957526081,7449210963350), powerIntervalFromScaled (430185792663804613/500000000000000000:ℚ) (8019836708181,8022458546169)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1531234613930,1544657656392), powerIntervalFromScaled (144618763/321218400:ℚ) (1798299775475,1812707984804)⟩,⟨powerIntervalFromScaled (462594244126939299/500000000000000000:ℚ) (8921747945666,8923255865769), powerIntervalFromScaled (480833914622110807/500000000000000000:ℚ) (9442628112980,9443430312369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1827158223618,1841661274961), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2053155111032,2068329845956)⟩,⟨powerIntervalFromScaled (449813151069339299/500000000000000000:ℚ) (8562406785657,8564375487529), powerIntervalFromScaled (466037734137710807/500000000000000000:ℚ) (9019363294654,9020742307872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/51394944000:ℚ) (2767500272277,2784085787813), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3089045181304,3105969386702)⟩,⟨powerIntervalFromScaled (397931174032039299/500000000000000000:ℚ) (7153203106722,7156753833339), powerIntervalFromScaled (419020631704760807/500000000000000000:ℚ) (7716282417987,7719246199462)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1798299775475,1812707984804), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (802856067812071281/1000000000000000000:ℚ) (7245625260135,7249084014381), powerIntervalFromScaled (473930011226362769/500000000000000000:ℚ) (9244363483721,9245439445648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2053155111032,2068329845956), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (802856067812071281/1000000000000000000:ℚ) (7245625260135,7249084014381), powerIntervalFromScaled (461187244448512769/500000000000000000:ℚ) (8881960075352,8883520085442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3089045181304,3105969386702), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (409392740934912769/500000000000000000:ℚ) (7457537218102,7460778541632)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (674132563/803046000:ℚ) (6864525097300,6876547517645)⟩,⟨powerIntervalFromScaled (880070496471/2000000000000:ℚ) (2998422473660,3003776969306), powerIntervalFromScaled (437883141752751793/500000000000000000:ℚ) (8231269650142,8233643231814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (837540147/1070728000:ℚ) (5897282319921,5911785316186)⟩,⟨powerIntervalFromScaled (2682557341907/5000000000000:ℚ) (4010643511083,4016074911491), powerIntervalFromScaled (437883141752751793/500000000000000000:ℚ) (8231269650142,8233643231814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8463658298199,8470227211579)⟩,⟨powerIntervalFromScaled (2806672788421/10000000000000:ℚ) (1550020626659,1554306989141), powerIntervalFromScaled (364553570625051793/500000000000000000:ℚ) (6290355079328,6294675929609)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6864525097300,6876547517645), powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (348543779667513043/500000000000000000:ℚ) (5889210984705,5893831548675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5897282319921,5911785316186), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937)⟩,⟨powerIntervalFromScaled (217895557859049449/1000000000000000000:ℚ) (1069100778984,1072647250324), powerIntervalFromScaled (396905918536463043/500000000000000000:ℚ) (7126177282997,7129754571014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8463658298199,8470227211579), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (268587119622563043/500000000000000000:ℚ) (4017915272788,4023345725225)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357), powerIntervalFromScaled (1090913437/803046000:ℚ) (19263123866051,19322228600817)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (275225038268209753/500000000000000000:ℚ) (4164454233717,4169861475899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937), powerIntervalFromScaled (762384863/642436800:ℚ) (14424336623141,14449049789084)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (154016883297486453/200000000000000000:ℚ) (6815831815766,6819703097517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20142258988553,20208274944147)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (319527355434709753/500000000000000000:ℚ) (5184035491497,5189083004217)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19263123866051,19322228600817), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23415709025314,23508990603833)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12313477208908657/20000000000000000:ℚ) (4908134664937,4913311553918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14424336623141,14449049789084), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17182961867976,17226482814800)⟩,⟨powerIntervalFromScaled (251538369157343/20000000000000000:ℚ) (16275143520,16430670617), powerIntervalFromScaled (66581677107339407/125000000000000000:ℚ) (3968397303904,3973833824274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20142258988553,20208274944147), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23900298574108,23997807552678)⟩,⟨powerIntervalFromScaled (4892352460310593/125000000000000000:ℚ) (86089023670,86697518289), powerIntervalFromScaled (13291111106598657/20000000000000000:ℚ) (5490374773031,5495253203335)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23415709025314,23508990603833), powerIntervalFromScaled (4988825059/3212184000:ℚ) (25654492119495,25767684834848)⟩,⟨powerIntervalFromScaled (115831030525398461/500000000000000000:ℚ) (1169655985440,1173379773476), powerIntervalFromScaled (301406095144061971/500000000000000000:ℚ) (4758426295983,4763663854708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17182961867976,17226482814800), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18659016177416,18713480823147)⟩,⟨powerIntervalFromScaled (51304105440988029/500000000000000000:ℚ) (354093278525,355849876847), powerIntervalFromScaled (195806327341501539/500000000000000000:ℚ) (2526986063951,2532140202664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23900298574108,23997807552678), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25908141199366,26023649464131)⟩,⟨powerIntervalFromScaled (140060507965098461/500000000000000000:ℚ) (1545596111597,1549876801323), powerIntervalFromScaled (314204326608211971/500000000000000000:ℚ) (5057813259332,5062922730420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4988825059/3212184000:ℚ) (25654492119495,25767684834848), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (155034605974637231/500000000000000000:ℚ) (1794000247071,1798571813019), powerIntervalFromScaled (8805989146895387/12500000000000000:ℚ) (5981064354519,5985619764424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18659016177416,18713480823147), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (1032800010213363/12500000000000000:ℚ) (257680224365,259080481323), powerIntervalFromScaled (194739191129312769/500000000000000000:ℚ) (2506804354142,2511947165070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25908141199366,26023649464131), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (167717059968187231/500000000000000000:ℚ) (2013392168083,2018177868632), powerIntervalFromScaled (8805989146895387/12500000000000000:ℚ) (5981064354519,5985619764424)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T17Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T17Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (322836769/535364000:ℚ) (3370681599601,3387773698405)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (169388684920362769/500000000000000000:ℚ) (2042905228773,2047716940301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (120138137/321218400:ℚ) (1206960420652,1218889185756)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9562207107154657/20000000000000000:ℚ) (3386686131202,3392122095578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1414356026345,1427281494025)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9562207107154657/20000000000000000:ℚ) (3386686131202,3392122095578)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3370681599601,3387773698405), powerIntervalFromScaled (120138137/160609200:ℚ) (5356825747003,5372400917878)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (268269528247309753/500000000000000000:ℚ) (4010946117507,4016377478855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1206960420652,1218889185756), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (54534906701433547/200000000000000000:ℚ) (1485686209951,1489888216163), powerIntervalFromScaled (376455587194759753/500000000000000000:ℚ) (6593975982107,6598044664078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1414356026345,1427281494025), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046)⟩,⟨powerIntervalFromScaled (42199528276073547/200000000000000000:ℚ) (1019810478572,1023264983126), powerIntervalFromScaled (366085806910109753/500000000000000000:ℚ) (6329186330299,6333476118000)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5356825747003,5372400917878), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5930525266138,5944954583094)⟩,⟨powerIntervalFromScaled (138672236312786957/500000000000000000:ℚ) (1523169589376,1527421235576), powerIntervalFromScaled (401332953240936511/1000000000000000000:ℚ) (2619550045027,2624753107223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (713423611/1284873600:ℚ) (2822586148060,2839241505731)⟩,⟨powerIntervalFromScaled (293957890180936957/500000000000000000:ℚ) (4586891245342,4592189730816), powerIntervalFromScaled (692891897776536511/1000000000000000000:ℚ) (5837274292832,5841930760467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3573780654385,3590925280611)⟩,⟨powerIntervalFromScaled (256373701436936957/500000000000000000:ℚ) (3752704282048,3758156404803), powerIntervalFromScaled (631298442505536511/1000000000000000000:ℚ) (5091977256451,5097070413066)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5930525266138,5944954583094), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6229107712298,6242837055441)⟩,⟨powerIntervalFromScaled (155574512039225717/500000000000000000:ℚ) (1803174716077,1807756001740), powerIntervalFromScaled (372046854810314249/1000000000000000000:ℚ) (2343917534218,2348959930071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2822586148060,2839241505731), powerIntervalFromScaled (2455702391/4282912000:ℚ) (3024395973325,3041265149856)⟩,⟨powerIntervalFromScaled (315653107318475717/500000000000000000:ℚ) (5092069239754,5097162351984), powerIntervalFromScaled (682840766618114249/1000000000000000000:ℚ) (5713452477241,5718191771630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3573780654385,3590925280611), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3848314403473,3865445197719)⟩,⟨powerIntervalFromScaled (274444104925325717/500000000000000000:ℚ) (4147127694087,4152538084026), powerIntervalFromScaled (607721315985614249/1000000000000000000:ℚ) (4815393607084,4820608889925)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6229107712298,6242837055441), powerIntervalFromScaled (878544601/1070728000:ℚ) (6535547973500,6548489874842)⟩,⟨powerIntervalFromScaled (38597397904674689/125000000000000000:ℚ) (1783059262085,1787619145830), powerIntervalFromScaled (91973470942811227/250000000000000000:ℚ) (2305627737419,2310644134758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2455702391/4282912000:ℚ) (3024395973325,3041265149856), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515)⟩,⟨powerIntervalFromScaled (79819746433762189/125000000000000000:ℚ) (5178124021135,5183174538035), powerIntervalFromScaled (172091264417136227/250000000000000000:ℚ) (5781402650760,5786096978368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3848314403473,3865445197719), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4133742777037,4150762630874)⟩,⟨powerIntervalFromScaled (68568988454274689/125000000000000000:ℚ) (4143399942807,4148810995978), powerIntervalFromScaled (151493303663436227/250000000000000000:ℚ) (4795083244606,4800306584474)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6535547973500,6548489874842), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6691723045776,6704237788524)⟩,⟨powerIntervalFromScaled (19939478668643091/62500000000000000:ℚ) (1870597755412,1875248370130), powerIntervalFromScaled (174609664082402453/500000000000000000:ℚ) (2135958411085,2140848037370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3233677291966,3250701992515), powerIntervalFromScaled (1028855169/1713164800:ℚ) (3341130723142,3358210513341)⟩,⟨powerIntervalFromScaled (40852149138536841/62500000000000000:ℚ) (5358494441349,5363448849493), powerIntervalFromScaled (339703198159102453/500000000000000000:ℚ) (5671338033847,5676104598353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4133742777037,4150762630874), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4280559547359,4297486231160)⟩,⟨powerIntervalFromScaled (34981675902168091/62500000000000000:ℚ) (4267614394678,4273000700384), powerIntervalFromScaled (294699923905552453/500000000000000000:ℚ) (4603890457379,4609183323302)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6691723045776,6704237788524), powerIntervalFromScaled (431016251/513949440:ℚ) (6849872422971,6861937379611)⟩,⟨powerIntervalFromScaled (157647724326962809/500000000000000000:ℚ) (1838542345502,1843160456094), powerIntervalFromScaled (4312343215578367/12500000000000000:ℚ) (2098087237265,2102945893898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1028855169/1713164800:ℚ) (3341130723142,3358210513341), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3450465067556,3467584406775)⟩,⟨powerIntervalFromScaled (327365372968762809/500000000000000000:ℚ) (5371687544416,5376634566229), powerIntervalFromScaled (8500583618870867/12500000000000000:ℚ) (5679182190595,5683943710801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4280559547359,4297486231160), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4430120302542,4446928010445)⟩,⟨powerIntervalFromScaled (278398192785262809/500000000000000000:ℚ) (4235093012743,4240486321585), powerIntervalFromScaled (7326297588599617/12500000000000000:ℚ) (4566163218203,4571468429627)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6849872422971,6861937379611), powerIntervalFromScaled (7261227871/8565824000:ℚ) (7009999325230,7021591618964)⟩,⟨powerIntervalFromScaled (310781781981611193/1000000000000000000:ℚ) (1800052823939,1804630809961), powerIntervalFromScaled (67995640526869861/200000000000000000:ℚ) (2053539103537,2058360031711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3450465067556,3467584406775), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3561684555551,3578827588222)⟩,⟨powerIntervalFromScaled (655058185055811193/1000000000000000000:ℚ) (5375629803690,5380574609065), powerIntervalFromScaled (135983787635169861/200000000000000000:ℚ) (5677616848280,5682379376384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4430120302542,4446928010445), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4582431625356,4599094054387)⟩,⟨powerIntervalFromScaled (553031538439311193/1000000000000000000:ℚ) (4193142015348,4198543811236), powerIntervalFromScaled (116390682935449861/200000000000000000:ℚ) (4518797745659,4524117802506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (7009999325230,7021591618964), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7172106943258,7183203449966)⟩,⟨powerIntervalFromScaled (305493975995583643/1000000000000000000:ℚ) (1755293254909,1759823043270), powerIntervalFromScaled (334195276376300251/1000000000000000000:ℚ) (2002490867475,2007266798582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3561684555551,3578827588222), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3674793364348,3691943923347)⟩,⟨powerIntervalFromScaled (654619928657483643/1000000000000000000:ℚ) (5370353549443,5375301320292), powerIntervalFromScaled (679026753344200251/1000000000000000000:ℚ) (5666688703187,5671458249934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4582431625356,4599094054387), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4737500010492,4753990366258)⟩,⟨powerIntervalFromScaled (548415284366383643/1000000000000000000:ℚ) (4141885843380,4147297164517), powerIntervalFromScaled (576952046363700251/1000000000000000000:ℚ) (4461930115344,4467267023885)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (39/128:ℚ) (776761104072,786047741108)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7172106943258,7183203449966), powerIntervalFromScaled (2951065361/3426329600:ℚ) (7253904509873,7264744374762)⟩,⟨powerIntervalFromScaled (76909659069875363/250000000000000000:ℚ) (1773403832626,1777953324143), powerIntervalFromScaled (40360591591138079/125000000000000000:ℚ) (1903840052218,1908523514412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3674793364348,3691943923347), powerIntervalFromScaled (32495752511/51394944000:ℚ) (3732057555256,3749205718290)⟩,⟨powerIntervalFromScaled (164798125481675363/250000000000000000:ℚ) (5425484760293,5430401167668), powerIntervalFromScaled (84077011327513079/125000000000000000:ℚ) (5588363664274,5593182598824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4737500010492,4753990366258), powerIntervalFromScaled (146350983223/205579776000:ℚ) (4816070107559,4832464226749)⟩,⟨powerIntervalFromScaled (137716662770200363/250000000000000000:ℚ) (4169079380657,4174485764504), powerIntervalFromScaled (70793178250713079/125000000000000000:ℚ) (4342090517590,4347459407492)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/128:ℚ) (776761104072,786047741108), powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772)⟩ ![
    ⟨⟨powerIntervalFromScaled (2951065361/3426329600:ℚ) (7253904509873,7264744374762), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7336198438895,7346775789061)⟩,⟨powerIntervalFromScaled (76092650844222987/250000000000000000:ℚ) (1745830595560,1750349979117), powerIntervalFromScaled (6389256072912861/20000000000000000:ℚ) (1874308173747,1878962497959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32495752511/51394944000:ℚ) (3732057555256,3749205718290), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3789795619477,3806937229420)⟩,⟨powerIntervalFromScaled (164588614835247987/250000000000000000:ℚ) (5415367120764,5420289346326), powerIntervalFromScaled (13432949982146861/20000000000000000:ℚ) (5576559703483,5581385940659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146350983223/205579776000:ℚ) (4816070107559,4832464226749), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4895331867079,4911622869321)⟩,⟨powerIntervalFromScaled (136971473837722987/250000000000000000:ℚ) (4136020662676,4141433014096), powerIntervalFromScaled (11264924877540861/20000000000000000:ℚ) (4307270877330,4312648147068)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772), powerIntervalFromScaled (37/128:ℚ) (693637033170,702299492296)⟩ ![
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7336198438895,7346775789061), powerIntervalFromScaled (44731722541/51394944000:ℚ) (7418989121138,7429298053296)⟩,⟨powerIntervalFromScaled (75227827459615583/250000000000000000:ℚ) (1716794009541,1721280988946), powerIntervalFromScaled (31584940151695227/100000000000000000:ℚ) (1843283922488,1847906892910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3789795619477,3806937229420), powerIntervalFromScaled (10987164879/17131648000:ℚ) (3848008064850,3865138926544)⟩,⟨powerIntervalFromScaled (164331805628415583/250000000000000000:ℚ) (5402973557747,5407902872135), powerIntervalFromScaled (67048968345875227/100000000000000000:ℚ) (5562460154018,5567295065524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4895331867079,4911622869321), powerIntervalFromScaled (8740104197/12092928000:ℚ) (4975286077221,4991467022253)⟩,⟨powerIntervalFromScaled (136173603235690583/250000000000000000:ℚ) (4100717889886,4106136181801), powerIntervalFromScaled (55993605869855227/100000000000000000:ℚ) (4270179354014,4275565091732)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/128:ℚ) (693637033170,702299492296), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (44731722541/51394944000:ℚ) (7418989121138,7429298053296), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7502276945680,7512311526282)⟩,⟨powerIntervalFromScaled (37157654490634047/125000000000000000:ℚ) (1686324746702,1690776939802), powerIntervalFromScaled (156022526783062091/500000000000000000:ℚ) (1810799007799,1815388318195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10987164879/17131648000:ℚ) (3848008064850,3865138926544), powerIntervalFromScaled (331943657/513949440:ℚ) (3906695396151,3923811276607)⟩,⟨powerIntervalFromScaled (82013907611571547/125000000000000000:ℚ) (5388314732839,5393252377395), powerIntervalFromScaled (334571579597462091/500000000000000000:ℚ) (5546076869618,5550921793990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8740104197/12092928000:ℚ) (4975286077221,4991467022253), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5055933521102,5071997409103)⟩,⟨powerIntervalFromScaled (67661580955371547/125000000000000000:ℚ) (4063195342616,4068619455003), powerIntervalFromScaled (278207678978912091/500000000000000000:ℚ) (4230841246129,4236235443267)⟩⟩]))

private theorem secondLRLRRLChecked : secondLRLRRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def secondLRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (35/128:ℚ) (615523814848,623557173617)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7502276945680,7512311526282), powerIntervalFromScaled (45197464667/51394944000:ℚ) (7586062299880,7595816565231)⟩,⟨powerIntervalFromScaled (293420873876411359/1000000000000000000:ℚ) (1654455261407,1658870195731), powerIntervalFromScaled (4813285943053217/15625000000000000:ℚ) (1776886895694,1781440145030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3906695396151,3923811276607), powerIntervalFromScaled (33427236763/51394944000:ℚ) (3965858115138,3982954743721)⟩,⟨powerIntervalFromScaled (654707056027411359/1000000000000000000:ℚ) (5371402361422,5376349543407), powerIntervalFromScaled (20862764228384559/31250000000000000:ℚ) (5527422764230,5532279002070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5055933521102,5071997409103), powerIntervalFromScaled (6032502379/8223191040:ℚ) (5137274976860,5153214748769)⟩,⟨powerIntervalFromScaled (537681055522611359/1000000000000000000:ℚ) (4023478768222,4028908482221), powerIntervalFromScaled (4317848771978171/7812500000000000:ℚ) (4189283318051,4194685863465)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/128:ℚ) (615523814848,623557173617), powerIntervalFromScaled (17/64:ℚ) (578333349965,586051183646)⟩ ![
    ⟨⟨powerIntervalFromScaled (45197464667/51394944000:ℚ) (7586062299880,7595816565231), powerIntervalFromScaled (267237269/302323200:ℚ) (7670345569397,7679813525765)⟩,⟨powerIntervalFromScaled (289390728511884527/1000000000000000000:ℚ) (1621219836527,1625594945035), powerIntervalFromScaled (60773139293959383/200000000000000000:ℚ) (1741582853135,1746097541317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/51394944000:ℚ) (3965858115138,3982954743721), powerIntervalFromScaled (5610017971/8565824000:ℚ) (4025496720580,4042569789210)⟩,⟨powerIntervalFromScaled (653115102167384527/1000000000000000000:ℚ) (5352249215946,5357207103797), powerIntervalFromScaled (133177222988799383/200000000000000000:ℚ) (5506511815893,5511380625142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6032502379/8223191040:ℚ) (5137274976860,5153214748769), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5219311217718,5235119755562)⟩,⟨powerIntervalFromScaled (533860105532184527/1000000000000000000:ℚ) (3981595399239,3987030391298), powerIntervalFromScaled (109748885754359383/200000000000000000:ℚ) (4145533818069,4150944492194)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (578333349965,586051183646), powerIntervalFromScaled (33/128:ℚ) (542379836694,549781974002)⟩ ![
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7670345569397,7679813525765), powerIntervalFromScaled (15221068931/17131648000:ℚ) (7755127138204,7764302761938)⟩,⟨powerIntervalFromScaled (142585658938812113/500000000000000000:ℚ) (1586654634669,1590987251612), powerIntervalFromScaled (149745905628077157/500000000000000000:ℚ) (1704923996968,1709397520698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (4025496720580,4042569789210), powerIntervalFromScaled (33892978889/51394944000:ℚ) (4085611708307,4102656871641)⟩,⟨powerIntervalFromScaled (325667953453662113/500000000000000000:ℚ) (5330869130155,5335838848779), powerIntervalFromScaled (331988348068927157/500000000000000000:ℚ) (5483359071606,5488241662850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5219311217718,5235119755562), powerIntervalFromScaled (153043347601/205579776000:ℚ) (5302043012053,5317713139260)⟩,⟨powerIntervalFromScaled (264915140072712113/500000000000000000:ℚ) (3937573973369,3943013809426), powerIntervalFromScaled (272297623212027157/500000000000000000:ℚ) (4099622498202,4105040967261)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/128:ℚ) (542379836694,549781974002), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (15221068931/17131648000:ℚ) (7755127138204,7764302761938), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7840407388604,7849284626244)⟩,⟨powerIntervalFromScaled (140381586974684231/500000000000000000:ℚ) (1550797754885,1555085111802), powerIntervalFromScaled (294929229626850551/1000000000000000000:ℚ) (1666949347980,1671378996739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/51394944000:ℚ) (4085611708307,4102656871641), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860)⟩,⟨powerIntervalFromScaled (324684995943884231/500000000000000000:ℚ) (5307277004309,5312259630402), powerIntervalFromScaled (661880772616550551/1000000000000000000:ℚ) (5457980653229,5462878185050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153043347601/205579776000:ℚ) (5302043012053,5317713139260), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5385471123464,5400995605176)⟩,⟨powerIntervalFromScaled (262796038028084231/500000000000000000:ℚ) (3891444755382,3896888885095), powerIntervalFromScaled (540237642241950551/1000000000000000000:ℚ) (4051580635929,4057006446188)⟩⟩]))

private theorem secondLRLRRRChecked : secondLRLRRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split secondLRLRRL secondLRLRRR

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondLRLRRLChecked secondLRLRRRChecked

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (31/128:ℚ) (474161411439,480933123852)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7840407388604,7849284626244), powerIntervalFromScaled (46128948919/51394944000:ℚ) (7926186701248,7934759469635)⟩,⟨powerIntervalFromScaled (138083421697448207/500000000000000000:ℚ) (1513689295414,1517928517275), powerIntervalFromScaled (290178552933035409/1000000000000000000:ℚ) (1627699890568,1632082842746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860), powerIntervalFromScaled (2290581401/3426329600:ℚ) (4207272799421,4224248968028)⟩,⟨powerIntervalFromScaled (323608946777798207/500000000000000000:ℚ) (5281488811431,5286485368847), powerIntervalFromScaled (659598934669735409/1000000000000000000:ℚ) (5430393764494,5435307338860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5385471123464,5400995605176), powerIntervalFromScaled (155274135727/205579776000:ℚ) (5469596310832,5484967854215)⟩,⟨powerIntervalFromScaled (260573002468448207/500000000000000000:ℚ) (3843239561094,3848687312113), powerIntervalFromScaled (535672179447035409/1000000000000000000:ℚ) (4001441057936,4006873630010)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/128:ℚ) (474161411439,480933123852), powerIntervalFromScaled (15/64:ℚ) (441885003486,448342748693)⟩ ![
    ⟨⟨powerIntervalFromScaled (46128948919/51394944000:ℚ) (7926186701248,7934759469635), powerIntervalFromScaled (7726969997/8565824000:ℚ) (8012465455148,8020727641533)⟩,⟨powerIntervalFromScaled (67845722100758453/250000000000000000:ℚ) (1475371423115,1479559524620), powerIntervalFromScaled (142620199958543633/500000000000000000:ℚ) (1587218638647,1591551957825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/3426329600:ℚ) (4207272799421,4224248968028), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4268819880074,4285754885654)⟩,⟨powerIntervalFromScaled (161220040997733453/250000000000000000:ℚ) (5253521604654,5258533059801), powerIntervalFromScaled (328565895049893633/500000000000000000:ℚ) (5400616699171,5405547356867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155274135727/205579776000:ℚ) (5469596310832,5484967854215), powerIntervalFromScaled (15638952979/20557977600:ℚ) (5554419328387,5569630582934)⟩,⟨powerIntervalFromScaled (129123148565733453/250000000000000000:ℚ) (3792991783505,3798442355799), powerIntervalFromScaled (265449719479343633/500000000000000000:ℚ) (3949238166039,3954676789250)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (441885003486,448342748693), powerIntervalFromScaled (29/128:ℚ) (410822537501,416967667726)⟩ ![
    ⟨⟨powerIntervalFromScaled (7726969997/8565824000:ℚ) (8012465455148,8020727641533), powerIntervalFromScaled (9318938209/10278988800:ℚ) (8099244027693,8107189489851)⟩,⟨powerIntervalFromScaled (266411887587539083/1000000000000000000:ℚ) (1435888450355,1440022332420), powerIntervalFromScaled (280115407753749731/1000000000000000000:ℚ) (1545550708462,1549831339879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4268819880074,4285754885654), powerIntervalFromScaled (34824463141/51394944000:ℚ) (4330845297611,4347734647629)⟩,⟨powerIntervalFromScaled (642357371809739083/1000000000000000000:ℚ) (5223393525717,5228420783003), powerIntervalFromScaled (654479965261149731/1000000000000000000:ℚ) (5368668850490,5373617566595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15638952979/20557977600:ℚ) (5554419328387,5569630582934), powerIntervalFromScaled (157504923853/205579776000:ℚ) (5639940925765,5654984483600)⟩,⟨powerIntervalFromScaled (511632388212639083/1000000000000000000:ℚ) (3740736421287,3746188881512), powerIntervalFromScaled (525920020429849731/1000000000000000000:ℚ) (3895007965400,3900451792195)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/128:ℚ) (410822537501,416967667726), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (9318938209/10278988800:ℚ) (8099244027693,8107189489851), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8186522794663,8194145360997)⟩,⟨powerIntervalFromScaled (130627218489253353/500000000000000000:ℚ) (1395286920261,1399363366699), powerIntervalFromScaled (10992169327720969/40000000000000000:ℚ) (1502743399138,1506968166346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/51394944000:ℚ) (4330845297611,4347734647629), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4393349533686,4410188699258)⟩,⟨powerIntervalFromScaled (319825051576203353/500000000000000000:ℚ) (5191123814731,5196167712043), powerIntervalFromScaled (26065764248048969/40000000000000000:ℚ) (5334570721932,5339538401334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157504923853/205579776000:ℚ) (5639940925765,5654984483600), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5726161848074,5741030244247)⟩,⟨powerIntervalFromScaled (253282974326753353/500000000000000000:ℚ) (3686510109781,3691963385715), powerIntervalFromScaled (20829381735432969/40000000000000000:ℚ) (3838788095264,3844236135692)⟩⟩]))

private theorem secondLRRLLLChecked : secondLRRLLL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) false)=true :=
  by decide +kernel

private def secondLRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (13/64:ℚ) (324856277450,330075758247)⟩ ![
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8186522794663,8194145360997), powerIntervalFromScaled (23646652117/25697472000:ℚ) (8362582407057,8369540550003)⟩,⟨powerIntervalFromScaled (123558328047716341/500000000000000000:ℚ) (1285912367008,1289825219990), powerIntervalFromScaled (5448080059638819/20000000000000000:ℚ) (1483523919843,1487723020033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4393349533686,4410188699258), powerIntervalFromScaled (3552307633/5139494400:ℚ) (4519796374441,4536521439963)⟩,⟨powerIntervalFromScaled (315209283549716341/500000000000000000:ℚ) (5081567338479,5086665502239), powerIntervalFromScaled (13034426581592819/20000000000000000:ℚ) (5335498326524,5340465494310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5726161848074,5741030244247), powerIntervalFromScaled (80425553021/102789888000:ℚ) (5900704625609,5915200076786)⟩,⟨powerIntervalFromScaled (246275351708566341/500000000000000000:ℚ) (3537825690445,3543275088702), powerIntervalFromScaled (10368801952816819/20000000000000000:ℚ) (3813995400103,3819444912286)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (324856277450,330075758247), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (23646652117/25697472000:ℚ) (8362582407057,8369540550003), powerIntervalFromScaled (397992053/428291200:ℚ) (8540647266980,8546915950365)⟩,⟨powerIntervalFromScaled (235776091781744057/1000000000000000000:ℚ) (1200260062170,1204035217278), powerIntervalFromScaled (260589764168197189/1000000000000000000:ℚ) (1390081386287,1394150343191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/5139494400:ℚ) (4519796374441,4536521439963), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4648164201556,4664756619701)⟩,⟨powerIntervalFromScaled (623992024848144057/1000000000000000000:ℚ) (5005740244493,5010873924170), powerIntervalFromScaled (644868367429797189/1000000000000000000:ℚ) (5253380597565,5258392127268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80425553021/102789888000:ℚ) (5900704625609,5915200076786), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6078053533446,6092145502244)⟩,⟨powerIntervalFromScaled (481253136593844057/1000000000000000000:ℚ) (3419400800869,3424840505400), powerIntervalFromScaled (506777542312997189/1000000000000000000:ℚ) (3688769755430,3694223020845)⟩⟩])

private theorem secondLRRLLRChecked : secondLRRLLR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) true)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split secondLRRLLL secondLRRLLR

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRRLLLChecked secondLRRLLRChecked

private def secondLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8540647266980,8546915950365), powerIntervalFromScaled (12172632653/12848736000:ℚ) (8902804504482,8907618237210)⟩,⟨powerIntervalFromScaled (102782773970738609/500000000000000000:ℚ) (981519839946,984900468991), powerIntervalFromScaled (126392514992504613/500000000000000000:ℚ) (1329423029360,1333402552489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4648164201556,4664756619701), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4910677802190,4926948148046)⟩,⟨powerIntervalFromScaled (301816278428938609/500000000000000000:ℚ) (4767931100424,4773165012357), powerIntervalFromScaled (321016668263704613/500000000000000000:ℚ) (5219527782389,5224557048660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6078053533446,6092145502244), powerIntervalFromScaled (492774913/604646400:ℚ) (6441192887436,6454384498867)⟩,⟨powerIntervalFromScaled (225444460887888609/500000000000000000:ℚ) (3107562191544,3112946724526), powerIntervalFromScaled (249522201669204613/500000000000000000:ℚ) (3606473421343,3611925737176)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (12172632653/12848736000:ℚ) (8902804504482,8907618237210), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9273017816366,9276273700998)⟩,⟨powerIntervalFromScaled (89415958317239299/500000000000000000:ℚ) (800055802487,803054547261), powerIntervalFromScaled (112255420094510807/500000000000000000:ℚ) (1117061752335,1120694470575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4910677802190,4926948148046), powerIntervalFromScaled (157715779/214145600:ℚ) (5180919904950,5196790608886)⟩,⟨powerIntervalFromScaled (293390112922839299/500000000000000000:ℚ) (4573897597622,4579200315611), powerIntervalFromScaled (311861755209110807/500000000000000000:ℚ) (5002579938718,5007715061881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (492774913/604646400:ℚ) (6441192887436,6454384498867), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6815625543845,6827789350742)⟩,⟨powerIntervalFromScaled (211840175830039299/500000000000000000:ℚ) (2836332666511,2841631621110), powerIntervalFromScaled (235336000946810807/500000000000000000:ℚ) (3309657258193,3315082559034)⟩⟩])

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9273017816366,9276273700998), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (31031751568971281/1000000000000000000:ℚ) (61241084625,61705069125), powerIntervalFromScaled (100194109181812769/500000000000000000:ℚ) (945462335786,948771372008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5180919904950,5196790608886), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (304799004752612769/500000000000000000:ℚ) (4837228427112,4842434906716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6815625543845,6827789350742), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (223063722807862769/500000000000000000:ℚ) (3059529949846,3064901975201)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3075058422747/10000000000000:ℚ) (1772280735535,1776829013199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895)⟩,⟨powerIntervalFromScaled (447202017221/2000000000000:ℚ) (1110425772679,1114046742800), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12193734828114,12205041333519)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15283795990229,15314122813595)⟩,⟨powerIntervalFromScaled (52879784012950363/250000000000000000:ℚ) (1023510959998,1026972489655), powerIntervalFromScaled (346474224806750551/1000000000000000000:ℚ) (2111367783398,2116237414822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9036631243568,9040889913895), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9791021502238,9791983314713)⟩,⟨powerIntervalFromScaled (205739725081449449/1000000000000000000:ℚ) (982740351058,986123368635), powerIntervalFromScaled (79400950471874637/250000000000000000:ℚ) (1858326403298,1862964671876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12193734828114,12205041333519), powerIntervalFromScaled (1172335571/1027898880:ℚ) (13249433701639,13266865670402)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (141748510487450551/1000000000000000000:ℚ) (568894615913,571315422226)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15283795990229,15314122813595), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16272687586654,16309754132959)⟩,⟨powerIntervalFromScaled (16403439785849341/62500000000000000:ℚ) (1404705373722,1408795297947), powerIntervalFromScaled (410790622195200251/1000000000000000000:ℚ) (2710624516999,2715870982541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9791021502238,9791983314713), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10575086722519,10577850236717)⟩,⟨powerIntervalFromScaled (162399767428999749/1000000000000000000:ℚ) (694544501101,697293830912), powerIntervalFromScaled (17926400764094409/62500000000000000:ℚ) (1600152056682,1604501397798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/1027898880:ℚ) (13249433701639,13266865670402), powerIntervalFromScaled (894817157/755808000:ℚ) (14351947290063,14376198439810)⟩,⟨powerIntervalFromScaled (3688675482161841/62500000000000000:ℚ) (157284850959,158255231078), powerIntervalFromScaled (217435052880300251/1000000000000000000:ℚ) (1065787134663,1069327530856)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16272687586654,16309754132959), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16779534435667,16820166099002)⟩,⟨powerIntervalFromScaled (41939616173374689/125000000000000000:ℚ) (2014121528122,2018907879175), powerIntervalFromScaled (104360316225311227/250000000000000000:ℚ) (2775258862231,2780533370085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10575086722519,10577850236717), powerIntervalFromScaled (13421754811/12848736000:ℚ) (10978692856229,10983484063522)⟩,⟨powerIntervalFromScaled (41556734661688773/250000000000000000:ℚ) (718692620389,721501012139), powerIntervalFromScaled (29280394628312811/125000000000000000:ℚ) (1188827221718,1192583324582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14351947290063,14376198439810), powerIntervalFromScaled (61962960739/51394944000:ℚ) (14920836621920,14948764242134)⟩,⟨powerIntervalFromScaled (17930362465987189/125000000000000000:ℚ) (578900398489,581348768025), powerIntervalFromScaled (57575269803611227/250000000000000000:ℚ) (1159587265154,1163293895207)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16779534435667,16820166099002), powerIntervalFromScaled (331943657/256974720:ℚ) (17294670877700,17338999792958)⟩,⟨powerIntervalFromScaled (179003086594625717/500000000000000000:ℚ) (2215277514531,2220228799678), powerIntervalFromScaled (443619360719914249/1000000000000000000:ℚ) (3034325195442,3039690211592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13421754811/12848736000:ℚ) (10978692856229,10983484063522), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11390361688027,11397292885124)⟩,⟨powerIntervalFromScaled (150551330063485751/1000000000000000000:ℚ) (621477002568,624039838929), powerIntervalFromScaled (111038992377274283/500000000000000000:ℚ) (1099345618243,1102946841087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/51394944000:ℚ) (14920836621920,14948764242134), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15501521083517,15533306613771)⟩,⟨powerIntervalFromScaled (86068195907275717/500000000000000000:ℚ) (756491167026,759389602879), powerIntervalFromScaled (263050042801214249/1000000000000000000:ℚ) (1409380545870,1413477125428)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17294670877700,17338999792958), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17555352833637,17601580380445)⟩,⟨powerIntervalFromScaled (394526247295168973/1000000000000000000:ℚ) (2554620087522,2559789349815), powerIntervalFromScaled (441793565985736511/1000000000000000000:ℚ) (3016018863672,3021378594674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11390361688027,11397292885124), powerIntervalFromScaled (27542122811/25697472000:ℚ) (11599225702143,11607269531404)⟩,⟨powerIntervalFromScaled (157637518918363489/1000000000000000000:ℚ) (664866063459,667541092486), powerIntervalFromScaled (195904671672131027/1000000000000000000:ℚ) (914586111756,917832223120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15501521083517,15533306613771), powerIntervalFromScaled (127272103667/102789888000:ℚ) (15796295724014,15830079061737)⟩,⟨powerIntervalFromScaled (215211267876868973/1000000000000000000:ℚ) (1049831698817,1053342627843), powerIntervalFromScaled (264643434114936511/1000000000000000000:ℚ) (1421924711160,1426039034479)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17555352833637,17601580380445), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17818113328069,17866273084269)⟩,⟨powerIntervalFromScaled (404999680024286107/1000000000000000000:ℚ) (2654741797518,2659962178562), powerIntervalFromScaled (453320563011137431/1000000000000000000:ℚ) (3132183549498,3137574066372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27542122811/25697472000:ℚ) (11599225702143,11607269531404), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11810112658777,11819297822938)⟩,⟨powerIntervalFromScaled (151376963121962569/1000000000000000000:ℚ) (626484249275,629060256927), powerIntervalFromScaled (190613033125113893/1000000000000000000:ℚ) (878567833613,881738581468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127272103667/102789888000:ℚ) (15796295724014,15830079061737), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16094030173996,16129857649976)⟩,⟨powerIntervalFromScaled (229093969061986107/1000000000000000000:ℚ) (1150680139767,1154371483192), powerIntervalFromScaled (279679019581837431/1000000000000000000:ℚ) (1542019064179,1546295153976)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (31/64:ℚ) (2104460107865,2119770678265)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17818113328069,17866273084269), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18082954382183,18133080105049)⟩,⟨powerIntervalFromScaled (83015382637926843/200000000000000000:ℚ) (2752225337884,2757490110950), powerIntervalFromScaled (232227247959488939/500000000000000000:ℚ) (3245705706357,3251120138649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11810112658777,11819297822938), powerIntervalFromScaled (9335954979/8565824000:ℚ) (12023024943876,12033380352476)⟩,⟨powerIntervalFromScaled (72757739669161061/500000000000000000:ℚ) (591214757812,593696697909), powerIntervalFromScaled (37144630747913157/200000000000000000:ℚ) (845696768545,848796826823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16094030173996,16129857649976), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16394728051397,16432646315694)⟩,⟨powerIntervalFromScaled (48533719556466843/200000000000000000:ℚ) (1252093465919,1255952994133), powerIntervalFromScaled (147205558491738939/500000000000000000:ℚ) (1662654316979,1667078923147)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2104460107865,2119770678265), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18082954382183,18133080105049), powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503)⟩,⟨powerIntervalFromScaled (212377684576636957/500000000000000000:ℚ) (2846898591463,2852201576492), powerIntervalFromScaled (95038500229294363/200000000000000000:ℚ) (3356402644042,3361834729041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9335954979/8565824000:ℚ) (12023024943876,12033380352476), powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357)⟩,⟨powerIntervalFromScaled (28011178493625637/200000000000000000:ℚ) (558954940279,561348106661), powerIntervalFromScaled (90618787338713043/500000000000000000:ℚ) (815896876831,818931212603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16394728051397,16432646315694), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131)⟩,⟨powerIntervalFromScaled (127966368037336957/500000000000000000:ℚ) (1353783227254,1357799149777), powerIntervalFromScaled (61767406961854363/200000000000000000:ℚ) (1783549455883,1788109865156)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (65/128:ℚ) (2329497678811,2345336962918)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18484121404642,18537259762655)⟩,⟨powerIntervalFromScaled (221408248273350029/500000000000000000:ℚ) (3026270931735,3031633642790), powerIntervalFromScaled (235976596360109753/500000000000000000:ℚ) (3322884531842,3328311850989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357), powerIntervalFromScaled (18904781021/17131648000:ℚ) (12346196039530,12358361469442)⟩,⟨powerIntervalFromScaled (72968318300540247/500000000000000000:ℚ) (593727162946,596215905135), powerIntervalFromScaled (84187405673549971/500000000000000000:ℚ) (732359594374,735200876515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131), powerIntervalFromScaled (617298743/483717120:ℚ) (16851339141974,16892481751012)⟩,⟨powerIntervalFromScaled (138833995375450029/500000000000000000:ℚ) (1525777312996,1530032361362), powerIntervalFromScaled (153737695777959753/500000000000000000:ℚ) (1772023232400,1776571231604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2329497678811,2345336962918), powerIntervalFromScaled (33/64:ℚ) (2407232436250,2423230279072)⟩ ![
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18484121404642,18537259762655), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18618886194418,18673045835605)⟩,⟨powerIntervalFromScaled (13983027660110301/31250000000000000:ℚ) (3072916921253,3078292544140), powerIntervalFromScaled (476919459818662341/1000000000000000000:ℚ) (3374315740691,3379750169065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18904781021/17131648000:ℚ) (12346196039530,12358361469442), powerIntervalFromScaled (28473607063/25697472000:ℚ) (12454934957801,12467718404789)⟩,⟨powerIntervalFromScaled (143613283262937659/1000000000000000000:ℚ) (579909625297,582360760643), powerIntervalFromScaled (5197989105864699/31250000000000000:ℚ) (719382390622,722192451531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (617298743/483717120:ℚ) (16851339141974,16892481751012), powerIntervalFromScaled (131733679919/102789888000:ℚ) (17005028425972,17047269484020)⟩,⟨powerIntervalFromScaled (8880583089272801/31250000000000000:ℚ) (1578557358414,1582879860679), powerIntervalFromScaled (314341824660162341/1000000000000000000:ℚ) (1830388888149,1834998599518)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2407232436250,2423230279072), powerIntervalFromScaled (67/128:ℚ) (2486333554497,2502480734568)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18618886194418,18673045835605), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18754172622354,18809362119260)⟩,⟨powerIntervalFromScaled (56499546185662651/125000000000000000:ℚ) (3118767876659,3124155168734), powerIntervalFromScaled (385428013858019/800000000000000:ℚ) (3424947296493,3430387589042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28473607063/25697472000:ℚ) (12454934957801,12467718404789), powerIntervalFromScaled (57180085189/51394944000:ℚ) (12564181972453,12577590817136)⟩,⟨powerIntervalFromScaled (113113690311901/800000000000000:ℚ) (566797083667,569212078858), powerIntervalFromScaled (20549844272049849/125000000000000000:ℚ) (707124626478,709904877880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (17005028425972,17047269484020), powerIntervalFromScaled (264582753901/205579776000:ℚ) (17159461240708,17202812646739)⟩,⟨powerIntervalFromScaled (36326324080087651/125000000000000000:ℚ) (1631257019221,1635644260789), powerIntervalFromScaled (256904056056339/800000000000000:ℚ) (1888678622823,1893347211322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2486333554497,2502480734568), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18754172622354,18809362119260), powerIntervalFromScaled (1017399767/755808000:ℚ) (18889980935573,18946208882752)⟩,⟨powerIntervalFromScaled (456434651864459007/1000000000000000000:ℚ) (3163805183489,3169202965245), powerIntervalFromScaled (486549539668127807/1000000000000000000:ℚ) (3474759575484,3480204555130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57180085189/51394944000:ℚ) (12564181972453,12577590817136), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12673937373857,12687979022124)⟩,⟨powerIntervalFromScaled (139273446394672193/1000000000000000000:ℚ) (554379025938,556759379786), powerIntervalFromScaled (162564413125640993/1000000000000000000:ℚ) (695577937554,698329820195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264582753901/205579776000:ℚ) (17159461240708,17202812646739), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17314638026068,17359111718030)⟩,⟨powerIntervalFromScaled (296963513699859007/1000000000000000000:ℚ) (1683847162591,1688296491374), powerIntervalFromScaled (327839823195927807/1000000000000000000:ℚ) (1946863045582,1951587744201)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (69/128:ℚ) (2648647177124,2665064468268)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18889980935573,18946208882752), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19026311380483,19083586394441)⟩,⟨powerIntervalFromScaled (115192859633796477/250000000000000000:ℚ) (3208010702228,3213417856105), powerIntervalFromScaled (245606352862679293/500000000000000000:ℚ) (3523733423406,3529181979865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12673937373857,12687979022124), powerIntervalFromScaled (11529165463/10278988800:ℚ) (12784201451372,12798883334300)⟩,⟨powerIntervalFromScaled (68628800144370707/500000000000000000:ℚ) (542645278626,544992520545), powerIntervalFromScaled (40208229409103523/250000000000000000:ℚ) (684734340404,687459322614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17314638026068,17359111718030), powerIntervalFromScaled (266813542027/205579776000:ℚ) (17470559220345,17516167175038)⟩,⟨powerIntervalFromScaled (75809286896171477/250000000000000000:ℚ) (1736299527497,1740808354147), powerIntervalFromScaled (167235391892529293/500000000000000000:ℚ) (2004913586361,2009691696230)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2648647177124,2665064468268), powerIntervalFromScaled (139/256:ℚ) (2690084332767,2706563039052)⟩ ![
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19026311380483,19083586394441), powerIntervalFromScaled (139064981501/102789888000:ℚ) (19094672479129,19152474264512)⟩,⟨powerIntervalFromScaled (117431182674361253/250000000000000000:ℚ) (3299888248899,3305312008856), powerIntervalFromScaled (122218033233525911/250000000000000000:ℚ) (3499124800855,3504571686938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11529165463/10278988800:ℚ) (12784201451372,12798883334300), powerIntervalFromScaled (38508175231/34263296000:ℚ) (12839524333819,12854529128584)⟩,⟨powerIntervalFromScaled (35230595164674089/250000000000000000:ℚ) (564036307339,566443636335), powerIntervalFromScaled (38621565553413747/250000000000000000:ℚ) (645455696838,648081072591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (266813542027/205579776000:ℚ) (17470559220345,17516167175038), powerIntervalFromScaled (534742478117/411159552000:ℚ) (17548799107363,17594978696830)⟩,⟨powerIntervalFromScaled (78537378670911253/250000000000000000:ℚ) (1828746042353,1833354054845), powerIntervalFromScaled (83280644041475911/250000000000000000:ℚ) (1993066798226,1997834212854)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (139/256:ℚ) (2690084332767,2706563039052), powerIntervalFromScaled (35/64:ℚ) (2731865737148,2748403358595)⟩ ![
    ⟨⟨powerIntervalFromScaled (139064981501/102789888000:ℚ) (19094672479129,19152474264512), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19163164202777,19221494921920)⟩,⟨powerIntervalFromScaled (94368509913500089/200000000000000000:ℚ) (3321741566797,3327168714627), powerIntervalFromScaled (491101372070198177/1000000000000000000:ℚ) (3522561625287,3528010107994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38508175231/34263296000:ℚ) (12839524333819,12854529128584), powerIntervalFromScaled (28939349189/25697472000:ℚ) (12894974493346,12910304067130)⟩,⟨powerIntervalFromScaled (140017713408801823/1000000000000000000:ℚ) (558731382982,561123924702), powerIntervalFromScaled (30734452992699911/200000000000000000:ℚ) (640471675431,643084162815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (534742478117/411159552000:ℚ) (17548799107363,17594978696830), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17627225260256,17673979493211)⟩,⟨powerIntervalFromScaled (63451042478180089/200000000000000000:ℚ) (1855334448206,1859969688406), powerIntervalFromScaled (336349829199298177/1000000000000000000:ℚ) (2021462128515,2026255004744)⟩⟩]))

private theorem secondRRLLLRLChecked : secondRRLLLRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2731865737148,2748403358595), powerIntervalFromScaled (141/256:ℚ) (2773991760630,2790585770046)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19163164202777,19221494921920), powerIntervalFromScaled (46510241209/34263296000:ℚ) (19231786582030,19290648399995)⟩,⟨powerIntervalFromScaled (236967426787691313/500000000000000000:ℚ) (3343376659914,3348806951967), powerIntervalFromScaled (123326268171764297/250000000000000000:ℚ) (3545778868199,3551228704809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28939349189/25697472000:ℚ) (12894974493346,12910304067130), powerIntervalFromScaled (115990267819/102789888000:ℚ) (12950551965842,12966208188955)⟩,⟨powerIntervalFromScaled (34784737104235703/250000000000000000:ℚ) (553593659969,555971809170), powerIntervalFromScaled (76442058683858687/500000000000000000:ℚ) (635657669072,638257653054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17627225260256,17673979493211), powerIntervalFromScaled (536973266243/411159552000:ℚ) (17705837733367,17753169623350)⟩,⟨powerIntervalFromScaled (160170479661641313/500000000000000000:ℚ) (1881872788074,1886534641302), powerIntervalFromScaled (84889298755639297/250000000000000000:ℚ) (2049808904329,2054626608764)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (141/256:ℚ) (2773991760630,2790585770046), powerIntervalFromScaled (71/128:ℚ) (2816462771334,2833110614453)⟩ ![
    ⟨⟨powerIntervalFromScaled (46510241209/34263296000:ℚ) (19231786582030,19290648399995), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19300539647444,19359934732019)⟩,⟨powerIntervalFromScaled (476001607321749643/1000000000000000000:ℚ) (3364791419180,3370224619177), powerIntervalFromScaled (49548319634741553/100000000000000000:ℚ) (3568774318722,3574225274312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115990267819/102789888000:ℚ) (12950551965842,12966208188955), powerIntervalFromScaled (19370523147/17131648000:ℚ) (13006256787131,13022241533007)⟩,⟨powerIntervalFromScaled (13828612355378447/100000000000000000:ℚ) (548622072907,550986227569), powerIntervalFromScaled (152121854297050357/1000000000000000000:ℚ) (631012783604,633600652120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536973266243/411159552000:ℚ) (17705837733367,17753169623350), powerIntervalFromScaled (269044330153/205579776000:ℚ) (17784636580946,17832549146309)⟩,⟨powerIntervalFromScaled (323406722455449643/1000000000000000000:ℚ) (1908357828727,1913045688273), powerIntervalFromScaled (34274463777641553/100000000000000000:ℚ) (2078103832501,2082945740130)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2816462771334,2833110614453), powerIntervalFromScaled (143/256:ℚ) (2859279135168,2875978230792)⟩ ![
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19300539647444,19359934732019), powerIntervalFromScaled (139996465753/102789888000:ℚ) (19369423429533,19429353951230)⟩,⟨powerIntervalFromScaled (59755346954527119/125000000000000000:ℚ) (3385983763183,3391419642143), powerIntervalFromScaled (248817852431218077/500000000000000000:ℚ) (3591545793576,3596997640948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19370523147/17131648000:ℚ) (13006256787131,13022241533007), powerIntervalFromScaled (23291201989/20557977600:ℚ) (13062088992977,13078404138167)⟩,⟨powerIntervalFromScaled (68729638221931923/500000000000000000:ℚ) (543815583689,546166144926), powerIntervalFromScaled (18923188799385381/125000000000000000:ℚ) (626536153123,629112296993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269044330153/205579776000:ℚ) (17784636580946,17832549146309), powerIntervalFromScaled (539204054369/411159552000:ℚ) (17863621857142,17912118121047)⟩,⟨powerIntervalFromScaled (40806558623302119/125000000000000000:ℚ) (1934786381518,1939499648637), powerIntervalFromScaled (172956060922068077/500000000000000000:ℚ) (2106343663351,2111209157542)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (143/256:ℚ) (2859279135168,2875978230792), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (139996465753/102789888000:ℚ) (19369423429533,19429353951230), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19438437958766,19498906090814)⟩,⟨powerIntervalFromScaled (480058323575376459/1000000000000000000:ℚ) (3406951637967,3412389974121), powerIntervalFromScaled (1952197501123593/3906250000000000:ℚ) (3614091136851,3619543656450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23291201989/20557977600:ℚ) (13062088992977,13078404138167), powerIntervalFromScaled (429003239/377904000:ℚ) (13118048619083,13134696043254)⟩,⟨powerIntervalFromScaled (133455512176133/976562500000000:ℚ) (539173182222,541510554193), powerIntervalFromScaled (150675120080223541/1000000000000000000:ℚ) (622226940594,624791753430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (539204054369/411159552000:ℚ) (17863621857142,17912118121047), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17942793616009,17991876606418)⟩,⟨powerIntervalFromScaled (329478166336276459/1000000000000000000:ℚ) (1961155301386,1965893385284), powerIntervalFromScaled (2727028217562811/7812500000000000:ℚ) (2134525189743,2139413662226)⟩⟩]))

private theorem secondRRLLLRRChecked : secondRRLLLRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split secondRRLLLRL secondRRLLLRR

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLLRLChecked secondRRLLLRRChecked

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (145/256:ℚ) (2945949374975,2962743124952)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19438437958766,19498906090814), powerIntervalFromScaled (140462207879/102789888000:ℚ) (19507583265571,19568591183915)⟩,⟨powerIntervalFromScaled (60256027052360989/125000000000000000:ℚ) (3427693016802,3433133595517), powerIntervalFromScaled (501863724920296429/1000000000000000000:ℚ) (3636408219800,3641861199634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13118048619083,13134696043254), powerIntervalFromScaled (38973917357/34263296000:ℚ) (13174135701089,13191117287016)⟩,⟨powerIntervalFromScaled (135883664769603571/1000000000000000000:ℚ) (534693887170,537018476986), powerIntervalFromScaled (18748839693676511/125000000000000000:ℚ) (618084338461,620638216581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17942793616009,17991876606418), powerIntervalFromScaled (108286968499/82231910400:ℚ) (18022151911506,18071824661175)⟩,⟨powerIntervalFromScaled (41560472767898489/125000000000000000:ℚ) (1987461485892,1992223803716), powerIntervalFromScaled (352187072646296429/1000000000000000000:ℚ) (2162645246170,2167556097027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (145/256:ℚ) (2945949374975,2962743124952), powerIntervalFromScaled (73/128:ℚ) (2989803971958,3006641070594)⟩ ![
    ⟨⟨powerIntervalFromScaled (140462207879/102789888000:ℚ) (19507583265571,19568591183915), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19576859380329,19638409263626)⟩,⟨powerIntervalFromScaled (242006209833642607/500000000000000000:ℚ) (3448205899985,3453648513681), powerIntervalFromScaled (20157566451841769/40000000000000000:ℚ) (3658494940629,3663948176192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38973917357/34263296000:ℚ) (13174135701089,13191117287016), powerIntervalFromScaled (58577311567/51394944000:ℚ) (13230350274574,13247667908138)⟩,⟨powerIntervalFromScaled (5405398970110231/40000000000000000:ℚ) (530376746662,532688964302), powerIntervalFromScaled (74666168390457393/500000000000000000:ℚ) (614107569249,616650911593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108286968499/82231910400:ℚ) (18022151911506,18071824661175), powerIntervalFromScaled (271275118279/205579776000:ℚ) (18101696797494,18151962343965)⟩,⟨powerIntervalFromScaled (167734642130392607/500000000000000000:ℚ) (2013701874303,2018487851122), powerIntervalFromScaled (14211778773197769/40000000000000000:ℚ) (2190700707885,2195633345529)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2989803971958,3006641070594), powerIntervalFromScaled (147/256:ℚ) (3034005364148,3050883123860)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19576859380329,19638409263626), powerIntervalFromScaled (9395196667/6852659200:ℚ) (19646266333381,19708360362996)⟩,⟨powerIntervalFromScaled (24297544951916583/50000000000000000:ℚ) (3468488314632,3473932762704), powerIntervalFromScaled (252994416092934149/500000000000000000:ℚ) (3680349224301,3685802518491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58577311567/51394944000:ℚ) (13230350274574,13247667908138), powerIntervalFromScaled (117387494197/102789888000:ℚ) (13286692375058,13304347945239)⟩,⟨powerIntervalFromScaled (67206204794915851/500000000000000000:ℚ) (526220839026,528521097246), powerIntervalFromScaled (7435000576858417/50000000000000000:ℚ) (610295886161,612829094200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (18101696797494,18151962343965), powerIntervalFromScaled (31980331213/24185856000:ℚ) (18181428327741,18232289713335)⟩,⟨powerIntervalFromScaled (16921732037741583/50000000000000000:ℚ) (2039873446701,2044682515492), powerIntervalFromScaled (179190883609884149/500000000000000000:ℚ) (2218688490053,2223642331213)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (147/256:ℚ) (3034005364148,3050883123860), powerIntervalFromScaled (37/64:ℚ) (3078553906812,3095469613750)⟩ ![
    ⟨⟨powerIntervalFromScaled (9395196667/6852659200:ℚ) (19646266333381,19708360362996), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19715804155022,19778444515027)⟩,⟨powerIntervalFromScaled (390290896372101/800000000000000:ℚ) (3488538314492,3493984403225), powerIntervalFromScaled (127003175148273547/250000000000000000:ℚ) (3701969022347,3707422185384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117387494197/102789888000:ℚ) (13286692375058,13304347945239), powerIntervalFromScaled (1960339421/1713164800:ℚ) (13343162037999,13361157436874)⟩,⟨powerIntervalFromScaled (33429001805551453/250000000000000000:ℚ) (522225273497,524513987744), powerIntervalFromScaled (118475020293739/800000000000000:ℚ) (606648573659,609172051313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31980331213/24185856000:ℚ) (18181428327741,18232289713335), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18261346555918,18312806827728)⟩,⟨powerIntervalFromScaled (273103855920901/800000000000000:ℚ) (2065973223136,2070804824765), powerIntervalFromScaled (90362232965798547/250000000000000000:ℚ) (2246605546941,2251580016643)⟩⟩]))

private theorem secondRRLLRLLChecked : secondRRLLRLL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3078553906812,3095469613750), powerIntervalFromScaled (149/256:ℚ) (3123449953166,3140400867346)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19715804155022,19778444515027), powerIntervalFromScaled (141393692131/102789888000:ℚ) (19785472875506,19848661752674)⟩,⟨powerIntervalFromScaled (244875275046229463/500000000000000000:ℚ) (3508353979747,3513801522234), powerIntervalFromScaled (127502682437529393/250000000000000000:ℚ) (3723352312670,3728805162019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1960339421/1713164800:ℚ) (13343162037999,13361157436874), powerIntervalFromScaled (117853236323/102789888000:ℚ) (13399759298794,13418096421532)⟩,⟨powerIntervalFromScaled (33261450841020607/250000000000000000:ℚ) (518389190927,520666779252), powerIntervalFromScaled (73756830804920537/500000000000000000:ℚ) (603164948046,605679101597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18261346555918,18312806827728), powerIntervalFromScaled (545896418747/411159552000:ℚ) (18341451535604,18393513745486)⟩,⟨powerIntervalFromScaled (172152395091029463/500000000000000000:ℚ) (2091998262804,2096851846004), powerIntervalFromScaled (91123982257829393/250000000000000000:ℚ) (2274448871144,2279443402687)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (149/256:ℚ) (3123449953166,3140400867346), powerIntervalFromScaled (75/128:ℚ) (3168693854405,3185677209834)⟩ ![
    ⟨⟨powerIntervalFromScaled (141393692131/102789888000:ℚ) (19785472875506,19848661752674), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19855272525044,19919012108848)⟩,⟨powerIntervalFromScaled (245805827137414827/500000000000000000:ℚ) (3527933416835,3533382232898), powerIntervalFromScaled (255991441558111673/500000000000000000:ℚ) (3744497099377,3749949459661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117853236323/102789888000:ℚ) (13399759298794,13418096421532), powerIntervalFromScaled (59043053693/51394944000:ℚ) (13456484192781,13475164937636)⟩,⟨powerIntervalFromScaled (66200917002488327/500000000000000000:ℚ) (514711764481,516978647452), powerIntervalFromScaled (73479851698185173/500000000000000000:ℚ) (599844358029,602349596035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (545896418747/411159552000:ℚ) (18341451535604,18393513745486), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18421743320280,18474410524850)⟩,⟨powerIntervalFromScaled (173604760142314827/500000000000000000:ℚ) (2117945663263,2122820684613), powerIntervalFromScaled (183761362358211673/500000000000000000:ℚ) (2302215492831,2307229527767)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3168693854405,3185677209834), powerIntervalFromScaled (151/256:ℚ) (3214285959727,3231298964528)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19855272525044,19919012108848), powerIntervalFromScaled (141859434257/102789888000:ℚ) (19925203133803,19989495616410)⟩,⟨powerIntervalFromScaled (30840431223346373/62500000000000000:ℚ) (3547274758274,3552724674377), powerIntervalFromScaled (102785824874720511/200000000000000000:ℚ) (3765401412590,3770853115509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59043053693/51394944000:ℚ) (13456484192781,13475164937636), powerIntervalFromScaled (39439659483/34263296000:ℚ) (13513336755237,13532363023546)⟩,⟨powerIntervalFromScaled (26356826982559489/200000000000000000:ℚ) (511192200331,513448800950), powerIntervalFromScaled (9151995853297377/62500000000000000:ℚ) (596686185276,599182918486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18421743320280,18474410524850), powerIntervalFromScaled (548127206873/411159552000:ℚ) (18502221963337,18555497223958)⟩,⟨powerIntervalFromScaled (21880873693571373/62500000000000000:ℚ) (2143812559673,2148708483573), powerIntervalFromScaled (74105857025680511/200000000000000000:ℚ) (2329902479020,2334935467125)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (151/256:ℚ) (3214285959727,3231298964528), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (141859434257/102789888000:ℚ) (19925203133803,19989495616410), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19995264731908,20060112308179)⟩,⟨powerIntervalFromScaled (7738378949276109/15625000000000000:ℚ) (3566376162478,3571827011648), powerIntervalFromScaled (515849417425445937/1000000000000000000:ℚ) (3786063308282,3791514192534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39439659483/34263296000:ℚ) (13513336755237,13532363023546), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13570317021381,13589690717559)⟩,⟨powerIntervalFromScaled (131192741636554063/1000000000000000000:ℚ) (507829738335,510076481952), powerIntervalFromScaled (1140081133616633/7812500000000000:ℚ) (593689844958,596178486228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548127206873/411159552000:ℚ) (18502221963337,18555497223958), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18582887518070,18636773900850)⟩,⟨powerIntervalFromScaled (689371358802873/1953125000000000:ℚ) (2169596124063,2174512422711), powerIntervalFromScaled (373515576692545937/1000000000000000000:ℚ) (2357506932884,2362558332138)⟩⟩]))

private theorem secondRRLLRLRChecked : secondRRLLRLR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split secondRRLLRLL secondRRLLRLR

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLRLLChecked secondRRLLRLRChecked

private def secondRRLLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (153/256:ℚ) (3306516169564,3323579994578)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19995264731908,20060112308179), powerIntervalFromScaled (2790689733/2015488000:ℚ) (20065457349442,20130862216927)⟩,⟨powerIntervalFromScaled (248519840391116759/500000000000000000:ℚ) (3585235813605,3590687435344), powerIntervalFromScaled (103548745278592601/200000000000000000:ℚ) (3806480868114,3811930779309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13570317021381,13589690717559), powerIntervalFromScaled (4751388823/4111595520:ℚ) (13627425026369,13647148057904)⟩,⟨powerIntervalFromScaled (26125537901867399/200000000000000000:ℚ) (504623652708,506860966937), powerIntervalFromScaled (72727545135233241/500000000000000000:ℚ) (590854786279,593335750491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18582887518070,18636773900850), powerIntervalFromScaled (550357994999/411159552000:ℚ) (18663740037682,18718240613463)⟩,⟨powerIntervalFromScaled (177900979699216759/500000000000000000:ℚ) (2195293564634,2200229717997), powerIntervalFromScaled (75296313209312601/200000000000000000:ℚ) (2385025993077,2390095269634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (153/256:ℚ) (3306516169564,3323579994578), powerIntervalFromScaled (77/128:ℚ) (3353154962703,3370239907412)⟩ ![
    ⟨⟨powerIntervalFromScaled (2790689733/2015488000:ℚ) (20065457349442,20130862216927), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20135781016445,20201745375379)⟩,⟨powerIntervalFromScaled (124699287706314043/250000000000000000:ℚ) (3603851921388,3609304161589), powerIntervalFromScaled (129903003903084321/250000000000000000:ℚ) (3826652199273,3832100989846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4751388823/4111595520:ℚ) (13627425026369,13647148057904), powerIntervalFromScaled (19836265273/17131648000:ℚ) (13684660805301,13704735082752)⟩,⟨powerIntervalFromScaled (32522253412590679/250000000000000000:ℚ) (501573252677,503801567313), powerIntervalFromScaled (36251520370510957/250000000000000000:ℚ) (588180493001,590654196974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (550357994999/411159552000:ℚ) (18663740037682,18718240613463), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18744779575282,18799897419637)⟩,⟨powerIntervalFromScaled (89656354912314043/250000000000000000:ℚ) (2220902125076,2225857620863), powerIntervalFromScaled (94856805009534321/250000000000000000:ℚ) (2412456833091,2417543461250)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3353154962703,3370239907412), powerIntervalFromScaled (155/256:ℚ) (3400143337218,3417246507452)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20135781016445,20201745375379), powerIntervalFromScaled (142790918509/102789888000:ℚ) (20206235762915,20272761816216)⟩,⟨powerIntervalFromScaled (125132157561411353/250000000000000000:ℚ) (3622222720977,3627675431843), powerIntervalFromScaled (521454249632545393/1000000000000000000:ℚ) (3846575434314,3852022963448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19836265273/17131648000:ℚ) (13684660805301,13704735082752), powerIntervalFromScaled (119250462701/102789888000:ℚ) (13742024393216,13762451830204)⟩,⟨powerIntervalFromScaled (129576748968654607/1000000000000000000:ℚ) (498677883133,500897630070), powerIntervalFromScaled (36145847717188647/250000000000000000:ℚ) (585666483939,588133346348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18744779575282,18799897419637), powerIntervalFromScaled (4420710265/3289276416:ℚ) (18826006183887,18881744377109)⟩,⟨powerIntervalFromScaled (90357121532336353/250000000000000000:ℚ) (2246419083919,2251393417552), powerIntervalFromScaled (382352505721845393/1000000000000000000:ℚ) (2439796660627,2444900122801)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (155/256:ℚ) (3400143337218,3417246507452), powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995)⟩ ![
    ⟨⟨powerIntervalFromScaled (142790918509/102789888000:ℚ) (20206235762915,20272761816216), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20276821618809,20343911572073)⟩,⟨powerIntervalFromScaled (100446817320048569/200000000000000000:ℚ) (3640346472791,3645799512747), powerIntervalFromScaled (261635196606281679/500000000000000000:ℚ) (3866248731017,3871694864552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119250462701/102789888000:ℚ) (13742024393216,13762451830204), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13799515825096,13820298338303)⟩,⟨powerIntervalFromScaled (64545465082218321/500000000000000000:ℚ) (495936925257,498148538405), powerIntervalFromScaled (28837410073931431/200000000000000000:ℚ) (583312313457,585772754753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4420710265/3289276416:ℚ) (18826006183887,18881744377109), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18907419916422,18963781543520)⟩,⟨powerIntervalFromScaled (72842225739488569/200000000000000000:ℚ) (2271841753899,2276834428482), powerIntervalFromScaled (192628695178631679/500000000000000000:ℚ) (2467042716994,2472162503683)⟩⟩]))

private theorem secondRRLLRRLChecked : secondRRLLRRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995), powerIntervalFromScaled (157/256:ℚ) (3495170186792,3512301024596)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20276821618809,20343911572073), powerIntervalFromScaled (28651332127/20557977600:ℚ) (20347538614039,20415194675540)⟩,⟨powerIntervalFromScaled (125978371909558419/250000000000000000:ℚ) (3658221462372,3663674695978), powerIntervalFromScaled (262530205659267309/500000000000000000:ℚ) (3885670272233,3891114882586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13799515825096,13820298338303), powerIntervalFromScaled (39905401609/34263296000:ℚ) (13857135135862,13878274645026)⟩,⟨powerIntervalFromScaled (64315795866432691/500000000000000000:ℚ) (493349797143,495553712345), powerIntervalFromScaled (35954272933266581/250000000000000000:ℚ) (581117571941,583572014265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18907419916422,18963781543520), powerIntervalFromScaled (554819571251/411159552000:ℚ) (18989020825721,19046008976411)⟩,⟨powerIntervalFromScaled (91743329349883419/250000000000000000:ℚ) (2297167481354,2302178007642), powerIntervalFromScaled (194070920702817309/500000000000000000:ℚ) (2494192276524,2499327886280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (157/256:ℚ) (3495170186792,3512301024596), powerIntervalFromScaled (79/128:ℚ) (3543209335436,3560349565095)⟩ ![
    ⟨⟨powerIntervalFromScaled (28651332127/20557977600:ℚ) (20347538614039,20415194675540), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20418386778477,20486611159162)⟩,⟨powerIntervalFromScaled (101113360259540389/200000000000000000:ℚ) (3675846000233,3681299298104), powerIntervalFromScaled (65853033640231619/125000000000000000:ℚ) (3904838265754,3910281231829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39905401609/34263296000:ℚ) (13857135135862,13878274645026), powerIntervalFromScaled (11994907589/10278988800:ℚ) (13914882360378,13936380788289)⟩,⟨powerIntervalFromScaled (16024845995680881/125000000000000000:ℚ) (490915954392,493112609348), powerIntervalFromScaled (28694709303999611/200000000000000000:ℚ) (579081886261,581530753360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (554819571251/411159552000:ℚ) (18989020825721,19046008976411), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19070808964526,19128426733224)⟩,⟨powerIntervalFromScaled (73943004493180389/200000000000000000:ℚ) (2322393645637,2327421541999), powerIntervalFromScaled (48875728316006619/125000000000000000:ℚ) (2521242646018,2526393585411)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3543209335436,3560349565095), powerIntervalFromScaled (159/256:ℚ) (3591599412671,3608746039632)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20418386778477,20486611159162), powerIntervalFromScaled (47907467587/34263296000:ℚ) (20489366141955,20558161055439)⟩,⟨powerIntervalFromScaled (31699624731527437/62500000000000000:ℚ) (3693218421735,3698671660448), powerIntervalFromScaled (132140482999029429/250000000000000000:ℚ) (3923750944165,3929192151272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11994907589/10278988800:ℚ) (13914882360378,13936380788289), powerIntervalFromScaled (120181946953/102789888000:ℚ) (13972757533448,13994616805943)⟩,⟨powerIntervalFromScaled (31948123238370571/250000000000000000:ℚ) (488634890708,490824724893), powerIntervalFromScaled (8947277881591313/62500000000000000:ℚ) (577204920208,579648637358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19070808964526,19128426733224), powerIntervalFromScaled (557050359377/411159552000:ℚ) (19152784385486,19211034871303)⟩,⟨powerIntervalFromScaled (23277263394333687/62500000000000000:ℚ) (2347517658548,2352562450939), powerIntervalFromScaled (98462328395629429/250000000000000000:ℚ) (2548191164191,2553356947778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (159/256:ℚ) (3591599412671,3608746039632), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (47907467587/34263296000:ℚ) (20489366141955,20558161055439), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20560476734261,20629844396827)⟩,⟨powerIntervalFromScaled (508795039169688077/1000000000000000000:ℚ) (3710337086950,3715790148961), powerIntervalFromScaled (530273365515204001/1000000000000000000:ℚ) (3942406564725,3947845904488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120181946953/102789888000:ℚ) (13972757533448,13994616805943), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14030760689821,14052982735778)⟩,⟨powerIntervalFromScaled (127412800589695999/1000000000000000000:ℚ) (486506138460,488689593040), powerIntervalFromScaled (142865821681011923/1000000000000000000:ℚ) (575486374924,577925368845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (557050359377/411159552000:ℚ) (19152784385486,19211034871303), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19234947141163,19293833447894)⟩,⟨powerIntervalFromScaled (375136863522788077/1000000000000000000:ℚ) (2372536963788,2377598185711), powerIntervalFromScaled (396672270621904001/1000000000000000000:ℚ) (2575035201160,2580215351446)⟩⟩]))

private theorem secondRRLLRRRChecked : secondRRLLRRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split secondRRLLRRL secondRRLLRRR

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLLRRLChecked secondRRLLRRRChecked

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (161/256:ℚ) (3689433680221,3706584019006)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20560476734261,20629844396827), powerIntervalFromScaled (144188144887/102789888000:ℚ) (20631718585142,20701661215736)⟩,⟨powerIntervalFromScaled (255184950093406193/500000000000000000:ℚ) (3727200380525,3732653154080), powerIntervalFromScaled (531958535450356177/1000000000000000000:ℚ) (3960803409225,3966240779501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14030760689821,14052982735778), powerIntervalFromScaled (7096922887/6046464000:ℚ) (14088891864186,14111478615522)⟩,⟨powerIntervalFromScaled (127059724571043823/1000000000000000000:ℚ) (484529269233,486706786991), powerIntervalFromScaled (71300852128593807/500000000000000000:ℚ) (573925989309,576360688083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19234947141163,19293833447894), powerIntervalFromScaled (559281147503/411159552000:ℚ) (19317297284025,19376822520149)⟩,⟨powerIntervalFromScaled (188908470438506193/500000000000000000:ℚ) (2397449036435,2402526228902), powerIntervalFromScaled (399474665891656177/1000000000000000000:ℚ) (2601772157931,2606966205335)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (161/256:ℚ) (3689433680221,3706584019006), powerIntervalFromScaled (81/128:ℚ) (3738878529780,3756026133811)⟩ ![
    ⟨⟨powerIntervalFromScaled (144188144887/102789888000:ℚ) (20631718585142,20701661215736), powerIntervalFromScaled (962806773/685265920:ℚ) (20703091724303,20773611544532)⟩,⟨powerIntervalFromScaled (511918547430467341/1000000000000000000:ℚ) (3743806711567,3749259090617), powerIntervalFromScaled (533617407768358051/1000000000000000000:ℚ) (3978939783880,3984375088667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7096922887/6046464000:ℚ) (14088891864186,14111478615522), powerIntervalFromScaled (60440280071/51394944000:ℚ) (14147151091174,14170104482840)⟩,⟨powerIntervalFromScaled (126733298400841949/1000000000000000000:ℚ) (482703894359,484875919614), powerIntervalFromScaled (142364124665132659/1000000000000000000:ℚ) (572523540410,574954373399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559281147503/411159552000:ℚ) (19317297284025,19376822520149), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19399834866452,19460002145117)⟩,⟨powerIntervalFromScaled (380476417318767341/1000000000000000000:ℚ) (2422251382428,2427344093929), powerIntervalFromScaled (402256467826858051/1000000000000000000:ℚ) (2628399465907,2633606948725)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3738878529780,3756026133811), powerIntervalFromScaled (163/256:ℚ) (3788675626458,3805817402627)⟩ ![
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (20703091724303,20773611544532), powerIntervalFromScaled (144653887013/102789888000:ℚ) (20774596181410,20845695415536)⟩,⟨powerIntervalFromScaled (513440949753455837/1000000000000000000:ℚ) (3760154513516,3765606397627), powerIntervalFromScaled (26762497431441959/50000000000000000:ℚ) (3996814019196,4002247168551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60440280071/51394944000:ℚ) (14147151091174,14170104482840), powerIntervalFromScaled (8074228747/6852659200:ℚ) (14205538405360,14228860375338)⟩,⟨powerIntervalFromScaled (6321677769548041/50000000000000000:ℚ) (481029665426,483196643956), powerIntervalFromScaled (142153113559444163/1000000000000000000:ℚ) (571278843793,573706241561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19399834866452,19460002145117), powerIntervalFromScaled (561511935629/411159552000:ℚ) (19482559940733,19543372379756)⟩,⟨powerIntervalFromScaled (383115263968355837/1000000000000000000:ℚ) (2446941538079,2452049324537), powerIntervalFromScaled (20250882252541959/50000000000000000:ℚ) (2654914586421,2660135050785)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (163/256:ℚ) (3788675626458,3805817402627), powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395)⟩ ![
    ⟨⟨powerIntervalFromScaled (144653887013/102789888000:ℚ) (20774596181410,20845695415536), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20846231986086,20917912861026)⟩,⟨powerIntervalFromScaled (102987415237112449/200000000000000000:ℚ) (3776242244039,3781693538305), powerIntervalFromScaled (268428062191278899/500000000000000000:ℚ) (4014424469870,4019855379815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8074228747/6852659200:ℚ) (14205538405360,14228860375338), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14264053841260,14287746330556)⟩,⟨powerIntervalFromScaled (63080264332221101/500000000000000000:ℚ) (479506274773,481668653738), powerIntervalFromScaled (28393740283887551/200000000000000000:ℚ) (570191753893,572616148121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561511935629/411159552000:ℚ) (19482559940733,19543372379756), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19565472559070,19626933280925)⟩,⟨powerIntervalFromScaled (77146690423572449/200000000000000000:ℚ) (2471517069593,2476639494332), powerIntervalFromScaled (203879083186228899/500000000000000000:ℚ) (2681315010272,2686548010116)⟩⟩]))

private theorem secondRRLRLLLChecked : secondRRLRLLL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395), powerIntervalFromScaled (165/256:ℚ) (3889327860701,3906448604474)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20846231986086,20917912861026), powerIntervalFromScaled (48373209713/34263296000:ℚ) (20917999167914,20990263913235)⟩,⟨powerIntervalFromScaled (258203447965335747/500000000000000000:ℚ) (3792068384907,3797518999860), powerIntervalFromScaled (538435901568381591/1000000000000000000:ℚ) (4031769514660,4037198107099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14264053841260,14287746330556), powerIntervalFromScaled (121579173331/102789888000:ℚ) (14322697433335,14346762385977)⟩,⟨powerIntervalFromScaled (125914251157418409/1000000000000000000:ℚ) (478133455956,480291683816), powerIntervalFromScaled (70905459275964253/500000000000000000:ℚ) (569262164347,571683987754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19565472559070,19626933280925), powerIntervalFromScaled (112748544751/82231910400:ℚ) (19648572773572,19710684905386)⟩,⟨powerIntervalFromScaled (194165476614535747/500000000000000000:ℚ) (2495975572612,2501112206311), powerIntervalFromScaled (410478000783481591/1000000000000000000:ℚ) (2707598257281,2712843354294)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (165/256:ℚ) (3889327860701,3906448604474), powerIntervalFromScaled (83/128:ℚ) (3940183643816,3957289134655)⟩ ![
    ⟨⟨powerIntervalFromScaled (48373209713/34263296000:ℚ) (20917999167914,20990263913235), powerIntervalFromScaled (72676250101/51394944000:ℚ) (20989897756434,21062748604352)⟩,⟨powerIntervalFromScaled (103570075673098061/200000000000000000:ℚ) (3807631441898,3813081293422), powerIntervalFromScaled (539989246911808931/1000000000000000000:ℚ) (4048847556297,4054273758924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (121579173331/102789888000:ℚ) (14322697433335,14346762385977), powerIntervalFromScaled (20302007399/17131648000:ℚ) (14381469215988,14405908579021)⟩,⟨powerIntervalFromScaled (125694755621291069/1000000000000000000:ℚ) (476910984190,479065510634), powerIntervalFromScaled (28335959018481939/200000000000000000:ℚ) (568490008304,570909694566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112748544751/82231910400:ℚ) (19648572773572,19710684905386), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19731860636262,19794627309809)⟩,⟨powerIntervalFromScaled (78181547786258061/200000000000000000:ℚ) (2520314671763,2525465092418), powerIntervalFromScaled (413177117457508931/1000000000000000000:ℚ) (2733761875867,2739018639459)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3940183643816,3957289134655), powerIntervalFromScaled (167/256:ℚ) (3991392965191,4008480013184)⟩ ![
    ⟨⟨powerIntervalFromScaled (72676250101/51394944000:ℚ) (20989897756434,21062748604352), powerIntervalFromScaled (29117074253/20557977600:ℚ) (21061927781149,21135366966523)⟩,⟨powerIntervalFromScaled (8113554578697711/15625000000000000:ℚ) (3822929944682,3828378953920), powerIntervalFromScaled (67689515915351687/125000000000000000:ℚ) (4065657021371,4071080767582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20302007399/17131648000:ℚ) (14381469215988,14405908579021), powerIntervalFromScaled (122044915457/102789888000:ℚ) (14440369223565,14465184947046)⟩,⟨powerIntervalFromScaled (15687759328110813/125000000000000000:ℚ) (475838676778,477989952642), powerIntervalFromScaled (553028753937291/3906250000000000:ℚ) (567875258721,570293242387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19731860636262,19794627309809), powerIntervalFromScaled (565973511881/411159552000:ℚ) (19815336199074,19878760550765)⟩,⟨powerIntervalFromScaled (6147871578428961/15625000000000000:ℚ) (2544532020229,2549695813113), powerIntervalFromScaled (51981935718376687/125000000000000000:ℚ) (2759803442628,2765071449886)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (167/256:ℚ) (3991392965191,4008480013184), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (29117074253/20557977600:ℚ) (21061927781149,21135366966523), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21134089271518,21208119031848)⟩,⟨powerIntervalFromScaled (260329104829985397/500000000000000000:ℚ) (3837962446734,3843410540001), powerIntervalFromScaled (543016509893176121/1000000000000000000:ℚ) (4082196360230,4087617589035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122044915457/102789888000:ℚ) (14440369223565,14465184947046), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14499397490357,14524591527351)⟩,⟨powerIntervalFromScaled (125336240556523879/1000000000000000000:ℚ) (474916393505,477064870699), powerIntervalFromScaled (70748823049214603/500000000000000000:ℚ) (567417928627,569834645041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (565973511881/411159552000:ℚ) (19815336199074,19878760550765), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19898999513854,19963084684733)⟩,⟨powerIntervalFromScaled (197999525726235397/500000000000000000:ℚ) (2568625299336,2573802056954), powerIntervalFromScaled (418513075181676121/1000000000000000000:ℚ) (2785720561941,2790999397585)⟩⟩]))

private theorem secondRRLRLLRChecked : secondRRLRLLR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLRLL : SmallRowFastTree := .split secondRRLRLLL secondRRLRLLR

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLLChecked secondRRLRLLRChecked

private def secondRRLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (169/256:ℚ) (4094873495701,4111913992624)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21134089271518,21208119031848), powerIntervalFromScaled (146051113391/102789888000:ℚ) (21206382256961,21281004832387)⟩,⟨powerIntervalFromScaled (32626406132349009/62500000000000000:ℚ) (3852727525229,3858174633921), powerIntervalFromScaled (136122590473763739/250000000000000000:ℚ) (4098464046892,4103882702822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14499397490357,14524591527351), powerIntervalFromScaled (40836885861/34263296000:ℚ) (14558554050598,14584128357174)⟩,⟨powerIntervalFromScaled (31299321406561261/250000000000000000:ℚ) (474144037016,476290168446), powerIntervalFromScaled (8840417499907241/62500000000000000:ℚ) (567118071371,569533956590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19898999513854,19963084684733), powerIntervalFromScaled (568204300007/411159552000:ℚ) (19982850632360,20047599768095)⟩,⟨powerIntervalFromScaled (24907095146949009/62500000000000000:ℚ) (2592592218145,2597781540191), powerIntervalFromScaled (105287463866463739/250000000000000000:ℚ) (2811510865566,2816800121909)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (169/256:ℚ) (4094873495701,4111913992624), powerIntervalFromScaled (85/128:ℚ) (4147145337299,4164157678438)⟩ ![
    ⟨⟨powerIntervalFromScaled (146051113391/102789888000:ℚ) (21206382256961,21281004832387), powerIntervalFromScaled (4302470131/3023232000:ℚ) (21278806766858,21354024400154)⟩,⟨powerIntervalFromScaled (261680164228162589/500000000000000000:ℚ) (3867223780951,3872669841455), powerIntervalFromScaled (545937650778693931/1000000000000000000:ℚ) (4114458578945,4119874611966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40836885861/34263296000:ℚ) (14558554050598,14584128357174), powerIntervalFromScaled (61371764323/51394944000:ℚ) (14617838938465,14643795473693)⟩,⟨powerIntervalFromScaled (125085241867406069/1000000000000000000:ℚ) (473521553162,475665792655), powerIntervalFromScaled (70711246089987411/500000000000000000:ℚ) (566975780856,569391271568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (568204300007/411159552000:ℚ) (19982850632360,20047599768095), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20066889606262,20132305857141)⟩,⟨powerIntervalFromScaled (200503582998112589/500000000000000000:ℚ) (2616430513059,2621632006375), powerIntervalFromScaled (423765796477393931/1000000000000000000:ℚ) (2837172012281,2842471289182)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4147145337299,4164157678438), powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376)⟩ ![
    ⟨⟨powerIntervalFromScaled (4302470131/3023232000:ℚ) (21278806766858,21354024400154), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21424050477329,21500464965211)⟩,⟨powerIntervalFromScaled (8104701397026279/15625000000000000:ℚ) (3816810814786,3822260171826), powerIntervalFromScaled (554687063979229069/1000000000000000000:ℚ) (4211572846565,4216970989925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61371764323/51394944000:ℚ) (14617838938465,14643795473693), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14736793833510,14763520715231)⟩,⟨powerIntervalFromScaled (119007361018770931/1000000000000000000:ℚ) (440148247134,442189231353), powerIntervalFromScaled (4606121669675567/31250000000000000:ℚ) (602458522066,604970781193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20066889606262,20132305857141), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20235531326502,20302291276973)⟩,⟨powerIntervalFromScaled (6211080833595029/15625000000000000:ℚ) (2583010668434,2588195007011), powerIntervalFromScaled (434869695155429069/1000000000000000000:ℚ) (2946918259597,2952256548771)⟩⟩])

private theorem secondRRLRLRLChecked : secondRRLRLRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376), powerIntervalFromScaled (87/128:ℚ) (4359783851002,4376650483887)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21424050477329,21500464965211), powerIntervalFromScaled (24535911451/17131648000:ℚ) (21569820637163,21647440982270)⟩,⟨powerIntervalFromScaled (521164549315446897/1000000000000000000:ℚ) (3843440225254,3848887963048), powerIntervalFromScaled (557475311445896409/1000000000000000000:ℚ) (4242672301695,4248064011365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14736793833510,14763520715231), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14856262447804,14883767548191)⟩,⟨powerIntervalFromScaled (118892031962003591/1000000000000000000:ℚ) (439522525163,441561538381), powerIntervalFromScaled (147561115066453103/1000000000000000000:ℚ) (603449669517,605964586259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20235531326502,20302291276973), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20404925086200,20473041392669)⟩,⟨powerIntervalFromScaled (402312634232746897/1000000000000000000:ℚ) (2628937977443,2634145727841), powerIntervalFromScaled (440035352485796409/1000000000000000000:ℚ) (2998423515974,3003778011935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4359783851002,4376650483887), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (24535911451/17131648000:ℚ) (21569820637163,21647440982270), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21716117479955,21794952705894)⟩,⟨powerIntervalFromScaled (65440221973158827/125000000000000000:ℚ) (3868974339104,3874420267577), powerIntervalFromScaled (280078402747877731/500000000000000000:ℚ) (4272649701036,4278034889560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14856262447804,14883767548191), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14976245052773,15004536267849)⟩,⟨powerIntervalFromScaled (59442419154372269/500000000000000000:ℚ) (439483505131,441522395393), powerIntervalFromScaled (18479255393828673/125000000000000000:ℚ) (605088072780,607607377357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20404925086200,20473041392669), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20575071295603,20644556651187)⟩,⟨powerIntervalFromScaled (50879027586121327/125000000000000000:ℚ) (2674313617735,2679543330860), powerIntervalFromScaled (222558600012527731/500000000000000000:ℚ) (3049369599718,3054738836731)⟩⟩])

private theorem secondRRLRLRRChecked : secondRRLRLRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split secondRRLRLRL secondRRLRLRR

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLRLChecked secondRRLRLRRChecked

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (89/128:ℚ) (4578119024787,4594785894648)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21716117479955,21794952705894), powerIntervalFromScaled (74073476479/51394944000:ℚ) (21862941238663,21943000389964)⟩,⟨powerIntervalFromScaled (65721542180242461/125000000000000000:ℚ) (3893403218684,3898847182501), powerIntervalFromScaled (112546258649692027/200000000000000000:ℚ) (4301494007884,4306872627682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14976245052773,15004536267849), powerIntervalFromScaled (48865293/40309760:ℚ) (15096741918965,15125827168537)⟩,⟨powerIntervalFromScaled (23797205778847973/200000000000000000:ℚ) (440032487552,442073107232), powerIntervalFromScaled (18526863159532539/125000000000000000:ℚ) (607376773563,609902196522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20575071295603,20644556651187), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20745970363590,20816837498008)⟩,⟨powerIntervalFromScaled (51458464875842461/125000000000000000:ℚ) (2719120796028,2724371076993), powerIntervalFromScaled (90023000810572027/200000000000000000:ℚ) (3099738951143,3105121522391)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4578119024787,4594785894648), powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777)⟩ ![
    ⟨⟨powerIntervalFromScaled (74073476479/51394944000:ℚ) (21862941238663,21943000389964), powerIntervalFromScaled (12384391257/8565824000:ℚ) (22010292145616,22091584287678)⟩,⟨powerIntervalFromScaled (527916005322188487/1000000000000000000:ℚ) (3916717296660,3922159173733), powerIntervalFromScaled (565198524461594797/1000000000000000000:ℚ) (4329194551648,4334566593536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15096741918965,15125827168537), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15217753316058,15247640543650)⟩,⟨powerIntervalFromScaled (119195849941205203/1000000000000000000:ℚ) (441171510666,443215715281), powerIntervalFromScaled (148703926647611513/1000000000000000000:ℚ) (610319463349,612852734182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20745970363590,20816837498008), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20917622697677,20989884377150)⟩,⟨powerIntervalFromScaled (416218917814888487/1000000000000000000:ℚ) (2763343118483,2768612625837), powerIntervalFromScaled (455028533408794797/1000000000000000000:ℚ) (3149514400370,3154908957178)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777), powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (22010292145616,22091584287678), powerIntervalFromScaled (14907843721/10278988800:ℚ) (22158170432514,22240704651561)⟩,⟨powerIntervalFromScaled (529952552825512577/1000000000000000000:ℚ) (3938907374050,3944347074047), powerIntervalFromScaled (567558251473936551/1000000000000000000:ℚ) (4355741025794,4361106517495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15217753316058,15247640543650), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15339279512864,15369976685653)⟩,⟨powerIntervalFromScaled (119514545116863449/1000000000000000000:ℚ) (442903354703,444953001714), powerIntervalFromScaled (149301330130287423/1000000000000000000:ℚ) (613920483697,616463329449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20917622697677,20989884377150), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21090028704035,21163697731178)⟩,⟨powerIntervalFromScaled (420685608031612577/1000000000000000000:ℚ) (2806964581102,2812252026040), powerIntervalFromScaled (459857559435636551/1000000000000000000:ℚ) (3198679158274,3204084409315)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (14907843721/10278988800:ℚ) (22158170432514,22240704651561), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22306576330436,22390361733466)⟩,⟨powerIntervalFromScaled (531881755665114197/1000000000000000000:ℚ) (3959964618486,3965402081317), powerIntervalFromScaled (142452557287912913/250000000000000000:ℚ) (4381123485997,4386482490639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15339279512864,15369976685653), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15461320777334,15492835886086)⟩,⟨powerIntervalFromScaled (29985588896587087/250000000000000000:ℚ) (445231544219,447288491820), powerIntervalFromScaled (150007336299885803/1000000000000000000:ℚ) (618184825220,620738969070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21090028704035,21163697731178), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21263188787491,21338278001213)⟩,⟨powerIntervalFromScaled (425067582817214197/1000000000000000000:ℚ) (2849969560729,2855273706288), powerIntervalFromScaled (116150463981587913/250000000000000000:ℚ) (3247216807967,3252631518461)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22306576330436,22390361733466), powerIntervalFromScaled (37618915897/25697472000:ℚ) (22604971880561,22691287055414)⟩,⟨powerIntervalFromScaled (260261933772672017/500000000000000000:ℚ) (3836509499404,3841957685016), powerIntervalFromScaled (587027341918843001/1000000000000000000:ℚ) (4576724238037,4582026039930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15461320777334,15492835886086), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15706949576816,15740124623819)⟩,⟨powerIntervalFromScaled (108088901240656999/1000000000000000000:ℚ) (382187909659,384040444397), powerIntervalFromScaled (82000843882427983/500000000000000000:ℚ) (704620067789,707394189741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21263188787491,21338278001213), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21611772798364,21689741046630)⟩,⟨powerIntervalFromScaled (208092556625422017/500000000000000000:ℚ) (2763013815268,2768283183349), powerIntervalFromScaled (486872741040443001/1000000000000000000:ℚ) (3478146879338,3483592139127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (22604971880561,22691287055414), powerIntervalFromScaled (157715779/107072800:ℚ) (22905480632274,22994362255051)⟩,⟨powerIntervalFromScaled (104704340368213547/200000000000000000:ℚ) (3868973537276,3874419465810), powerIntervalFromScaled (591097897569366521/1000000000000000000:ℚ) (4623365272199,4628651585982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15706949576816,15740124623819), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15954641841157,15989509070925)⟩,⟨powerIntervalFromScaled (109387420843233479/1000000000000000000:ℚ) (388943681127,390818818529), powerIntervalFromScaled (33256105706686453/200000000000000000:ℚ) (719032615915,721841830535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21611772798364,21689741046630), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21963377942480,22044277013888)⟩,⟨powerIntervalFromScaled (84840358724273547/200000000000000000:ℚ) (2841456152271,2846757068522), powerIntervalFromScaled (496089373453066521/1000000000000000000:ℚ) (3575182424235,3580633652484)⟩⟩])

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22905480632274,22994362255051), powerIntervalFromScaled (38084658023/25697472000:ℚ) (23208104412108,23299589323404)⟩,⟨powerIntervalFromScaled (105217142925882991/200000000000000000:ℚ) (3896808675467,3902252347342), powerIntervalFromScaled (11894674648050657/20000000000000000:ℚ) (4665152333498,4670424179078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15954641841157,15989509070925), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16204399683628,16240991527091)⟩,⟨powerIntervalFromScaled (2222520944575343/20000000000000000:ℚ) (398047985734,399953307906), powerIntervalFromScaled (33799632896457009/200000000000000000:ℚ) (736341330997,739192123871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21963377942480,22044277013888), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22318007411175,22401889381020)⟩,⟨powerIntervalFromScaled (86375089130002991/200000000000000000:ℚ) (2917193885335,2922522215809), powerIntervalFromScaled (10099274763282657/20000000000000000:ℚ) (3669414143917,3674867432872)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (38084658023/25697472000:ℚ) (23208104412108,23299589323404), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23512845036956,23606970241113)⟩,⟨powerIntervalFromScaled (528214223428816793/1000000000000000000:ℚ) (3919964164346,3925405734473), powerIntervalFromScaled (298966494346435851/500000000000000000:ℚ) (4702020636216,4707279256261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16204399683628,16240991527091), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16456225204303,16494574277806)⟩,⟨powerIntervalFromScaled (56653303818914149/500000000000000000:ℚ) (409560846567,411503896666), powerIntervalFromScaled (172156249419183207/1000000000000000000:ℚ) (756619218801,759517954854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22318007411175,22401889381020), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22675664375233,22762581603923)⟩,⟨powerIntervalFromScaled (439204523335516793/1000000000000000000:ℚ) (2990120395993,2995472368498), powerIntervalFromScaled (256747062486935851/500000000000000000:ℚ) (3760725927508,3766177792412)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23512845036956,23606970241113), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24128684041734,24228201495941)⟩,⟨powerIntervalFromScaled (250236113844225307/500000000000000000:ℚ) (3621623827668,3627076525371), powerIntervalFromScaled (631863295520058931/1000000000000000000:ℚ) (5098663679174,5103753603012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16456225204303,16494574277806), powerIntervalFromScaled (548302621/428291200:ℚ) (16966087615631,17008049734993)⟩,⟨powerIntervalFromScaled (90151880574741069/1000000000000000000:ℚ) (292850016914,294385593996), powerIntervalFromScaled (102594877788424693/500000000000000000:ℚ) (978888196901,982263668169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22675664375233,22762581603923), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23400073371503,23493219331731)⟩,⟨powerIntervalFromScaled (208377080758075307/500000000000000000:ℚ) (2768558797743,2773830503233), powerIntervalFromScaled (558365079099058931/1000000000000000000:ℚ) (4252611885866,4258001467977)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24128684041734,24228201495941), powerIntervalFromScaled (6541502223/4282912000:ℚ) (24753011993096,24858071661368)⟩,⟨powerIntervalFromScaled (125307612561457193/250000000000000000:ℚ) (3629677419085,3635130281537), powerIntervalFromScaled (636494818870336307/1000000000000000000:ℚ) (5153594380606,5158657256472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16966087615631,17008049734993), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17484245618399,17529953449581)⟩,⟨powerIntervalFromScaled (96317002308363693/1000000000000000000:ℚ) (322699132158,324344590206), powerIntervalFromScaled (53757298091117807/250000000000000000:ℚ) (1048528723399,1052037230215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23400073371503,23493219331731), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24136629897137,24236217413069)⟩,⟨powerIntervalFromScaled (107092345805682193/250000000000000000:ℚ) (2882510892711,2887827035510), powerIntervalFromScaled (574309394040436307/1000000000000000000:ℚ) (4431974823910,4437320178439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (24753011993096,24858071661368), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25385843090116,25496596220365)⟩,⟨powerIntervalFromScaled (62526765017098093/125000000000000000:ℚ) (3618883593968,3624336229569), powerIntervalFromScaled (319676228656392407/500000000000000000:ℚ) (5187579866403,5192625573103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17484245618399,17529953449581), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18010715555648,18060303213249)⟩,⟨powerIntervalFromScaled (52138421699407593/500000000000000000:ℚ) (362574422465,364360319445), powerIntervalFromScaled (28332814666614407/125000000000000000:ℚ) (1132805299698,1136465656413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24136629897137,24236217413069), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24885358606705,24991602728284)⟩,⟨powerIntervalFromScaled (54821988817610593/125000000000000000:ℚ) (2983843055723,2989193097767), powerIntervalFromScaled (294426554052342407/500000000000000000:ℚ) (4597625511837,4602920459641)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25385843090116,25496596220365), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26677070799672,26799669677325)⟩,⟨powerIntervalFromScaled (214337733765498461/500000000000000000:ℚ) (2885533501657,2890850731098), powerIntervalFromScaled (353005337267911971/500000000000000000:ℚ) (6000153030565,6004694637237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18010715555648,18060303213249), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19088655635485,19146411010447)⟩,⟨powerIntervalFromScaled (29657596075988029/500000000000000000:ℚ) (158445167689,159420970774), powerIntervalFromScaled (154418642957901539/500000000000000000:ℚ) (1783551583677,1788111995232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24885358606705,24991602728284), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26419429688831,26539640957536)⟩,⟨powerIntervalFromScaled (189313509594948461/500000000000000000:ℚ) (2404995235601,2410077189860), powerIntervalFromScaled (340003901278461971/500000000000000000:ℚ) (5678705692625,5683467519708)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26677070799672,26799669677325), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (206163539983487231/500000000000000000:ℚ) (2725513480069,2730766605854), powerIntervalFromScaled (8805989146895387/12500000000000000:ℚ) (5981064354519,5985619764424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19088655635485,19146411010447), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (1032800010213363/12500000000000000:ℚ) (257680224365,259080481323), powerIntervalFromScaled (173257218225862769/500000000000000000:ℚ) (2111727344291,2116597271123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26419429688831,26539640957536), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (193281484441437231/500000000000000000:ℚ) (2479319599225,2484446595575), powerIntervalFromScaled (8805989146895387/12500000000000000:ℚ) (5981064354519,5985619764424)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T17Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T17Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T17Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T17Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T17Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T17Pack4Fast.wy smallRowParametersB4T17Pack4Fast.wz smallRowParametersB4T17Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T18Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(8560338273129/8000000000000:ℚ),(3219722273129/8000000000000:ℚ),(-68553/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (3978399/1070728000:ℚ) (59643445,63075754)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (530837448185859753/500000000000000000:ℚ) (10916430163106,10917850215919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1005321169873,1016120634213), powerIntervalFromScaled (379754819/3212184000:ℚ) (101463815593,103653545380)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487609639938009753/500000000000000000:ℚ) (9638509625880,9639035305194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (12240313/200761500:ℚ) (24433798991,25126955805)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (530837448185859753/500000000000000000:ℚ) (10916430163106,10917850215919)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB4T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (59643445,63075754), powerIntervalFromScaled (1530954473/12848736000:ℚ) (103185582641,105404220800)⟩,⟨powerIntervalFromScaled (430649754427486957/500000000000000000:ℚ) (8032531247081,8035138410213), powerIntervalFromScaled (247699672664136227/250000000000000000:ℚ) (9865280859269,9865479065344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (101463815593,103653545380), powerIntervalFromScaled (3002232961/12848736000:ℚ) (438990945886,445420009923)⟩,⟨powerIntervalFromScaled (413648964971336957/500000000000000000:ℚ) (7571574633358,7574695245455), powerIntervalFromScaled (245164568360436227/250000000000000000:ℚ) (9717487787781,9717900303479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (24433798991,25126955805), powerIntervalFromScaled (306312941/1606092000:ℚ) (283693308011,288433129555)⟩,⟨powerIntervalFromScaled (421498308989736957/500000000000000000:ℚ) (7783322151248,7786211911101), powerIntervalFromScaled (247090318775486227/250000000000000000:ℚ) (9829691540185,9829941654328)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (103185582641,105404220800), powerIntervalFromScaled (1515040877/8565824000:ℚ) (241245203957,245460794805)⟩,⟨powerIntervalFromScaled (60306834879386841/62500000000000000:ℚ) (9489366664906,9490103426230), powerIntervalFromScaled (1024876650635200251/1000000000000000000:ℚ) (10366571161255,10367124816835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (438990945886,445420009923), powerIntervalFromScaled (7487679607/25697472000:ℚ) (705638438998,714393775741)⟩,⟨powerIntervalFromScaled (57376003748536841/62500000000000000:ℚ) (8820447028910,8822087052074), powerIntervalFromScaled (991296114310700251/1000000000000000000:ℚ) (9872548898675,9872736480729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (283693308011,288433129555), powerIntervalFromScaled (821016319/3212184000:ℚ) (532396824165,539709350641)⟩,⟨powerIntervalFromScaled (58467781405411841/62500000000000000:ℚ) (9067807603425,9069122061723), powerIntervalFromScaled (1006825878098200251/1000000000000000000:ℚ) (10100165611049,10100314945492)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (241245203957,245460794805), powerIntervalFromScaled (1507084079/6424368000:ℚ) (442751666184,449217982984)⟩,⟨powerIntervalFromScaled (247297818864325363/250000000000000000:ℚ) (9841805984923,9842038451153), powerIntervalFromScaled (1046317423051550551/1000000000000000000:ℚ) (10685854369781,10686905977955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (705638438998,714393775741), powerIntervalFromScaled (747574441/2141456000:ℚ) (1040716336679,1051726747608)⟩,⟨powerIntervalFromScaled (232235099748725363/250000000000000000:ℚ) (8974885199332,8976323143368), powerIntervalFromScaled (999878099547450551/1000000000000000000:ℚ) (9998211418134,9998214067259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (532396824165,539709350641), powerIntervalFromScaled (257351689/803046000:ℚ) (865847065289,875756407014)⟩,⟨powerIntervalFromScaled (236634358263575363/250000000000000000:ℚ) (9225443007023,9226544767559), powerIntervalFromScaled (1017202261030750551/1000000000000000000:ℚ) (10253038319577,10253418408323)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (442751666184,449217982984), powerIntervalFromScaled (265487967/1007744000:ℚ) (568189802025,575819659604)⟩,⟨powerIntervalFromScaled (506030412198998207/500000000000000000:ℚ) (10177199670800,10177464858155), powerIntervalFromScaled (41618138773756969/40000000000000000:ℚ) (10598226662310,10599140177287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1040716336679,1051726747608), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1234517833593,1246588056671)⟩,⟨powerIntervalFromScaled (472491992345648207/500000000000000000:ℚ) (9203235719289,9204367686862), powerIntervalFromScaled (39226280091776969/40000000000000000:ℚ) (9717469305825,9717881848116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (865847065289,875756407014), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1065293765053,1076447326336)⟩,⟨powerIntervalFromScaled (480999028862398207/500000000000000000:ℚ) (9447386207222,9448181760479), powerIntervalFromScaled (39925757177336969/40000000000000000:ℚ) (9972777881585,9972818149826)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (568189802025,575819659604), powerIntervalFromScaled (7511550001/25697472000:ℚ) (710483826525,719276389185)⟩,⟨powerIntervalFromScaled (506071536088616341/500000000000000000:ℚ) (10178411457449,10178678474169), powerIntervalFromScaled (1040029024671397189/1000000000000000000:ℚ) (10591892889010,10592796464154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1234517833593,1246588056671), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1446114089802,1459179071787)⟩,⟨powerIntervalFromScaled (469076401958516341/500000000000000000:ℚ) (9105783291152,9107046876791), powerIntervalFromScaled (973396221514597189/1000000000000000000:ℚ) (9612083453632,9612646784263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1065293765053,1076447326336), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1286991029319,1299322709143)⟩,⟨powerIntervalFromScaled (477069220090716341/500000000000000000:ℚ) (9334348396894,9335300879767), powerIntervalFromScaled (990318628368597189/1000000000000000000:ℚ) (9858268109805,9858476559227)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (710483826525,719276389185), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1046679253894,1057724642691)⟩,⟨powerIntervalFromScaled (495277453696688609/500000000000000000:ℚ) (9861719475113,9861922884134), powerIntervalFromScaled (521871453992360807/500000000000000000:ℚ) (10647354023728,10648344826888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1446114089802,1459179071787), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1923469862073,1938274228439)⟩,⟨powerIntervalFromScaled (451249974409288609/500000000000000000:ℚ) (8602567994533,8604486288353), powerIntervalFromScaled (485089940828510807/500000000000000000:ℚ) (9565517331441,9566146746552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1286991029319,1299322709143), powerIntervalFromScaled (144618763/321218400:ℚ) (1798299775475,1812707984804)⟩,⟨powerIntervalFromScaled (457528286591038609/500000000000000000:ℚ) (8778755754778,8780449647299), powerIntervalFromScaled (493046093852660807/500000000000000000:ℚ) (9796596862769,9796895075466)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1046679253894,1057724642691), powerIntervalFromScaled (747574441/1606092000:ℚ) (1931748820199,1946578021048)⟩,⟨powerIntervalFromScaled (919862459229471281/1000000000000000000:ℚ) (8846489714887,8848095940244), powerIntervalFromScaled (511511037305412769/500000000000000000:ℚ) (10339098710190,10339610196216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1923469862073,1938274228439), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (802856067812071281/1000000000000000000:ℚ) (7245625260135,7249084014381), powerIntervalFromScaled (467671506896462769/500000000000000000:ℚ) (9065795325498,9067112472911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1798299775475,1812707984804), powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222)⟩,⟨powerIntervalFromScaled (802856067812071281/1000000000000000000:ℚ) (7245625260135,7249084014381), powerIntervalFromScaled (473930011226362769/500000000000000000:ℚ) (9244363483721,9245439445648)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T18Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1931748820199,1946578021048), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4592604080899,4609255960339)⟩,⟨powerIntervalFromScaled (6667644039661/10000000000000:ℚ) (5517171976091,5522034391242), powerIntervalFromScaled (496281163810851793/500000000000000000:ℚ) (9891057696092,9891218187274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (306420629/377904000:ℚ) (6371086455140,6384459455938)⟩,⟨powerIntervalFromScaled (2446220272031/5000000000000:ℚ) (3503031486407,3508478654740), powerIntervalFromScaled (437883141752751793/500000000000000000:ℚ) (8231269650142,8233643231814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3099709261361,3116641935222), powerIntervalFromScaled (674132563/803046000:ℚ) (6864525097300,6876547517645)⟩,⟨powerIntervalFromScaled (880070496471/2000000000000:ℚ) (2998422473660,3003776969306), powerIntervalFromScaled (437883141752751793/500000000000000000:ℚ) (8231269650142,8233643231814)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4592604080899,4609255960339), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8500233840649,8506660525002)⟩,⟨powerIntervalFromScaled (334272004052549449/1000000000000000000:ℚ) (2003165490954,2007942029190), powerIntervalFromScaled (462139830487563043/500000000000000000:ℚ) (8908891608522,8910416388808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6371086455140,6384459455938), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621)⟩,⟨powerIntervalFromScaled (93093752790649449/1000000000000000000:ℚ) (306978320115,308566443623), powerIntervalFromScaled (373215711775513043/500000000000000000:ℚ) (6510875738800,6515015536355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6864525097300,6876547517645), powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (348543779667513043/500000000000000000:ℚ) (5889210984705,5893831548675)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB4T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8500233840649,8506660525002), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13689934227845,13710040924061)⟩,⟨powerIntervalFromScaled (5384345569590247/500000000000000000:ℚ) (12960235227,13088499508), powerIntervalFromScaled (177390420430026453/200000000000000000:ℚ) (8385992143365,8388178952375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10913981693987,10918443037621), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16750680200918,16791106951137)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (129115463363266453/200000000000000000:ℚ) (5261856977509,5266864015526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357), powerIntervalFromScaled (1090913437/803046000:ℚ) (19263123866051,19322228600817)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (275225038268209753/500000000000000000:ℚ) (4164454233717,4169861475899)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13689934227845,13710040924061), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16776856485781,16817469121376)⟩,⟨powerIntervalFromScaled (1069565756005343/20000000000000000:ℚ) (136103067019,136972108933), powerIntervalFromScaled (75761707048539407/125000000000000000:ℚ) (4796481723017,4801704512193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16750680200918,16791106951137), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20171135868042,20237381945582)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37502382385126907/125000000000000000:ℚ) (1709329842702,1713808375092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19263123866051,19322228600817), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23415709025314,23508990603833)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12313477208908657/20000000000000000:ℚ) (4908134664937,4913311553918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16776856485781,16817469121376), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (288847175711062769/500000000000000000:ℚ) (4470355928864,4475690407970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20171135868042,20237381945582), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23931929748649,24029716287688)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (214507667786061971/500000000000000000:ℚ) (2888890909684,2894209340628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23415709025314,23508990603833), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (43095451265587231/500000000000000000:ℚ) (274165938024,275630459434), powerIntervalFromScaled (419898987517261971/500000000000000000:ℚ) (7740027388491,7742965050243)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB4T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T18Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T18Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3036019516667,3052899057459)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6670997416106657/20000000000000000:ℚ) (1996819043455,2001589856864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1005321169873,1016120634213), powerIntervalFromScaled (49037531/100380750:ℚ) (2143325065211,2158734644040)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8392453661496657/20000000000000000:ℚ) (2796564393219,2801847653286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (322836769/535364000:ℚ) (3370681599601,3387773698405)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (169388684920362769/500000000000000000:ℚ) (2042905228773,2047716940301)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3036019516667,3052899057459), powerIntervalFromScaled (19124323/30232320:ℚ) (3735909762673,3753057617125)⟩,⟨powerIntervalFromScaled (28619750414493547/200000000000000000:ℚ) (576863629086,579306408842), powerIntervalFromScaled (413570462210056177/1000000000000000000:ℚ) (2737581408543,2742839844173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2143325065211,2158734644040), powerIntervalFromScaled (120138137/214145600:ℚ) (2885952878218,2902682390898)⟩,⟨powerIntervalFromScaled (45627254939033547/200000000000000000:ℚ) (1143629004241,1147308173823), powerIntervalFromScaled (502839907355656177/1000000000000000000:ℚ) (3646791413311,3652244538043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3370681599601,3387773698405), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4302500454452,4319411184348)⟩,⟨powerIntervalFromScaled (17292679070033547/200000000000000000:ℚ) (275438689202,276908109575), powerIntervalFromScaled (380104253916656177/1000000000000000000:ℚ) (2418775686904,2423866246401)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3735909762673,3753057617125), powerIntervalFromScaled (739617643/1070728000:ℚ) (4513936241838,4530666962141)⟩,⟨powerIntervalFromScaled (262171728760088077/1000000000000000000:ℚ) (1402481064349,1406567814064), powerIntervalFromScaled (250008120093709753/500000000000000000:ℚ) (3616783222131,3622235808049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2885952878218,2902682390898), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900)⟩,⟨powerIntervalFromScaled (338752296484188077/1000000000000000000:ℚ) (2042683381206,2047494899581), powerIntervalFromScaled (292505964316459753/500000000000000000:ℚ) (4553687144769,4558996337370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4302500454452,4319411184348), powerIntervalFromScaled (120138137/160609200:ℚ) (5356825747003,5372400917878)⟩,⟨powerIntervalFromScaled (177998333186388077/1000000000000000000:ℚ) (794589840928,797576197436), powerIntervalFromScaled (221678585504759753/500000000000000000:ℚ) (3031694181387,3037058448040)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4513936241838,4530666962141), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4932578284603,4948818765720)⟩,⟨powerIntervalFromScaled (188479027181486957/500000000000000000:ℚ) (2389456423371,2394528533957), powerIntervalFromScaled (485621903757436511/1000000000000000000:ℚ) (3465043350708,3470487499627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4223965336600,4240930752193)⟩,⟨powerIntervalFromScaled (223873427857836957/500000000000000000:ℚ) (3075839291238,3081215687962), powerIntervalFromScaled (562244078837936511/1000000000000000000:ℚ) (4296030565352,4301410451389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5356825747003,5372400917878), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5930525266138,5944954583094)⟩,⟨powerIntervalFromScaled (138672236312786957/500000000000000000:ℚ) (1523169589376,1527421235576), powerIntervalFromScaled (401332953240936511/1000000000000000000:ℚ) (2619550045027,2624753107223)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4932578284603,4948818765720), powerIntervalFromScaled (12581456729/17131648000:ℚ) (5149361000798,5165281818381)⟩,⟨powerIntervalFromScaled (209452273892225717/500000000000000000:ℚ) (2789544762455,2794825165550), powerIntervalFromScaled (471841552963814249/1000000000000000000:ℚ) (3321731272258,3327158418542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4223965336600,4240930752193), powerIntervalFromScaled (8838385661/12848736000:ℚ) (4473546599046,4490315329705)⟩,⟨powerIntervalFromScaled (243200598326025717/500000000000000000:ℚ) (3473205222204,3478650071662), powerIntervalFromScaled (542702847764114249/1000000000000000000:ℚ) (4078736964895,4084158728466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5930525266138,5944954583094), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6229107712298,6242837055441)⟩,⟨powerIntervalFromScaled (155574512039225717/500000000000000000:ℚ) (1803174716077,1807756001740), powerIntervalFromScaled (372046854810314249/1000000000000000000:ℚ) (2343917534218,2348959930071)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (12581456729/17131648000:ℚ) (5149361000798,5165281818381), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5371138220851,5386688153884)⟩,⟨powerIntervalFromScaled (53119919416649689/125000000000000000:ℚ) (2848904903431,2854208647207), powerIntervalFromScaled (118967138730311227/250000000000000000:ℚ) (3363411479979,3368844498692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8838385661/12848736000:ℚ) (4473546599046,4490315329705), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4730806252383,4747304528572)⟩,⟨powerIntervalFromScaled (61112214733049689/125000000000000000:ℚ) (3499393502035,3504840407738), powerIntervalFromScaled (135862498774111227/250000000000000000:ℚ) (4086978827358,4092399309721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6229107712298,6242837055441), powerIntervalFromScaled (878544601/1070728000:ℚ) (6535547973500,6548489874842)⟩,⟨powerIntervalFromScaled (38597397904674689/125000000000000000:ℚ) (1783059262085,1787619145830), powerIntervalFromScaled (91973470942811227/250000000000000000:ℚ) (2305627737419,2310644134758)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5371138220851,5386688153884), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5597924660526,5613051364759)⟩,⟨powerIntervalFromScaled (26759393817174341/62500000000000000:ℚ) (2880348057179,2885663419546), powerIntervalFromScaled (5963074246734617/12500000000000000:ℚ) (3375628862577,3381063457181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4730806252383,4747304528572), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4995774311286,5011926089773)⟩,⟨powerIntervalFromScaled (30516426785836841/62500000000000000:ℚ) (3492727632247,3498174042192), powerIntervalFromScaled (6763489207319617/12500000000000000:ℚ) (4060843914046,4066268374146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6535547973500,6548489874842), powerIntervalFromScaled (431016251/513949440:ℚ) (6849872422971,6861937379611)⟩,⟨powerIntervalFromScaled (18953856224349341/62500000000000000:ℚ) (1736505805680,1741014861630), powerIntervalFromScaled (4507562055923367/12500000000000000:ℚ) (2238912748933,2243881585854)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5597924660526,5613051364759), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5829734794596,5844384818346)⟩,⟨powerIntervalFromScaled (428502462043411193/1000000000000000000:ℚ) (2883824933580,2889141549359), powerIntervalFromScaled (475402742846700251/1000000000000000000:ℚ) (3358581778856,3364014156479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4995774311286,5011926089773), powerIntervalFromScaled (190739977/256974720:ℚ) (5268480142354,5284207148332)⟩,⟨powerIntervalFromScaled (484520229044811193/1000000000000000000:ℚ) (3453515474289,3458958585228), powerIntervalFromScaled (535617777770700251/1000000000000000000:ℚ) (4000844798611,4006277445521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6849872422971,6861937379611), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7172106943258,7183203449966)⟩,⟨powerIntervalFromScaled (294620598881411193/1000000000000000000:ℚ) (1664390447285,1668817093740), powerIntervalFromScaled (350207966602200251/1000000000000000000:ℚ) (2144836815225,2149733557246)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5829734794596,5844384818346), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6066582865276,6080701664711)⟩,⟨powerIntervalFromScaled (106510726821150363/250000000000000000:ℚ) (2859569752293,2864877494197), powerIntervalFromScaled (235485243110162091/500000000000000000:ℚ) (3312737369421,3318163147230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5268480142354,5284207148332), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5548952493816,5564174261246)⟩,⟨powerIntervalFromScaled (119423911907775363/250000000000000000:ℚ) (3382376731634,3387812168532), powerIntervalFromScaled (263547975722262091/500000000000000000:ℚ) (3907793329499,3913236029666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7172106943258,7183203449966), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7502276945680,7512311526282)⟩,⟨powerIntervalFromScaled (70720480281875363/250000000000000000:ℚ) (1567999561990,1572308783457), powerIntervalFromScaled (168366635677062091/500000000000000000:ℚ) (2024844379002,2029640248459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6066582865276,6080701664711), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144)⟩,⟨powerIntervalFromScaled (420801045985111359/1000000000000000000:ℚ) (2808094823548,2813382719835), powerIntervalFromScaled (463783656919650551/1000000000000000000:ℚ) (3238829426834,3244242579995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5548952493816,5564174261246), powerIntervalFromScaled (1557/2000:ℚ) (5837219523190,5851853433469)⟩,⟨powerIntervalFromScaled (467817187052611359/1000000000000000000:ℚ) (3280244082661,3285664614274), powerIntervalFromScaled (515546694065650551/1000000000000000000:ℚ) (3782803686741,3788254711266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7502276945680,7512311526282), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7840407388604,7849284626244)⟩,⟨powerIntervalFromScaled (268074067775111359/1000000000000000000:ℚ) (1449052606000,1453204742354), powerIntervalFromScaled (320214248879250551/1000000000000000000:ℚ) (1880780679198,1885441448245)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6555448670002,6568337094265)⟩,⟨powerIntervalFromScaled (206404540465948207/500000000000000000:ℚ) (2730189634382,2735444827035), powerIntervalFromScaled (18155213877680969/40000000000000000:ℚ) (3137860346217,3143252201998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5837219523190,5851853433469), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6133308823083,6147270142157)⟩,⟨powerIntervalFromScaled (227457888071348207/500000000000000000:ℚ) (3148369308759,3153763603006), powerIntervalFromScaled (20040267345732969/40000000000000000:ℚ) (3627300051048,3632752867624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7840407388604,7849284626244), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8186522794663,8194145360997)⟩,⟨powerIntervalFromScaled (125114127129348207/500000000000000000:ℚ) (1309740044044,1313689673405), powerIntervalFromScaled (12027515884076969/40000000000000000:ℚ) (1714924067580,1719408935343)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6555448670002,6568337094265), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6807493795472,6819680956765)⟩,⟨powerIntervalFromScaled (201051307709616341/500000000000000000:ℚ) (2626924541739,2632131290847), powerIntervalFromScaled (441303137873697189/1000000000000000000:ℚ) (3011107600346,3016465885468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6133308823083,6147270142157), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6437247445290,6450449359296)⟩,⟨powerIntervalFromScaled (219512887583066341/500000000000000000:ℚ) (2988334985648,2993686411077), powerIntervalFromScaled (483517122565597189/1000000000000000000:ℚ) (3443029659102,3448471776385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8186522794663,8194145360997), powerIntervalFromScaled (397992053/428291200:ℚ) (8540647266980,8546915950365)⟩,⟨powerIntervalFromScaled (114689558029616341/500000000000000000:ℚ) (1152782232591,1156477192874), powerIntervalFromScaled (278195725407597189/1000000000000000000:ℚ) (1530034175008,1534294762888)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6807493795472,6819680956765), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7326875438069,7337482744147)⟩,⟨powerIntervalFromScaled (181289548623888609/500000000000000000:ℚ) (2256920202746,2261902163739), powerIntervalFromScaled (217020955545010807/500000000000000000:ℚ) (2938691124619,2944026702072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6437247445290,6450449359296), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7068778293673,7080192806791)⟩,⟨powerIntervalFromScaled (194154045491688609/500000000000000000:ℚ) (2495759963501,2500896473500), powerIntervalFromScaled (235533273054110807/500000000000000000:ℚ) (3313728822029,3319154752465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8540647266980,8546915950365), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9273017816366,9276273700998)⟩,⟨powerIntervalFromScaled (84350000781338609/500000000000000000:ℚ) (734435924770,737282170411), powerIntervalFromScaled (130363281969610807/500000000000000000:ℚ) (1391152257836,1395222757830)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7326875438069,7337482744147), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (197501228096662769/500000000000000000:ℚ) (2559145792479,2564317489259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7068778293673,7080192806791), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (210406085316462769/500000000000000000:ℚ) (2808203751612,2813491691363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9273017816366,9276273700998), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (31031751568971281/1000000000000000000:ℚ) (61241084625,61705069125), powerIntervalFromScaled (100194109181812769/500000000000000000:ℚ) (945462335786,948771372008)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523)⟩,⟨powerIntervalFromScaled (400278851477/10000000000000:ℚ) (88973582405,89598091490), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (429021187/401523000:ℚ) (11522963572403,11530599083566)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3075058422747/10000000000000:ℚ) (1772280735535,1776829013199)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11533685094210,11541377867013)⟩,⟨powerIntervalFromScaled (30800269851449449/1000000000000000000:ℚ) (60571954526,61031862655), powerIntervalFromScaled (33507457476874637/250000000000000000:ℚ) (524024611181,526318529668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11522963572403,11530599083566), powerIntervalFromScaled (473147337/428291200:ℚ) (12375721079393,12388053871251)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17242642250999637/250000000000000000:ℚ) (197689382923,198841687857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15283795990229,15314122813595)⟩,⟨powerIntervalFromScaled (52879784012950363/250000000000000000:ℚ) (1023510959998,1026972489655), powerIntervalFromScaled (346474224806750551/1000000000000000000:ℚ) (2111367783398,2116237414822)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11533685094210,11541377867013), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12215839213339,12227269696176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7034753314269409/62500000000000000:ℚ) (405586297165,407516377622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12375721079393,12388053871251), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13260982838526,13278484064806)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (107663615379900251/1000000000000000000:ℚ) (379983496717,381828617937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15283795990229,15314122813595), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16272687586654,16309754132959)⟩,⟨powerIntervalFromScaled (16403439785849341/62500000000000000:ℚ) (1404705373722,1408795297947), powerIntervalFromScaled (410790622195200251/1000000000000000000:ℚ) (2710624516999,2715870982541)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12215839213339,12227269696176), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12564755868787,12578168010630)⟩,⟨powerIntervalFromScaled (1689635983988773/250000000000000000:ℚ) (6542832830,6614278992), powerIntervalFromScaled (8770988493062811/125000000000000000:ℚ) (202745360377,203919507670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13260982838526,13278484064806), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13715848992308,13736115140224)⟩,⟨powerIntervalFromScaled (4293306821774689/125000000000000000:ℚ) (71074626044,71597318467), powerIntervalFromScaled (27259042255861227/250000000000000000:ℚ) (387112515379,388981543640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16272687586654,16309754132959), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16779534435667,16820166099002)⟩,⟨powerIntervalFromScaled (41939616173374689/125000000000000000:ℚ) (2014121528122,2018907879175), powerIntervalFromScaled (104360316225311227/250000000000000000:ℚ) (2775258862231,2780533370085)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12564755868787,12578168010630), powerIntervalFromScaled (567930197/503872000:ℚ) (12918911817264,12934381941786)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (31735841749374283/500000000000000000:ℚ) (174999968148,176051808525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13715848992308,13736115140224), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14178896119563,14202049766019)⟩,⟨powerIntervalFromScaled (25818814426675717/500000000000000000:ℚ) (129285158140,130120571557), powerIntervalFromScaled (129924358026014249/1000000000000000000:ℚ) (500642021061,502867582802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16779534435667,16820166099002), powerIntervalFromScaled (331943657/256974720:ℚ) (17294670877700,17338999792958)⟩,⟨powerIntervalFromScaled (179003086594625717/500000000000000000:ℚ) (2215277514531,2220228799678), powerIntervalFromScaled (443619360719914249/1000000000000000000:ℚ) (3034325195442,3039690211592)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12918911817264,12934381941786), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13097957510644,13114485507780)⟩,⟨powerIntervalFromScaled (6915921280763489/1000000000000000000:ℚ) (6767592068,6841150276), powerIntervalFromScaled (43049658748431027/1000000000000000000:ℚ) (99000594705,99679715341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14178896119563,14202049766019), powerIntervalFromScaled (10161559929/8565824000:ℚ) (14413493116873,14438136966443)⟩,⟨powerIntervalFromScaled (82948771481468973/1000000000000000000:ℚ) (259167755034,260573873595), powerIntervalFromScaled (125449224585536511/1000000000000000000:ℚ) (475544690345,477695074396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17294670877700,17338999792958), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17555352833637,17601580380445)⟩,⟨powerIntervalFromScaled (394526247295168973/1000000000000000000:ℚ) (2554620087522,2559789349815), powerIntervalFromScaled (441793565985736511/1000000000000000000:ℚ) (3016018863672,3021378594674)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13097957510644,13114485507780), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13278316595137,13295921856694)⟩,⟨powerIntervalFromScaled (3714559746362569/1000000000000000000:ℚ) (2718629555,2751893968), powerIntervalFromScaled (40739852275013893/1000000000000000000:ℚ) (91305266483,91942618559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10161559929/8565824000:ℚ) (14413493116873,14438136966443), powerIntervalFromScaled (614351017/513949440:ℚ) (14650142010404,14676307290109)⟩,⟨powerIntervalFromScaled (90813708347886107/1000000000000000000:ℚ) (296009926400,297557342209), powerIntervalFromScaled (134323983595137431/1000000000000000000:ℚ) (525712962971,528011756345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17555352833637,17601580380445), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17818113328069,17866273084269)⟩,⟨powerIntervalFromScaled (404999680024286107/1000000000000000000:ℚ) (2654741797518,2659962178562), powerIntervalFromScaled (453320563011137431/1000000000000000000:ℚ) (3132183549498,3137574066372)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (31/64:ℚ) (2104460107865,2119770678265)⟩ ![
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13278316595137,13295921856694), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13459990246362,13478692266757)⟩,⟨powerIntervalFromScaled (492143955111061/500000000000000000:ℚ) (387292460,393164517), powerIntervalFromScaled (7780552020713157/200000000000000000:ℚ) (85328234245,85932481323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14650142010404,14676307290109), powerIntervalFromScaled (30950421913/25697472000:ℚ) (14888844987408,14916563116257)⟩,⟨powerIntervalFromScaled (19655956284626843/200000000000000000:ℚ) (332393905242,334074149316), powerIntervalFromScaled (71401398519888939/500000000000000000:ℚ) (575113907590,577551876822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17818113328069,17866273084269), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18082954382183,18133080105049)⟩,⟨powerIntervalFromScaled (83015382637926843/200000000000000000:ℚ) (2752225337884,2757490110950), powerIntervalFromScaled (232227247959488939/500000000000000000:ℚ) (3245705706357,3251120138649)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2104460107865,2119770678265), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13459990246362,13478692266757), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18770522214413043/500000000000000000:ℚ) (80981874150,81561658651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (14888844987408,14916563116257), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (52672214837886957/500000000000000000:ℚ) (368034060927,369838662126), powerIntervalFromScaled (30176563796094363/200000000000000000:ℚ) (623485857751,626053985467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18082954382183,18133080105049), powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503)⟩,⟨powerIntervalFromScaled (212377684576636957/500000000000000000:ℚ) (2846898591463,2852201576492), powerIntervalFromScaled (95038500229294363/200000000000000000:ℚ) (3356402644042,3361834729041)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (33/64:ℚ) (2407232436250,2423230279072)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13827285919439,13848240348819)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (71596273416739/1953125000000000:ℚ) (78200095758,78764042336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15372421869968,15403340716752)⟩,⟨powerIntervalFromScaled (3500161460985301/31250000000000000:ℚ) (402676954345,404597504454), powerIntervalFromScaled (79280644064959753/500000000000000000:ℚ) (670590694971,673280206249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18618886194418,18673045835605)⟩,⟨powerIntervalFromScaled (13563517036791551/31250000000000000:ℚ) (2938598081113,2943933627704), powerIntervalFromScaled (242765900007609753/500000000000000000:ℚ) (3464100049740,3469544115860)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2407232436250,2423230279072), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13827285919439,13848240348819), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14012910260714,14035020543084)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36254018427040993/1000000000000000000:ℚ) (76941046845,77497776936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15372421869968,15403340716752), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15617300079746,15649867174006)⟩,⟨powerIntervalFromScaled (118259576625859007/1000000000000000000:ℚ) (436096161189,438124357963), powerIntervalFromScaled (132668418237699/800000000000000:ℚ) (716210876498,719013254595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18618886194418,18673045835605), powerIntervalFromScaled (1017399767/755808000:ℚ) (18889980935573,18946208882752)⟩,⟨powerIntervalFromScaled (442906009070859007/1000000000000000000:ℚ) (3027168575883,3032531545410), powerIntervalFromScaled (396375754937379/800000000000000:ℚ) (3568631619008,3574082568333)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (35/64:ℚ) (2731865737148,2748403358595)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14012910260714,14035020543084), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14199853807712,14223139843189)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7266734454799911/200000000000000000:ℚ) (77189215752,77747370685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15617300079746,15649867174006), powerIntervalFromScaled (125027083/100774400:ℚ) (15864240981822,15898488499968)⟩,⟨powerIntervalFromScaled (24821061925840089/200000000000000000:ℚ) (468088439053,470216113688), powerIntervalFromScaled (86351458139029293/500000000000000000:ℚ) (760147109384,763054103438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18889980935573,18946208882752), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19163164202777,19221494921920)⟩,⟨powerIntervalFromScaled (90274679042380089/200000000000000000:ℚ) (3112462744679,3117848491641), powerIntervalFromScaled (252501779236629293/500000000000000000:ℚ) (3669838729303,3675292019361)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2731865737148,2748403358595), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14199853807712,14223139843189), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14388117704677,14412599493643)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36898638606723541/1000000000000000000:ℚ) (78956703489,79524972156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (15864240981822,15898488499968), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16113246694319,16149206999540)⟩,⟨powerIntervalFromScaled (129540078804276459/1000000000000000000:ℚ) (498470824644,500689957918), powerIntervalFromScaled (44790233160389297/250000000000000000:ℚ) (802216503800,805220130360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19163164202777,19221494921920), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19438437958766,19498906090814)⟩,⟨powerIntervalFromScaled (459432400899776459/1000000000000000000:ℚ) (3194340851206,3199745203877), powerIntervalFromScaled (128532710442239297/250000000000000000:ℚ) (3767570150646,3773021775509)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (37/64:ℚ) (3078553906812,3095469613750)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14388117704677,14412599493643), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14577703089793,14603400732439)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30360993924219/800000000000000:ℚ) (82283529615,82870675837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16113246694319,16149206999540), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16364319322094,16402024963356)⟩,⟨powerIntervalFromScaled (107649325247141/800000000000000:ℚ) (527078395448,529381125431), powerIntervalFromScaled (185207102864396429/1000000000000000000:ℚ) (842251089376,845343629107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19438437958766,19498906090814), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19715804155022,19778444515027)⟩,⟨powerIntervalFromScaled (373664626402901/800000000000000:ℚ) (3272670485033,3278089725500), powerIntervalFromScaled (522849058031496429/1000000000000000000:ℚ) (3861681788945,3867128259696)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3078553906812,3095469613750), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14577703089793,14603400732439), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14768611095255,14795544791131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (154272467372379/3906250000000000:ℚ) (87236962615,87851847332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16364319322094,16402024963356), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16617460956920,16656944667977)⟩,⟨powerIntervalFromScaled (4348995986961593/31250000000000000:ℚ) (553762519347,556141142703), powerIntervalFromScaled (47709755320104393/250000000000000000:ℚ) (880096611945,883270602488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19715804155022,19778444515027), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19995264731908,20060112308179)⟩,⟨powerIntervalFromScaled (14822386089861593/31250000000000000:ℚ) (3347326324503,3352757168131), powerIntervalFromScaled (132788946325154393/250000000000000000:ℚ) (3952036458141,3957474782790)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14768611095255,14795544791131), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14960842847335,14989032894907)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8305676033151431/200000000000000000:ℚ) (93909993409,94561587625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16617460956920,16656944667977), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16872673677657,16913968376074)⟩,⟨powerIntervalFromScaled (28671321200148569/200000000000000000:ℚ) (578389471505,580836439837), powerIntervalFromScaled (39210868461532601/200000000000000000:ℚ) (915611550667,918859776401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19995264731908,20060112308179), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20276821618809,20343911572073)⟩,⟨powerIntervalFromScaled (96227396699908569/200000000000000000:ℚ) (3418189927850,3423629502236), powerIntervalFromScaled (107809732381512601/200000000000000000:ℚ) (4038503678033,4043931340897)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14960842847335,14989032894907), powerIntervalFromScaled (1040238779/856582400:ℚ) (15154399466449,15183866262656)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (44057290292311923/1000000000000000000:ℚ) (102419165414,103116551199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16872673677657,16913968376074), powerIntervalFromScaled (826156537/642436800:ℚ) (17129959550428,17173098336612)⟩,⟨powerIntervalFromScaled (147125792739888077/1000000000000000000:ℚ) (600839334008,603347246310), powerIntervalFromScaled (100425388712867309/500000000000000000:ℚ) (948666311270,951981790543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20276821618809,20343911572073), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20560476734261,20629844396827)⟩,⟨powerIntervalFromScaled (487540586855088077/1000000000000000000:ℚ) (3485149549534,3490595372984), powerIntervalFromScaled (273262691723617309/500000000000000000:ℚ) (4120959495001,4126374435610)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15154399466449,15183866262656), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15349282067223,15380046107043)⟩,⟨powerIntervalFromScaled (202975418943823/1000000000000000000:ℚ) (38190005,38902302), powerIntervalFromScaled (9416519062107551/200000000000000000:ℚ) (112902016806,113654375242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17129959550428,17173098336612), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17389320628783,17434336785033)⟩,⟨powerIntervalFromScaled (30094682617472449/200000000000000000:ℚ) (621005117857,623566709869), powerIntervalFromScaled (205226092380056177/1000000000000000000:ℚ) (979142562266,982518532525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20560476734261,20629844396827), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20846231986086,20917912861026)⟩,⟨powerIntervalFromScaled (98705026294132449/200000000000000000:ℚ) (3548099979190,3553549938747), powerIntervalFromScaled (553583699979356177/1000000000000000000:ℚ) (4199286323404,4204686914950)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15349282067223,15380046107043), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15545491758556,15577573634575)⟩,⟨powerIntervalFromScaled (2833126297618409/1000000000000000000:ℚ) (1826989276,1850432926), powerIntervalFromScaled (25303180866314603/500000000000000000:ℚ) (125514380594,126330966976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17389320628783,17434336785033), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17650758953862,17697685943425)⟩,⟨powerIntervalFromScaled (76698747211685397/500000000000000000:ℚ) (638792063505,641400194563), powerIntervalFromScaled (209178104587381591/1000000000000000000:ℚ) (1006932688991,1010362590156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20846231986086,20917912861026), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21134089271518,21208119031848)⟩,⟨powerIntervalFromScaled (249544315076835397/500000000000000000:ℚ) (3606942401082,3612394730148), powerIntervalFromScaled (560221413429681591/1000000000000000000:ℚ) (4273372805599,4278757832966)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15545491758556,15577573634575), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15941896820249,15976676534715)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9863889009428673/125000000000000000:ℚ) (240869696614,242202805993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17650758953862,17697685943425), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18179875447689,18230725212764)⟩,⟨powerIntervalFromScaled (16451950931896327/125000000000000000:ℚ) (510233290389,512487083338), powerIntervalFromScaled (59865599983188739/250000000000000000:ℚ) (1227895243665,1231715787042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21134089271518,21208119031848), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21716117479955,21794952705894)⟩,⟨powerIntervalFromScaled (59993579902596327/125000000000000000:ℚ) (3405809524276,3411247731521), powerIntervalFromScaled (148971287311438739/250000000000000000:ℚ) (4678410639800,4683677778812)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15941896820249,15976676534715), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16343623410578,16381184494523)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (89745605561385803/1000000000000000000:ℚ) (290915606778,292443911535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18179875447689,18230725212764), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18717325118926,18772233660809)⟩,⟨powerIntervalFromScaled (134052257182614197/1000000000000000000:ℚ) (524153275931,526447566204), powerIntervalFromScaled (49130924066592027/200000000000000000:ℚ) (1274764755176,1278660178408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21716117479955,21794952705894), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22306576330436,22390361733466)⟩,⟨powerIntervalFromScaled (487676460409214197/1000000000000000000:ℚ) (3486574795203,3492020730820), powerIntervalFromScaled (121493485519732027/200000000000000000:ℚ) (4812442101313,4817658562893)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16343623410578,16381184494523), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16750680200918,16791106951137)⟩,⟨powerIntervalFromScaled (2990668508856999/1000000000000000000:ℚ) (1977974751,2003120206), powerIntervalFromScaled (20522629031446453/200000000000000000:ℚ) (354118263545,355874948619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18717325118926,18772233660809), powerIntervalFromScaled (1090913437/803046000:ℚ) (19263123866051,19322228600817)⟩,⟨powerIntervalFromScaled (26951405135513547/200000000000000000:ℚ) (528201636439,530507600841), powerIntervalFromScaled (250121496459143001/1000000000000000000:ℚ) (1308920219434,1312868594202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22306576330436,22390361733466), powerIntervalFromScaled (157715779/107072800:ℚ) (22905480632274,22994362255051)⟩,⟨powerIntervalFromScaled (98736429365713547/200000000000000000:ℚ) (3549756423595,3555206469517), powerIntervalFromScaled (617334861882543001/1000000000000000000:ℚ) (4927575959216,4932744469075)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16750680200918,16791106951137), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17580818639925,17627232643790)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (87872127957674693/500000000000000000:ℚ) (779869361351,782822076102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19263123866051,19322228600817), powerIntervalFromScaled (527069327/377904000:ℚ) (20379831267258,20447746225253)⟩,⟨powerIntervalFromScaled (37750055298975307/500000000000000000:ℚ) (225748062022,227019281559), powerIntervalFromScaled (6190988451748657/20000000000000000:ℚ) (1789589248383,1794156116438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22905480632274,22994362255051), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24128684041734,24228201495941)⟩,⟨powerIntervalFromScaled (219867893610125307/500000000000000000:ℚ) (2995428882713,3000782472487), powerIntervalFromScaled (13751898993124657/20000000000000000:ℚ) (5771914788760,5776615466395)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17580818639925,17627232643790), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18432379824481,18485127298338)⟩,⟨powerIntervalFromScaled (799617432663693/1000000000000000000:ℚ) (285516340,289976213), powerIntervalFromScaled (27125651897539407/125000000000000000:ℚ) (1062697119690,1066231836957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20379831267258,20447746225253), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21530121243017,21607412720853)⟩,⟨powerIntervalFromScaled (7862005944123093/125000000000000000:ℚ) (172676166741,173717479657), powerIntervalFromScaled (311428924818836307/1000000000000000000:ℚ) (1805555283816,1810139080202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24128684041734,24228201495941), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25385843090116,25496596220365)⟩,⟨powerIntervalFromScaled (54722665625073093/125000000000000000:ℚ) (2975914322629,2981261898391), powerIntervalFromScaled (700347274770036307/1000000000000000000:ℚ) (5929662909342,5934255039042)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18432379824481,18485127298338), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (206071008776062769/500000000000000000:ℚ) (2723718766994,2728971096355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21530121243017,21607412720853), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23931929748649,24029716287688)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (214507667786061971/500000000000000000:ℚ) (2888890909684,2894209340628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25385843090116,25496596220365), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (141602154505687231/500000000000000000:ℚ) (1570622275983,1574934806413), powerIntervalFromScaled (419898987517261971/500000000000000000:ℚ) (7740027388491,7742965050243)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T18Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T18Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T18Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T18Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T18Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T18Pack4Fast.wy smallRowParametersB4T18Pack4Fast.wz smallRowParametersB4T18Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7564068273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5521900273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-224347/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7854810273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4590514273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-136993/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8560338273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3219722273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-68553/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB4T16Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB4T17Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB4T18Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
