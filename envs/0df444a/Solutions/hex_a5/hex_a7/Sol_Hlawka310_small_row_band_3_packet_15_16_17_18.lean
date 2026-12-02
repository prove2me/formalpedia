-- Prove2me | solution 1 for Hlawka310.small_row_band_3_packet_15_16_17_18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:28:10.139294+00:00
-- url     : https://prove2.me/submissions/54912db7-da1e-4003-be03-10ca758aad6a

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

def smallRowParametersB3T15Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(7859540273129/8000000000000:ℚ),(4593452273129/8000000000000:ℚ),(-140067/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (31885837/160609200:ℚ) (314304531100,319427548148)⟩,⟨powerIntervalFromScaled (15715226554887231/500000000000000000:ℚ) (61927202237,62399059625), powerIntervalFromScaled (353973205254453021/500000000000000000:ℚ) (6019744092727,6024307140724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (85987307/3212184000:ℚ) (4316548419,4475692880)⟩,⟨powerIntervalFromScaled (215827420837231/500000000000000000:ℚ) (113602671,115550161), powerIntervalFromScaled (280853425188003021/500000000000000000:ℚ) (4284583886647,4290008847863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (3978399/2141456000:ℚ) (14310612,15239415)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (280853425188003021/500000000000000000:ℚ) (4284583886647,4290008847863)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (314304531100,319427548148), powerIntervalFromScaled (12240313/200761500:ℚ) (25126955802,25839776622)⟩,⟨powerIntervalFromScaled (102813041467270311/200000000000000000:ℚ) (3761369597214,3766864447028), powerIntervalFromScaled (903782685750112221/1000000000000000000:ℚ) (8618601389084,8620514444937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/3212184000:ℚ) (4316548419,4475692880), powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357)⟩,⟨powerIntervalFromScaled (98418277812570311/200000000000000000:ℚ) (3527494235583,3532986009515), powerIntervalFromScaled (872287500223312221/1000000000000000000:ℚ) (8180885785844,8183338448651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (14310612,15239415), powerIntervalFromScaled (747574441/3212184000:ℚ) (441639210353,448124908561)⟩,⟨powerIntervalFromScaled (94367338828490311/200000000000000000:ℚ) (3316211962539,3321681082622), powerIntervalFromScaled (871838499874112221/1000000000000000000:ℚ) (8174698508137,8177158552477)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (25126955802,25839776622), powerIntervalFromScaled (306312941/1606092000:ℚ) (288433129552,293252141926)⟩,⟨powerIntervalFromScaled (33629405551197313/40000000000000000:ℚ) (7749754256525,7752704264031), powerIntervalFromScaled (986942741970827763/1000000000000000000:ℚ) (9808715214350,9808998045928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357), powerIntervalFromScaled (1776981197/6424368000:ℚ) (639093180593,647359699120)⟩,⟨powerIntervalFromScaled (32212975322421313/40000000000000000:ℚ) (7274877873693,7278334191613), powerIntervalFromScaled (965321310764227763/1000000000000000000:ℚ) (9494576542521,9495311738672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (441639210353,448124908561), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1045747018940,1056838810936)⟩,⟨powerIntervalFromScaled (30575058875157313/40000000000000000:ℚ) (6737860427804,6741833404164), powerIntervalFromScaled (945291516515727763/1000000000000000000:ℚ) (9206494251798,9207630680598)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (288433129552,293252141926), powerIntervalFromScaled (1433642201/6424368000:ℚ) (403669729721,409769924956)⟩,⟨powerIntervalFromScaled (473557964486878549/500000000000000000:ℚ) (9232616643385,9233717237538), powerIntervalFromScaled (1968195261846299/2000000000000000:ℚ) (9767192093595,9767535589907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (639093180593,647359699120), powerIntervalFromScaled (310303069/1027898880:ℚ) (770634328461,779919886696)⟩,⟨powerIntervalFromScaled (455050466399878549/500000000000000000:ℚ) (8707285405718,8709085039450), powerIntervalFromScaled (1898063251638099/2000000000000000:ℚ) (9260071505222,9261134318089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1045747018940,1056838810936), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1240040842762,1252195878528)⟩,⟨powerIntervalFromScaled (431436666808278549/500000000000000000:ℚ) (8051471112570,8054076707897), powerIntervalFromScaled (1816732483968699/2000000000000000:ℚ) (8682908105320,8684739051120)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/6424368000:ℚ) (403669729721,409769924956), powerIntervalFromScaled (821016319/3212184000:ℚ) (539709350638,547122315436)⟩,⟨powerIntervalFromScaled (239249202404417389/250000000000000000:ℚ) (9374503567084,9375407604310), powerIntervalFromScaled (993746100783939759/1000000000000000000:ℚ) (9908235042179,9908371412031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/1027898880:ℚ) (770634328461,779919886696), powerIntervalFromScaled (1401204777/4282912000:ℚ) (915359430776,925644096718)⟩,⟨powerIntervalFromScaled (229786157872367389/250000000000000000:ℚ) (8834727864192,8836362151000), powerIntervalFromScaled (957049640909939759/1000000000000000000:ℚ) (9375264067375,9376167042405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1240040842762,1252195878528), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1452058260657,1465210439284)⟩,⟨powerIntervalFromScaled (216296999308217389/250000000000000000:ℚ) (8083229180165,8085797531494), powerIntervalFromScaled (910108989479839759/1000000000000000000:ℚ) (8707398675738,8709198163739)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (539709350638,547122315436), powerIntervalFromScaled (3492455713/12848736000:ℚ) (615657073787,623729333105)⟩,⟨powerIntervalFromScaled (970645344951510653/1000000000000000000:ℚ) (9571626186071,9572251844324), powerIntervalFromScaled (989870180104600639/1000000000000000000:ℚ) (9851498561284,9851718612871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (915359430776,925644096718), powerIntervalFromScaled (17464109261/51394944000:ℚ) (992713050258,1003486353260)⟩,⟨powerIntervalFromScaled (932669642936010653/1000000000000000000:ℚ) (9026420474966,9027800905227), powerIntervalFromScaled (952305172090800639/1000000000000000000:ℚ) (9307046654450,9308044542439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1452058260657,1465210439284), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1564771294222,1578392899840)⟩,⟨powerIntervalFromScaled (875178988278010653/1000000000000000000:ℚ) (8220766637619,8223171554646), powerIntervalFromScaled (898635289102700639/1000000000000000000:ℚ) (8546566391886,8548570575826)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (3492455713/12848736000:ℚ) (615657073787,623729333105), powerIntervalFromScaled (74016923/256974720:ℚ) (696952111462,705681174521)⟩,⟨powerIntervalFromScaled (972248491441515839/1000000000000000000:ℚ) (9594865932906,9595458370443), powerIntervalFromScaled (495718411510574833/500000000000000000:ℚ) (9874418850029,9874605154523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17464109261/51394944000:ℚ) (992713050258,1003486353260), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1073417905029,1084670809902)⟩,⟨powerIntervalFromScaled (934349527903415839/1000000000000000000:ℚ) (9050321444722,9051669794940), powerIntervalFromScaled (476865612687024833/500000000000000000:ℚ) (9327534148046,9328503609236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1564771294222,1578392899840), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1681983376280,1696052747626)⟩,⟨powerIntervalFromScaled (873211334131015839/1000000000000000000:ℚ) (8193621029266,8196058476743), powerIntervalFromScaled (448262700488824833/500000000000000000:ℚ) (8517095529913,8519136735536)⟩⟩])

private theorem firstLRLRRLChecked : firstLRLRRL.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def firstLRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (35/128:ℚ) (623557173614,631695377803)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (696952111462,705681174521), powerIntervalFromScaled (7610082737/25697472000:ℚ) (739618576720,748674120127)⟩,⟨powerIntervalFromScaled (244295416207064921/250000000000000000:ℚ) (9666491694715,9666981217784), powerIntervalFromScaled (493838434971261417/500000000000000000:ℚ) (9819438613941,9819705736153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1073417905029,1084670809902), powerIntervalFromScaled (2169245549/6046464000:ℚ) (1115032436229,1126521354627)⟩,⟨powerIntervalFromScaled (234849235344564921/250000000000000000:ℚ) (9122256089273,9123507321487), powerIntervalFromScaled (475015145292911417/500000000000000000:ℚ) (9274394220637,9275437275484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1681983376280,1696052747626), powerIntervalFromScaled (90857961089/205579776000:ℚ) (1742283245138,1756567868236)⟩,⟨powerIntervalFromScaled (219098072504339921/250000000000000000:ℚ) (8237519548122,8239904322257), powerIntervalFromScaled (444586871730361417/500000000000000000:ℚ) (8414662289005,8416830986500)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/128:ℚ) (623557173614,631695377803), powerIntervalFromScaled (17/64:ℚ) (586051183643,593872011483)⟩ ![
    ⟨⟨powerIntervalFromScaled (7610082737/25697472000:ℚ) (739618576720,748674120127), powerIntervalFromScaled (3909236587/12848736000:ℚ) (783638048784,793018281213)⟩,⟨powerIntervalFromScaled (977152515819233493/1000000000000000000:ℚ) (9666067974620,9666558108838), powerIntervalFromScaled (987639736399762533/1000000000000000000:ℚ) (9818896114790,9819164032162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169245549/6046464000:ℚ) (1115032436229,1126521354627), powerIntervalFromScaled (1250894209/3426329600:ℚ) (1157491178370,1169213376658)⟩,⟨powerIntervalFromScaled (939533006274733493/1000000000000000000:ℚ) (9124197773996,9125446373015), powerIntervalFromScaled (950098350448862533/1000000000000000000:ℚ) (9275370583400,9276412290165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90857961089/205579776000:ℚ) (1742283245138,1756567868236), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1803715821291,1818209676058)⟩,⟨powerIntervalFromScaled (874633376334733493/1000000000000000000:ℚ) (8213236542334,8215650496607), powerIntervalFromScaled (887373269557962533/1000000000000000000:ℚ) (8389636079737,8391835643938)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (586051183643,593872011483), powerIntervalFromScaled (33/128:ℚ) (549781973999,557285132091)⟩ ![
    ⟨⟨powerIntervalFromScaled (3909236587/12848736000:ℚ) (783638048784,793018281213), powerIntervalFromScaled (8026863611/25697472000:ℚ) (829015655134,838718412070)⟩,⟨powerIntervalFromScaled (976847805930073573/1000000000000000000:ℚ) (9661638961364,9662135482068), powerIntervalFromScaled (987327831695706769/1000000000000000000:ℚ) (9814339749126,9814614343156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1250894209/3426329600:ℚ) (1157491178370,1169213376658), powerIntervalFromScaled (38176478207/102789888000:ℚ) (1200796198043,1212748788593)⟩,⟨powerIntervalFromScaled (939444768277773573/1000000000000000000:ℚ) (9122938577667,9124188884402), powerIntervalFromScaled (949942518737106769/1000000000000000000:ℚ) (9273135125169,9274179918246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1803715821291,1818209676058), powerIntervalFromScaled (31274796153/68526592000:ℚ) (1866283675576,1880980545415)⟩,⟨powerIntervalFromScaled (872621592595573573/1000000000000000000:ℚ) (8185490588437,8187937753102), powerIntervalFromScaled (885320054445006769/1000000000000000000:ℚ) (8361125902333,8363360494623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/128:ℚ) (549781973999,557285132091), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (8026863611/25697472000:ℚ) (829015655134,838718412070), powerIntervalFromScaled (257351689/803046000:ℚ) (875756407011,885779157970)⟩,⟨powerIntervalFromScaled (976267597142230021/1000000000000000000:ℚ) (9653207315207,9653715985690), powerIntervalFromScaled (986741224845334721/1000000000000000000:ℚ) (9805772310694,9806059450457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38176478207/102789888000:ℚ) (1200796198043,1212748788593), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1244949531293,1257129474433)⟩,⟨powerIntervalFromScaled (939132565495930021/1000000000000000000:ℚ) (9118483747846,9119740094119), powerIntervalFromScaled (949563170554434721/1000000000000000000:ℚ) (9267693967793,9268746269670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31274796153/68526592000:ℚ) (1866283675576,1880980545415), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1929989343553,1944882817681)⟩,⟨powerIntervalFromScaled (870357231171130021/1000000000000000000:ℚ) (8154297060469,8156781394598), powerIntervalFromScaled (883014422801134721/1000000000000000000:ℚ) (8329147746419,8331421455111)⟩⟩]))

private theorem firstLRLRRRChecked : firstLRLRRR.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split firstLRLRRL firstLRLRRR

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split firstLRLRRLChecked firstLRLRRRChecked

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (31/128:ℚ) (480933123849,487801546134)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (875756407011,885779157970), powerIntervalFromScaled (1688728897/5139494400:ℚ) (923865204967,934205060401)⟩,⟨powerIntervalFromScaled (243852993867123941/250000000000000000:ℚ) (9640777636640,9641304197935), powerIntervalFromScaled (985880011855572119/1000000000000000000:ℚ) (9793198560237,9793504092167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1244949531293,1257129474433), powerIntervalFromScaled (13158594027/34263296000:ℚ) (1289953184582,1302357290490)⟩,⟨powerIntervalFromScaled (234649188114898941/250000000000000000:ℚ) (9110839837879,9112106539653), powerIntervalFromScaled (948960699427372119/1000000000000000000:ℚ) (9259054557481,9260118771960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1929989343553,1944882817681), powerIntervalFromScaled (96790815829/205579776000:ℚ) (1994835326542,2009918802241)⟩,⟨powerIntervalFromScaled (216960150321123941/250000000000000000:ℚ) (8119672996563,8122198379503), powerIntervalFromScaled (880456718201372119/1000000000000000000:ℚ) (8293719281149,8296036112944)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/128:ℚ) (480933123849,487801546134), powerIntervalFromScaled (15/64:ℚ) (448342748690,454894867936)⟩ ![
    ⟨⟨powerIntervalFromScaled (1688728897/5139494400:ℚ) (923865204967,934205060401), powerIntervalFromScaled (4326017461/12848736000:ℚ) (973346844025,984000561929)⟩,⟨powerIntervalFromScaled (487140525625557477/500000000000000000:ℚ) (9624356471075,9624906631743), powerIntervalFromScaled (98474431607627739/100000000000000000:ℚ) (9776625230714,9776954968398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13158594027/34263296000:ℚ) (1289953184582,1302357290490), powerIntervalFromScaled (20062717009/51394944000:ℚ) (1335809135702,1348434066244)⟩,⟨powerIntervalFromScaled (468918850409807477/500000000000000000:ℚ) (9100014711960,9101296062593), powerIntervalFromScaled (94813551811477739/100000000000000000:ℚ) (9247225671039,9248306176493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96790815829/205579776000:ℚ) (1994835326542,2009918802241), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2060824092604,2076090777421)⟩,⟨powerIntervalFromScaled (432536014850957477/500000000000000000:ℚ) (8081637111165,8084207334015), powerIntervalFromScaled (87764730391877739/100000000000000000:ℚ) (8254859868194,8257223739657)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (448342748690,454894867936), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (4326017461/12848736000:ℚ) (973346844025,984000561929), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1076447326333,1087717664729)⟩,⟨powerIntervalFromScaled (7559532766912697/7812500000000000:ℚ) (9527821669685,9528509716674), powerIntervalFromScaled (986736026693570989/1000000000000000000:ℚ) (9805696401972,9805983652841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20062717009/51394944000:ℚ) (1335809135702,1348434066244), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1430085704440,1443141685493)⟩,⟨powerIntervalFromScaled (3640928875345411/3906250000000000:ℚ) (9018004585525,9019396289200), powerIntervalFromScaled (950489797525870989/1000000000000000000:ℚ) (9280986782461,9282020731859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2060824092604,2076090777421), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2196239685510,2211851662909)⟩,⟨powerIntervalFromScaled (1670325770208643/1953125000000000:ℚ) (7946569026600,7949296313318), powerIntervalFromScaled (877988301835670989/1000000000000000000:ℚ) (8259573392467,8261931572678)⟩⟩])

private theorem firstLRRLLLChecked : firstLRRLLL.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) false)=true :=
  by decide +kernel

private def firstLRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (13/64:ℚ) (330075758244,335379100679)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1076447326333,1087717664729), powerIntervalFromScaled (948559667/2569747200:ℚ) (1185094277795,1196964192641)⟩,⟨powerIntervalFromScaled (963706291281331291/1000000000000000000:ℚ) (9471243274983,9472011459412), powerIntervalFromScaled (245705738546320591/250000000000000000:ℚ) (9748607022044,9748977585716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1430085704440,1443141685493), powerIntervalFromScaled (21362020883/51394944000:ℚ) (1527794518570,1541266461636)⟩,⟨powerIntervalFromScaled (929276064381831291/1000000000000000000:ℚ) (8978199163124,8979644028868), powerIntervalFromScaled (236864779093645591/250000000000000000:ℚ) (9237533127820,9238626965219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2196239685510,2211851662909), powerIntervalFromScaled (52103442127/102789888000:ℚ) (2336255236392,2352183112204)⟩,⟨powerIntervalFromScaled (848184399325031291/1000000000000000000:ℚ) (7850867392007,7853703896485), powerIntervalFromScaled (217710929566895591/250000000000000000:ℚ) (8160995629242,8163471996496)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (330075758244,335379100679), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (948559667/2569747200:ℚ) (1185094277795,1196964192641), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1299322709140,1311772548549)⟩,⟨powerIntervalFromScaled (958692379340629849/1000000000000000000:ℚ) (9398920927153,9399790814588), powerIntervalFromScaled (39112717755332621/40000000000000000:ℚ) (9675742345849,9676218519434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21362020883/51394944000:ℚ) (1527794518570,1541266461636), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1628950452258,1642822143575)⟩,⟨powerIntervalFromScaled (925587419838029849/1000000000000000000:ℚ) (8925878783654,8927393125393), powerIntervalFromScaled (37741916792232621/40000000000000000:ℚ) (9181551109935,9182721652559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52103442127/102789888000:ℚ) (2336255236392,2352183112204), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2480889383522,2497102319217)⟩,⟨powerIntervalFromScaled (840159402273829849/1000000000000000000:ℚ) (7741956899744,7744915578675), powerIntervalFromScaled (34508073920944621/40000000000000000:ℚ) (8049119854479,8051728199805)⟩⟩])

private theorem firstLRRLLRChecked : firstLRRLLR.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) true)=true :=
  by decide +kernel

private def firstLRRLL : SmallRowFastTree := .split firstLRRLLL firstLRRLLR

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRRLLLChecked firstLRRLLRChecked

private def firstLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1299322709140,1311772548549), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1544657656389,1558198367344)⟩,⟨powerIntervalFromScaled (234994528271263359/250000000000000000:ℚ) (9130550496907,9131790476445), powerIntervalFromScaled (195305403164123381/200000000000000000:ℚ) (9656976920015,9657480159953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1628950452258,1642822143575), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1841661274958,1856279444134)⟩,⟨powerIntervalFromScaled (227542501351513359/250000000000000000:ℚ) (8708256522670,8710054906915), powerIntervalFromScaled (188712848301763381/200000000000000000:ℚ) (9181784500912,9182954724804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2480889383522,2497102319217), powerIntervalFromScaled (28276541591/51394944000:ℚ) (2784085787810,2800770699660)⟩,⟨powerIntervalFromScaled (203930219963363359/250000000000000000:ℚ) (7413303899833,7416617272878), powerIntervalFromScaled (171674069676483381/200000000000000000:ℚ) (7989803006690,7992480388556)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1544657656389,1558198367344), powerIntervalFromScaled (144618763/321218400:ℚ) (1812707984801,1827231634559)⟩,⟨powerIntervalFromScaled (184667667470224323/200000000000000000:ℚ) (8894025386157,8895581802116), powerIntervalFromScaled (240013623923927397/250000000000000000:ℚ) (9418551024304,9419393388762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1841661274958,1856279444134), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2068329845953,2083616736348)⟩,⟨powerIntervalFromScaled (179539965434444323/200000000000000000:ℚ) (8533495870973,8535516493002), powerIntervalFromScaled (232588533459702397/250000000000000000:ℚ) (8993509127865,8994933577485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/51394944000:ℚ) (2784085787810,2800770699660), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3105969386699,3122986316131)⟩,⟨powerIntervalFromScaled (158752573838784323/200000000000000000:ℚ) (7121922588093,7125532282635), powerIntervalFromScaled (209027920638402397/250000000000000000:ℚ) (7687208381973,7690227616154)⟩⟩])

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1812707984801,1827231634559), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (400438413234518081/500000000000000000:ℚ) (7215915204368,7219431221054), powerIntervalFromScaled (473209600760062769/500000000000000000:ℚ) (9222637935519,9223752231468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2068329845953,2083616736348), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (400438413234518081/500000000000000000:ℚ) (7215915204368,7219431221054), powerIntervalFromScaled (460428507702462769/500000000000000000:ℚ) (8858925058991,8860527640938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3105969386699,3122986316131), powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301)⟩,⟨powerIntervalFromScaled (327135793999868081/500000000000000000:ℚ) (5361169010295,5366160985513), powerIntervalFromScaled (408546530665162769/500000000000000000:ℚ) (7431636240496,7434930392108)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (674132563/803046000:ℚ) (6876547517642,6888590993863)⟩,⟨powerIntervalFromScaled (4388309006137/10000000000000:ℚ) (2980997520818,2986388885350), powerIntervalFromScaled (218720831242376059/250000000000000000:ℚ) (8216685857828,8219095673681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (837540147/1070728000:ℚ) (5911785316183,5926323979200)⟩,⟨powerIntervalFromScaled (3344110013/6250000000:ℚ) (3989229801606,3994706744705), powerIntervalFromScaled (218720831242376059/250000000000000000:ℚ) (8216685857828,8219095673681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4582979626720,4599719491301), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8470227211576,8476801223298)⟩,⟨powerIntervalFromScaled (1400049388351/5000000000000:ℚ) (1540388701731,1544696428571), powerIntervalFromScaled (182062388954851059/250000000000000000:ℚ) (6275134786312,6279501882338)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6876547517642,6888590993863), powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27906595810530687/40000000000000000:ℚ) (5891713853156,5896369092923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5911785316183,5926323979200), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755)⟩,⟨powerIntervalFromScaled (218543258265765279/1000000000000000000:ℚ) (1070190476930,1073766960993), powerIntervalFromScaled (31765644616366687/40000000000000000:ℚ) (7126910219693,7130514989574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8470227211576,8476801223298), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (21531877034794687/40000000000000000:ℚ) (4024770316697,4030242686246)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245), powerIntervalFromScaled (1090913437/803046000:ℚ) (19204199926669,19263123866054)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (542772317540712221/1000000000000000000:ℚ) (4074037814450,4079503070017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755), powerIntervalFromScaled (762384863/642436800:ℚ) (14399665725764,14424336623144)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (154337663261609689/200000000000000000:ℚ) (6832785042877,6836671198619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20076458692458,20142258988556)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (630685829790912221/1000000000000000000:ℚ) (5079589313174,5084728639961)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19204199926669,19263123866054), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23322797579784,23415709025317)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (302297708158503021/500000000000000000:ℚ) (4773821636005,4779094536054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14399665725764,14424336623144), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17139550872376,17182961867979)⟩,⟨powerIntervalFromScaled (9339649708396979/500000000000000000:ℚ) (28826557561,29079380850), powerIntervalFromScaled (107250560706990549/200000000000000000:ℚ) (4002331329356,4007806641259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20076458692458,20142258988556), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23803185798439,23900298574111)⟩,⟨powerIntervalFromScaled (6285298626889451/200000000000000000:ℚ) (61915737207,62387524482), powerIntervalFromScaled (326527185598203021/500000000000000000:ℚ) (5346518783678,5351518979906)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23322797579784,23415709025317), powerIntervalFromScaled (4988825059/3212184000:ℚ) (25541796638991,25654492119498)⟩,⟨powerIntervalFromScaled (1732318768603169/7812500000000000:ℚ) (1093249701401,1096868337422), powerIntervalFromScaled (590362132777323051/1000000000000000000:ℚ) (4609590930777,4614923622676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17139550872376,17182961867979), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18604710048304,18659016177419)⟩,⟨powerIntervalFromScaled (109185461430576949/1000000000000000000:ℚ) (386010393775,387890478666), powerIntervalFromScaled (3098342721559331/7812500000000000:ℚ) (2569013491777,2574231305476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23803185798439,23900298574111), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25793145628230,25908141199369)⟩,⟨powerIntervalFromScaled (8430488257709551/31250000000000000:ℚ) (1458370350902,1462568178862), powerIntervalFromScaled (615727040764423051/1000000000000000000:ℚ) (4903537038878,4908756737912)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4988825059/3212184000:ℚ) (25541796638991,25654492119498), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (149399831949437231/500000000000000000:ℚ) (1694648705759,1699145700176), powerIntervalFromScaled (690338952027335229/1000000000000000000:ℚ) (5801025978399,5805744014377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18604710048304,18659016177419), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (89905362822964771/1000000000000000000:ℚ) (290138343779,291675776989), powerIntervalFromScaled (197454497584912769/500000000000000000:ℚ) (2553048177296,2558257373910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25793145628230,25908141199369), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (161967281411387231/500000000000000000:ℚ) (1908204999593,1912929708241), powerIntervalFromScaled (690338952027335229/1000000000000000000:ℚ) (5801025978399,5805744014377)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T15Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T15Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (322836769/535364000:ℚ) (3387773698402,3404952468057)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (170247623402962769/500000000000000000:ℚ) (2053264420818,2058123157005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (120138137/321218400:ℚ) (1218889185753,1230935846551)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237867879140153021/500000000000000000:ℚ) (3356559412361,3362034373127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1427281494022,1440325084515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237867879140153021/500000000000000000:ℚ) (3356559412361,3362034373127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3387773698402,3404952468057), powerIntervalFromScaled (120138137/160609200:ℚ) (5372400917875,5388021374141)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (533062561095112221/1000000000000000000:ℚ) (3967391214883,3972870734109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1218889185753,1230935846551), powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837)⟩,⟨powerIntervalFromScaled (53860456942970311/200000000000000000:ℚ) (1454611772049,1458804401407), powerIntervalFromScaled (749951012360012221/1000000000000000000:ℚ) (6551834124906,6555971434298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1427281494022,1440325084515), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156)⟩,⟨powerIntervalFromScaled (41508637136590311/200000000000000000:ℚ) (991978205755,995406084563), powerIntervalFromScaled (729111781533112221/1000000000000000000:ℚ) (6286055454079,6290413820800)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5372400917875,5388021374141), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5944954583091,5959419007425)⟩,⟨powerIntervalFromScaled (10964738089201313/40000000000000000:ℚ) (1492999027883,1497244075217), powerIntervalFromScaled (398192637835389741/1000000000000000000:ℚ) (2584303804992,2589529732499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837), powerIntervalFromScaled (713423611/1284873600:ℚ) (2839241505728,2855995142396)⟩,⟨powerIntervalFromScaled (23378433549317313/40000000000000000:ℚ) (4542039616422,4547394384591), powerIntervalFromScaled (689702749345389741/1000000000000000000:ℚ) (5793171656736,5797895032330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3074068724043,3091059993156), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3590925280608,3608152155364)⟩,⟨powerIntervalFromScaled (20369805497445313/40000000000000000:ℚ) (3709658074394,3715154162477), powerIntervalFromScaled (628025857218589741/1000000000000000000:ℚ) (5048138859473,5053293221447)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5944954583091,5959419007425), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6242837055438,6256596658912)⟩,⟨powerIntervalFromScaled (154088563262590123/500000000000000000:ℚ) (1773375033350,1777960402177), powerIntervalFromScaled (369132712412835819/1000000000000000000:ℚ) (2311968143306,2317028530993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2839241505728,2855995142396), powerIntervalFromScaled (2455702391/4282912000:ℚ) (3041265149853,3058228417607)⟩,⟨powerIntervalFromScaled (314006975327840123/500000000000000000:ℚ) (5047998221377,5053152649929), powerIntervalFromScaled (679704020149135819/1000000000000000000:ℚ) (5670178855180,5674983759003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3590925280608,3608152155364), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3865445197716,3882652249794)⟩,⟨powerIntervalFromScaled (272785783718490123/500000000000000000:ℚ) (4104950643231,4110410980373), powerIntervalFromScaled (604535642661135819/1000000000000000000:ℚ) (4773128105111,4778401275591)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6242837055438,6256596658912), powerIntervalFromScaled (878544601/1070728000:ℚ) (6548489874839,6561457404148)⟩,⟨powerIntervalFromScaled (152998953634412803/500000000000000000:ℚ) (1754978184269,1759543378116), powerIntervalFromScaled (365171732007227763/1000000000000000000:ℚ) (2275604337768,2280639111366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2455702391/4282912000:ℚ) (3041265149853,3058228417607), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3250701992512,3267816324895)⟩,⟨powerIntervalFromScaled (317681007597062803/500000000000000000:ℚ) (5135029696028,5140141812543), powerIntervalFromScaled (685328922565727763/1000000000000000000:ℚ) (5739266162131,5744025754552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3865445197716,3882652249794), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4150762630871,4167852560531)⟩,⟨powerIntervalFromScaled (272679195815262803/500000000000000000:ℚ) (4102593863360,4108054587750), powerIntervalFromScaled (602910917779427763/1000000000000000000:ℚ) (4754289378699,4759569837446)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6548489874839,6561457404148), powerIntervalFromScaled (431016251/513949440:ℚ) (6861937379608,6874023586743)⟩,⟨powerIntervalFromScaled (150345281397528549/500000000000000000:ℚ) (1710431234086,1714946375338), powerIntervalFromScaled (716183912788899/2000000000000000:ℚ) (2211069242091,2216056411622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3250701992512,3267816324895), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3467584406772,3484788682882)⟩,⟨powerIntervalFromScaled (319807026590578549/500000000000000000:ℚ) (5185608028142,5190694541320), powerIntervalFromScaled (1375741489254299/2000000000000000:ℚ) (5770573409492,5775312059398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4150762630871,4167852560531), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4446928010442,4463799486150)⟩,⟨powerIntervalFromScaled (270856486427178549/500000000000000000:ℚ) (4062358689488,4067825712290), powerIntervalFromScaled (1195729361582499/2000000000000000:ℚ) (4695930161681,4701232489190)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6861937379608,6874023586743), powerIntervalFromScaled (7261227871/8565824000:ℚ) (7021591618961,7033203082636)⟩,⟨powerIntervalFromScaled (77097183224417389/250000000000000000:ℚ) (1775164665000,1779751981162), powerIntervalFromScaled (6752411660634439/20000000000000000:ℚ) (2027841656304,2032678041690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3467584406772,3484788682882), powerIntervalFromScaled (15898569661/25697472000:ℚ) (3578827588219,3596053133410)⟩,⟨powerIntervalFromScaled (163025931955067389/250000000000000000:ℚ) (5335085903548,5340092473760), powerIntervalFromScaled (13541117606306439/20000000000000000:ℚ) (5637746019332,5642571762205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4446928010442,4463799486150), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4599094054384,4615817070579)⟩,⟨powerIntervalFromScaled (137531833525842389/250000000000000000:ℚ) (4155420449437,4160872010905), powerIntervalFromScaled (11582430398966439/20000000000000000:ℚ) (4481196389463,4486569758778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (921136828450,931459021171), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (7021591618961,7033203082636), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7183203449963,7194317124913)⟩,⟨powerIntervalFromScaled (303218585150267501/1000000000000000000:ℚ) (1731604432190,1736143576976), powerIntervalFromScaled (331953911859939759/1000000000000000000:ℚ) (1978024576602,1982815777923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/25697472000:ℚ) (3578827588219,3596053133410), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3691943923344,3709174525395)⟩,⟨powerIntervalFromScaled (651732845102067501/1000000000000000000:ℚ) (5330627616027,5335636661893), powerIntervalFromScaled (676230314934139759/1000000000000000000:ℚ) (5627647147823,5632479322758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4599094054384,4615817070579), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4753990366255,4770538121879)⟩,⟨powerIntervalFromScaled (545596485453667501/1000000000000000000:ℚ) (4105226154314,4110686446054), powerIntervalFromScaled (574203668317639759/1000000000000000000:ℚ) (4425388379905,4430777727247)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7183203449963,7194317124913), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7346775789058,7357368389675)⟩,⟨powerIntervalFromScaled (297281439294510653/1000000000000000000:ℚ) (1682010612321,1686492917087), powerIntervalFromScaled (325520770172100639/1000000000000000000:ℚ) (1921951461041,1926689558627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3691943923344,3709174525395), powerIntervalFromScaled (16364311787/25697472000:ℚ) (3806937229417,3824156372509)⟩,⟨powerIntervalFromScaled (650602641011110653/1000000000000000000:ℚ) (5317049063913,5322065615546), powerIntervalFromScaled (674646722834000639/1000000000000000000:ℚ) (5608291782159,5613136209087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4753990366255,4770538121879), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4911622869318,4927968085812)⟩,⟨powerIntervalFromScaled (540221469680810653/1000000000000000000:ℚ) (4045933248906,4051402672290), powerIntervalFromScaled (568442078542900639/1000000000000000000:ℚ) (4360290548586,4365697205436)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (743545520769,752630519969), powerIntervalFromScaled (37/128:ℚ) (702299492293,711070132203)⟩ ![
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7346775789058,7357368389675), powerIntervalFromScaled (44731722541/51394944000:ℚ) (7429298053293,7439621310056)⟩,⟨powerIntervalFromScaled (298854477888015839/1000000000000000000:ℚ) (1695105556595,1699603079379), powerIntervalFromScaled (313814809647810683/1000000000000000000:ℚ) (1821251336584,1825887879418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/25697472000:ℚ) (3806937229417,3824156372509), powerIntervalFromScaled (10987164879/17131648000:ℚ) (3865138926541,3882346052739)⟩,⟨powerIntervalFromScaled (654582003619715839/1000000000000000000:ℚ) (5364907172132,5369897040100), powerIntervalFromScaled (667798665611910683/1000000000000000000:ℚ) (5524837548379,5529733656375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4911622869318,4927968085812), powerIntervalFromScaled (8740104197/12092928000:ℚ) (4991467022250,5007700591992)⟩,⟨powerIntervalFromScaled (542046549694415839/1000000000000000000:ℚ) (4066035171295,4071501643186), powerIntervalFromScaled (557330101621810683/1000000000000000000:ℚ) (4235615127997,4241050867640)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/128:ℚ) (702299492293,711070132203), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (44731722541/51394944000:ℚ) (7429298053293,7439621310056), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7512311526279,7522359528515)⟩,⟨powerIntervalFromScaled (295267379410099893/1000000000000000000:ℚ) (1665291778330,1669754432020), powerIntervalFromScaled (155036362535274833/500000000000000000:ℚ) (1789427332117,1794030071632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10987164879/17131648000:ℚ) (3865138926541,3882346052739), powerIntervalFromScaled (331943657/513949440:ℚ) (3923811276604,3941002144570)⟩,⟨powerIntervalFromScaled (653403117804599893/1000000000000000000:ℚ) (5350714932827,5355712780489), powerIntervalFromScaled (333244318872874833/500000000000000000:ℚ) (5508918425779,5513824179336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8740104197/12092928000:ℚ) (4991467022250,5007700591992), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5071997409100,5088112335844)⟩,⟨powerIntervalFromScaled (538692098677199893/1000000000000000000:ℚ) (4029112876549,4034584655072), powerIntervalFromScaled (276927914087424833/500000000000000000:ℚ) (4196871879010,4202315548065)⟩⟩]))

private theorem secondLRLRRLChecked : secondLRLRRL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def secondLRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (35/128:ℚ) (623557173614,631695377803)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7512311526279,7522359528515), powerIntervalFromScaled (45197464667/51394944000:ℚ) (7595816565228,7605583372749)⟩,⟨powerIntervalFromScaled (72872684891514921/250000000000000000:ℚ) (1634085909608,1638511211222), powerIntervalFromScaled (153070464230411417/500000000000000000:ℚ) (1756183680997,1760750205649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3923811276604,3941002144570), powerIntervalFromScaled (33427236763/51394944000:ℚ) (3982954743718,4000125075067)⟩,⟨powerIntervalFromScaled (163009142333564921/250000000000000000:ℚ) (5334278520056,5339285539015), powerIntervalFromScaled (332495476714161417/500000000000000000:ℚ) (5490736940095,5495653626031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5071997409100,5088112335844), powerIntervalFromScaled (6032502379/8223191040:ℚ) (5153214748766,5169203978088)⟩,⟨powerIntervalFromScaled (133782169758039921/250000000000000000:ℚ) (3990008547175,3995485395110), powerIntervalFromScaled (275086170089361417/500000000000000000:ℚ) (4155920018995,4161371489006)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/128:ℚ) (623557173614,631695377803), powerIntervalFromScaled (17/64:ℚ) (586051183643,593872011483)⟩ ![
    ⟨⟨powerIntervalFromScaled (45197464667/51394944000:ℚ) (7595816565228,7605583372749), powerIntervalFromScaled (267237269/302323200:ℚ) (7679813525762,7689293168983)⟩,⟨powerIntervalFromScaled (287525027042233493/1000000000000000000:ℚ) (1601521476803,1605906850092), powerIntervalFromScaled (302019937548962533/1000000000000000000:ℚ) (1721554904480,1726082704900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/51394944000:ℚ) (3982954743718,4000125075067), powerIntervalFromScaled (5610017971/8565824000:ℚ) (4042569789207,4059715268696)⟩,⟨powerIntervalFromScaled (650482817070933493/1000000000000000000:ℚ) (5315610118234,5320627462238), powerIntervalFromScaled (663306119699962533/1000000000000000000:ℚ) (5470306477773,5475235341183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6032502379/8223191040:ℚ) (5153214748766,5169203978088), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5235119755559,5250976175175)⟩,⟨powerIntervalFromScaled (531356726423033493/1000000000000000000:ℚ) (3948748808426,3954230384815), powerIntervalFromScaled (546280119195162533/1000000000000000000:ℚ) (4112787192644,4118246227627)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (586051183643,593872011483), powerIntervalFromScaled (33/128:ℚ) (549781973999,557285132091)⟩ ![
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7679813525762,7689293168983), powerIntervalFromScaled (15221068931/17131648000:ℚ) (7764302761935,7773489241981)⟩,⟨powerIntervalFromScaled (283370722938973573/1000000000000000000:ℚ) (1567633873844,1571976645147), powerIntervalFromScaled (297710283997906769/1000000000000000000:ℚ) (1685577362757,1690063827598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/8565824000:ℚ) (4042569789207,4059715268696), powerIntervalFromScaled (33892978889/51394944000:ℚ) (4102656871638,4119773147358)⟩,⟨powerIntervalFromScaled (648742332401273573/1000000000000000000:ℚ) (5294722965898,5299751746110), powerIntervalFromScaled (661434657653406769/1000000000000000000:ℚ) (5447641487418,5452583726954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5235119755559,5250976175175), powerIntervalFromScaled (153043347601/205579776000:ℚ) (5317713139257,5333429579346)⟩,⟨powerIntervalFromScaled (527376689202473573/1000000000000000000:ℚ) (3905361781893,3910847636201), powerIntervalFromScaled (542179661018206769/1000000000000000000:ℚ) (4067502540217,4072968790841)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/128:ℚ) (549781973999,557285132091), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (15221068931/17131648000:ℚ) (7764302761935,7773489241981), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7849284626241,7858171915061)⟩,⟨powerIntervalFromScaled (279028321433130021/1000000000000000000:ℚ) (1532460418510,1536757812739), powerIntervalFromScaled (293212514165234721/1000000000000000000:ℚ) (1648289308686,1652731720591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/51394944000:ℚ) (4102656871638,4119773147358), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422)⟩,⟨powerIntervalFromScaled (646815599897030021/1000000000000000000:ℚ) (5271631360935,5276672641227), powerIntervalFromScaled (659377103194934721/1000000000000000000:ℚ) (5422757485715,5427714248906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153043347601/205579776000:ℚ) (5317713139257,5333429579346), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5400995605173,5416564838687)⟩,⟨powerIntervalFromScaled (523189029070530021/1000000000000000000:ℚ) (3859877107446,3865366673772), powerIntervalFromScaled (537871476433034721/1000000000000000000:ℚ) (4020096719328,4025569717143)⟩⟩]))

private theorem secondLRLRRRChecked : secondLRLRRR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split secondLRLRRL secondLRLRRR

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondLRLRRLChecked secondLRLRRRChecked

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (31/128:ℚ) (480933123849,487801546134)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7849284626241,7858171915061), powerIntervalFromScaled (46128948919/51394944000:ℚ) (7934759469632,7943341510113)⟩,⟨powerIntervalFromScaled (68624582624323941/250000000000000000:ℚ) (1496040414699,1500289551473), powerIntervalFromScaled (288527189932572119/1000000000000000000:ℚ) (1609730947099,1614126478814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422), powerIntervalFromScaled (2290581401/3426329600:ℚ) (4224248968025,4241293634758)⟩,⟨powerIntervalFromScaled (161175779508198941/250000000000000000:ℚ) (5246350666821,5251405459109), powerIntervalFromScaled (657134007870972119/1000000000000000000:ℚ) (5395671064411,5400643443018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5400995605173,5416564838687), powerIntervalFromScaled (155274135727/205579776000:ℚ) (5484967854212,5500382597190)⟩,⟨powerIntervalFromScaled (129698555447398941/250000000000000000:ℚ) (3812325967221,3817818558540), powerIntervalFromScaled (533356092039372119/1000000000000000000:ℚ) (3970601928720,3976081080431)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/128:ℚ) (480933123849,487801546134), powerIntervalFromScaled (15/64:ℚ) (448342748690,454894867936)⟩ ![
    ⟨⟨powerIntervalFromScaled (46128948919/51394944000:ℚ) (7934759469632,7943341510113), powerIntervalFromScaled (7726969997/8565824000:ℚ) (8020727641530,8028998347606)⟩,⟨powerIntervalFromScaled (134890636341707477/500000000000000000:ℚ) (1458415221334,1462613111269), powerIntervalFromScaled (28365488960977739/100000000000000000:ℚ) (1569944500280,1574290210921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/3426329600:ℚ) (4224248968025,4241293634758), powerIntervalFromScaled (1017399767/1511616000:ℚ) (4285754885651,4302757074767)⟩,⟨powerIntervalFromScaled (321202699983657477/500000000000000000:ℚ) (5218897319939,5223966579553), powerIntervalFromScaled (65470593977047739/100000000000000000:ℚ) (5366399898449,5371388923862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155274135727/205579776000:ℚ) (5484967854212,5500382597190), powerIntervalFromScaled (15638952979/20557977600:ℚ) (5569630582931,5584883494806)⟩,⟨powerIntervalFromScaled (257096378981707477/500000000000000000:ℚ) (3762741111780,3768235914239), powerIntervalFromScaled (52863405115177739/100000000000000000:ℚ) (3919051934207,3924536516004)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (448342748690,454894867936), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (7726969997/8565824000:ℚ) (8020727641530,8028998347606), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8194145360994,8201775024788)⟩,⟨powerIntervalFromScaled (8006701817466413/31250000000000000:ℚ) (1351925491080,1355970342746), powerIntervalFromScaled (281997946943070989/1000000000000000000:ℚ) (1556486835663,1560815355204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/1511616000:ℚ) (4285754885651,4302757074767), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4410188699255,4427092407267)⟩,⟨powerIntervalFromScaled (9901292498609769/15625000000000000:ℚ) (5115098018448,5120220020818), powerIntervalFromScaled (655495222530970989/1000000000000000000:ℚ) (5375909382664,5380893026000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15638952979/20557977600:ℚ) (5569630582931,5584883494806), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5741030244244,5755937247290)⟩,⟨powerIntervalFromScaled (15649944872147663/31250000000000000:ℚ) (3619590215688,3625085881909), powerIntervalFromScaled (527107652802970989/1000000000000000000:ℚ) (3902434502984,3907920620097)⟩⟩])

private theorem secondLRRLLLChecked : secondLRRLLL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) false)=true :=
  by decide +kernel

private def secondLRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (13/64:ℚ) (330075758244,335379100679)⟩ ![
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8194145360994,8201775024788), powerIntervalFromScaled (23646652117/25697472000:ℚ) (8369540550000,8376504482515)⟩,⟨powerIntervalFromScaled (245752262293931291/1000000000000000000:ℚ) (1271587141157,1275508283997), powerIntervalFromScaled (67763287679795591/250000000000000000:ℚ) (1468530073805,1472741881610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4410188699255,4427092407267), powerIntervalFromScaled (3552307633/5139494400:ℚ) (4536521439960,4553308394955)⟩,⟨powerIntervalFromScaled (628071871049931291/1000000000000000000:ℚ) (5048682378019,5053836482636), powerIntervalFromScaled (162362204223270591/250000000000000000:ℚ) (5303198154202,5308222308844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5741030244244,5755937247290), powerIntervalFromScaled (80425553021/102789888000:ℚ) (5915200076783,5929731136946)⟩,⟨powerIntervalFromScaled (490429596850831291/1000000000000000000:ℚ) (3510003125104,3515493756980), powerIntervalFromScaled (129091165598545591/250000000000000000:ℚ) (3786119464647,3791613345352)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (330075758244,335379100679), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (23646652117/25697472000:ℚ) (8369540550000,8376504482515), powerIntervalFromScaled (397992053/428291200:ℚ) (8546915950362,8553189234848)⟩,⟨powerIntervalFromScaled (234550710710729849/1000000000000000000:ℚ) (1187334964669,1191118204439), powerIntervalFromScaled (10374932666512621/40000000000000000:ℚ) (1376489338841,1380570569868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/5139494400:ℚ) (4536521439960,4553308394955), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4664756619698,4681408267320)⟩,⟨powerIntervalFromScaled (621728807463529849/1000000000000000000:ℚ) (4973934332393,4979123006471), powerIntervalFromScaled (25707009106672621/40000000000000000:ℚ) (5222118860839,5227186433908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80425553021/102789888000:ℚ) (5915200076783,5929731136946), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6092145502241,6106270143272)⟩,⟨powerIntervalFromScaled (479242619868329849/1000000000000000000:ℚ) (3392981243356,3398460854369), powerIntervalFromScaled (20192294559380621/40000000000000000:ℚ) (3662250672234,3667746950330)⟩⟩])

private theorem secondLRRLLRChecked : secondLRRLLR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) true)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split secondLRRLLL secondLRRLLR

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRRLLLChecked secondLRRLLRChecked

private def secondLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8546915950362,8553189234848), powerIntervalFromScaled (12172632653/12848736000:ℚ) (8907618237207,8912434572712)⟩,⟨powerIntervalFromScaled (51138623137063359/250000000000000000:ℚ) (971058027516,974444622713), powerIntervalFromScaled (50353538339683381/200000000000000000:ℚ) (1317587117666,1321579992526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4664756619698,4681408267320), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4926948148043,4943272401763)⟩,⟨powerIntervalFromScaled (150367677410788359/250000000000000000:ℚ) (4737610042601,4742896861231), powerIntervalFromScaled (127996724952963381/200000000000000000:ℚ) (5190011587850,5195095836957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6092145502241,6106270143272), powerIntervalFromScaled (492774913/604646400:ℚ) (6454384498864,6467603126815)⟩,⟨powerIntervalFromScaled (112259409284488359/250000000000000000:ℚ) (3083437897548,3088858720675), powerIntervalFromScaled (99448947302103381/200000000000000000:ℚ) (3581911794380,3587406296176)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (188267283255,191794723665), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (12172632653/12848736000:ℚ) (8907618237207,8912434572712), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9276273700995,9279530728813)⟩,⟨powerIntervalFromScaled (35621685585144323/200000000000000000:ℚ) (792306359606,795311068409), powerIntervalFromScaled (55939609403477397/250000000000000000:ℚ) (1107928013403,1111573101290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4926948148043,4943272401763), powerIntervalFromScaled (157715779/214145600:ℚ) (5196790608883,5212709929521)⟩,⟨powerIntervalFromScaled (116958101570984323/200000000000000000:ℚ) (4545804885354,4551158462259), powerIntervalFromScaled (155456361632577397/250000000000000000:ℚ) (4975070473737,4980258634854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (492774913/604646400:ℚ) (6454384498864,6467603126815), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6827789350739,6839974866311)⟩,⟨powerIntervalFromScaled (84412802835184323/200000000000000000:ℚ) (2815137451590,2820469889586), powerIntervalFromScaled (117270452862052397/250000000000000000:ℚ) (3287798631102,3293263198757)⟩⟩])

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9276273700995,9279530728813), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (15579523780468081/500000000000000000:ℚ) (61142993448,61610047725), powerIntervalFromScaled (100031314950362769/500000000000000000:ℚ) (939885351964,943209176044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5196790608883,5212709929521), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (304005469555962769/500000000000000000:ℚ) (4813504063553,4818761240311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6827789350739,6839974866311), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (222455532463162769/500000000000000000:ℚ) (3041888261145,3047297758295)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (762740155741/2500000000000:ℚ) (1747382810216,1751939590672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192)⟩,⟨powerIntervalFromScaled (278968676101/1250000000000:ℚ) (1103685050515,1107322522193), powerIntervalFromScaled (137806972607726059/250000000000000000:ℚ) (4167642176696,4173091475015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12182438796832,12193734828117)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15253529223600,15283795990232)⟩,⟨powerIntervalFromScaled (208018606745010653/1000000000000000000:ℚ) (995319157306,998753567626), powerIntervalFromScaled (342642389381934721/1000000000000000000:ℚ) (2072319077507,2077194257174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9791983314710,9792945221668)⟩,⟨powerIntervalFromScaled (206442687474465279/1000000000000000000:ℚ) (984258401185,987671123413), powerIntervalFromScaled (318272730348789347/1000000000000000000:ℚ) (1859396169996,1864072136245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12182438796832,12193734828117), powerIntervalFromScaled (1172335571/1027898880:ℚ) (13232024637576,13249433701642)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (139206160522934721/1000000000000000000:ℚ) (551594810167,553986083266)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15253529223600,15283795990232), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16235705280057,16272687586657)⟩,⟨powerIntervalFromScaled (129032921914678549/500000000000000000:ℚ) (1366305059647,1370371287842), powerIntervalFromScaled (406001832421739759/1000000000000000000:ℚ) (2659122344361,2664386040724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9791983314710,9792945221668), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10572323930305,10575086722522)⟩,⟨powerIntervalFromScaled (163758253991760241/1000000000000000000:ℚ) (700300624048,703085971172), powerIntervalFromScaled (144044373529821451/500000000000000000:ℚ) (1606137681585,1610528774701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/1027898880:ℚ) (13232024637576,13249433701642), powerIntervalFromScaled (894817157/755808000:ℚ) (14327737049484,14351947290066)⟩,⟨powerIntervalFromScaled (27957692613478549/500000000000000000:ℚ) (144383597004,145299989728), powerIntervalFromScaled (213927802762639759/1000000000000000000:ℚ) (1037143142887,1040657916967)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16235705280057,16272687586657), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16739000924282,16779534435670)⟩,⟨powerIntervalFromScaled (165167087844662803/500000000000000000:ℚ) (1963858005328,1968636017223), powerIntervalFromScaled (412028881118027763/1000000000000000000:ℚ) (2717330868044,2722621768898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10572323930305,10575086722522), powerIntervalFromScaled (13421754811/12848736000:ℚ) (10973903738955,10978692856232)⟩,⟨powerIntervalFromScaled (168055276825772237/1000000000000000000:ℚ) (727469294401,730321199880), powerIntervalFromScaled (118001979642937197/500000000000000000:ℚ) (1198161055024,1201962502508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14327737049484,14351947290066), powerIntervalFromScaled (61962960739/51394944000:ℚ) (14892961176721,14920836621923)⟩,⟨powerIntervalFromScaled (69768676316012803/500000000000000000:ℚ) (553524328053,555921067809), powerIntervalFromScaled (226159099743327763/1000000000000000000:ℚ) (1125439307115,1129115572049)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16739000924282,16779534435670), powerIntervalFromScaled (331943657/256974720:ℚ) (17250455293823,17294670877703)⟩,⟨powerIntervalFromScaled (176178442422290123/500000000000000000:ℚ) (2159228542071,2164175436851), powerIntervalFromScaled (437715258492235819/1000000000000000000:ℚ) (2969867533332,2975255383791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13421754811/12848736000:ℚ) (10973903738955,10978692856232), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11383434706101,11390361688030)⟩,⟨powerIntervalFromScaled (152715660475064181/1000000000000000000:ℚ) (632019275168,634630235537), powerIntervalFromScaled (112076416844059877/500000000000000000:ℚ) (1110798853732,1114449081050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/51394944000:ℚ) (14892961176721,14920836621923), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15469800595433,15501521083520)⟩,⟨powerIntervalFromScaled (83876455044240123/500000000000000000:ℚ) (725546743974,728393990154), powerIntervalFromScaled (258400279073935819/1000000000000000000:ℚ) (1368907770893,1372977844000)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (29/64:ℚ) (1837835224880,1852441026827)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17250455293823,17294670877703), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17509246695595,17555352833640)⟩,⟨powerIntervalFromScaled (388457607228046037/1000000000000000000:ℚ) (2491995267495,2497170127737), powerIntervalFromScaled (435588012986889741/1000000000000000000:ℚ) (2948682381518,2954063370860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11383434706101,11390361688030), powerIntervalFromScaled (27542122811/25697472000:ℚ) (11591187447252,11599225702146)⟩,⟨powerIntervalFromScaled (160024700162510259/1000000000000000000:ℚ) (676964516946,679691437430), powerIntervalFromScaled (198244451544153963/1000000000000000000:ℚ) (927360253783,930658423846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15469800595433,15501521083520), powerIntervalFromScaled (127272103667/102789888000:ℚ) (15762584484096,15796295724017)⟩,⟨powerIntervalFromScaled (210392137389046037/1000000000000000000:ℚ) (1012052361325,1015519233523), powerIntervalFromScaled (259682302024589741/1000000000000000000:ℚ) (1378899641614,1382984406828)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1837835224880,1852441026827), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17509246695595,17555352833640), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17770083389775,17818113328072)⟩,⟨powerIntervalFromScaled (398694184115503277/1000000000000000000:ℚ) (2589088502088,2594316940799), powerIntervalFromScaled (5585881154158841/12500000000000000:ℚ) (3061594891281,3067009865199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27542122811/25697472000:ℚ) (11591187447252,11599225702146), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11800934632712,11810112658780)⟩,⟨powerIntervalFromScaled (1924119682456159/12500000000000000:ℚ) (639415462795,642045825657), powerIntervalFromScaled (193111740718796723/1000000000000000000:ℚ) (892293211188,895518199306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127272103667/102789888000:ℚ) (15762584484096,15796295724017), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16058282277645,16094030173999)⟩,⟨powerIntervalFromScaled (224027962965603277/1000000000000000000:ℚ) (1109889653063,1113538253916), powerIntervalFromScaled (3430777211567591/12500000000000000:ℚ) (1495750876321,1499999624182)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (31/64:ℚ) (2119770678262,2135192637595)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17770083389775,17818113328072), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18032967223099,18082954382186)⟩,⟨powerIntervalFromScaled (81706960085709889/200000000000000000:ℚ) (2683536383032,2688811718954), powerIntervalFromScaled (228879917439762207/500000000000000000:ℚ) (3171850086343,3177292241107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11800934632712,11810112658780), powerIntervalFromScaled (9335954979/8565824000:ℚ) (12012678446697,12023024943879)⟩,⟨powerIntervalFromScaled (74116554475587793/500000000000000000:ℚ) (604947407411,607486233129), powerIntervalFromScaled (37676015055550111/200000000000000000:ℚ) (860351252456,863507787697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16058282277645,16094030173999), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16356897283344,16394728051400)⟩,⟨powerIntervalFromScaled (47470937843109889/200000000000000000:ℚ) (1208251531279,1212069817552), powerIntervalFromScaled (144468600900462207/500000000000000000:ℚ) (1613093526291,1617493200788)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2119770678262,2135192637595), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18032967223099,18082954382186), powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183)⟩,⟨powerIntervalFromScaled (16719083011297313/40000000000000000:ℚ) (2775171131921,2780487220186), powerIntervalFromScaled (234126690450686261/500000000000000000:ℚ) (3279269646782,3284732776504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9335954979/8565824000:ℚ) (12012678446697,12023024943879), powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245)⟩,⟨powerIntervalFromScaled (71468963496213739/500000000000000000:ℚ) (573459964368,575912602007), powerIntervalFromScaled (7362072094310687/40000000000000000:ℚ) (831460301097,834553395187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16356897283344,16394728051400), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225)⟩,⟨powerIntervalFromScaled (10014803252277313/40000000000000000:ℚ) (1306853074363,1310829428573), powerIntervalFromScaled (151552437552786261/500000000000000000:ℚ) (1730650278793,1735188350240)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (65/128:ℚ) (2345336962915,2361283945314)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18431135371470,18484121404645)⟩,⟨powerIntervalFromScaled (217910186946292767/500000000000000000:ℚ) (2950994096268,2956375845312), powerIntervalFromScaled (464872071399812221/1000000000000000000:ℚ) (3244531381573,3249988311532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245), powerIntervalFromScaled (18904781021/17131648000:ℚ) (12334042585131,12346196039533)⟩,⟨powerIntervalFromScaled (148920465111387779/1000000000000000000:ℚ) (609073994834,611623931277), powerIntervalFromScaled (85663761737007233/500000000000000000:ℚ) (748378957695,751281050860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16658432783552,16698392947225), powerIntervalFromScaled (617298743/483717120:ℚ) (16810296738124,16851339141977)⟩,⟨powerIntervalFromScaled (135936824563042767/500000000000000000:ℚ) (1475067084390,1479287831560), powerIntervalFromScaled (301593845133012221/1000000000000000000:ℚ) (1717987027140,1722510778914)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2345336962915,2361283945314), powerIntervalFromScaled (33/64:ℚ) (2423230279069,2439334439408)⟩ ![
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18431135371470,18484121404645), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18564883638842,18618886194421)⟩,⟨powerIntervalFromScaled (27521389484337453/62500000000000000:ℚ) (2996096219814,3001492252308), powerIntervalFromScaled (93943463094227673/200000000000000000:ℚ) (3294346164405,3299811813511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18904781021/17131648000:ℚ) (12334042585131,12346196039533), powerIntervalFromScaled (28473607063/25697472000:ℚ) (12442164617988,12454934957804)⟩,⟨powerIntervalFromScaled (29335561638112327/200000000000000000:ℚ) (595643217881,598156837261), powerIntervalFromScaled (10585440430281297/62500000000000000:ℚ) (735828767351,738700843848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (617298743/483717120:ℚ) (16810296738124,16851339141977), powerIntervalFromScaled (131733679919/102789888000:ℚ) (16962892036126,17005028425975)⟩,⟨powerIntervalFromScaled (17391148025924953/62500000000000000:ℚ) (1526250464308,1530539722548), powerIntervalFromScaled (61666307725307673/200000000000000000:ℚ) (1774680895484,1779267685513)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2423230279069,2439334439408), powerIntervalFromScaled (67/128:ℚ) (2502480734565,2518732780463)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18564883638842,18618886194421), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18699145059735,18754172622357)⟩,⟨powerIntervalFromScaled (444763386964167953/1000000000000000000:ℚ) (3040404661801,3045813738934), powerIntervalFromScaled (474462006895367939/1000000000000000000:ℚ) (3343361514160,3348834644528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28473607063/25697472000:ℚ) (12442164617988,12454934957804), powerIntervalFromScaled (57180085189/51394944000:ℚ) (12550787422809,12564181972456)⟩,⟨powerIntervalFromScaled (144537058094732061/1000000000000000000:ℚ) (582912345714,585391122186), powerIntervalFromScaled (167508515121232047/1000000000000000000:ℚ) (723993986103,726837463613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (16962892036126,17005028425975), powerIntervalFromScaled (264582753901/205579776000:ℚ) (17116219081025,17159461240711)⟩,⟨powerIntervalFromScaled (284564226692567953/1000000000000000000:ℚ) (1577345837198,1581700928866), powerIntervalFromScaled (314990868730767939/1000000000000000000:ℚ) (1831289909118,1835936941761)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2502480734565,2518732780463), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18699145059735,18754172622357), powerIntervalFromScaled (1017399767/755808000:ℚ) (18833919859885,18889980935576)⟩,⟨powerIntervalFromScaled (449083564737577249/1000000000000000000:ℚ) (3083901345930,3089322290652), powerIntervalFromScaled (95821168720287903/200000000000000000:ℚ) (3391558349817,3397037790158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57180085189/51394944000:ℚ) (12550787422809,12564181972456), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12659911265333,12673937373860)⟩,⟨powerIntervalFromScaled (28499702514032097/200000000000000000:ℚ) (570871268804,573316707352), powerIntervalFromScaled (165752198955022751/1000000000000000000:ℚ) (712866596816,715682920758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264582753901/205579776000:ℚ) (17116219081025,17159461240711), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17270278274805,17314638026071)⟩,⟨powerIntervalFromScaled (290790966866577249/1000000000000000000:ℚ) (1628324524069,1632742832645), powerIntervalFromScaled (64314310530187903/200000000000000000:ℚ) (1887785138174,1892489684536)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (69/128:ℚ) (2665064468265,2681583519828)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18833919859885,18889980935576), powerIntervalFromScaled (23138685073/17131648000:ℚ) (18969208264365,19026311380486)⟩,⟨powerIntervalFromScaled (113325623510254067/250000000000000000:ℚ) (3126568669919,3132000365722), powerIntervalFromScaled (241824263838998657/500000000000000000:ℚ) (3438918059188,3444402703618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12659911265333,12673937373860), powerIntervalFromScaled (11529165463/10278988800:ℚ) (12769536410360,12784201451375)⟩,⟨powerIntervalFromScaled (70281232616551343/500000000000000000:ℚ) (559510233906,561923868844), powerIntervalFromScaled (41024591353545933/250000000000000000:ℚ) (702438974446,705229616553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17270278274805,17314638026071), powerIntervalFromScaled (266813542027/205579776000:ℚ) (17425070017978,17470559220348)⟩,⟨powerIntervalFromScaled (74234583883254067/250000000000000000:ℚ) (1679158717864,1683637688194), powerIntervalFromScaled (164036655832098657/500000000000000000:ℚ) (1944138473439,1948897871491)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2665064468265,2681583519828), powerIntervalFromScaled (35/64:ℚ) (2748403358592,2765041092178)⟩ ![
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (18969208264365,19026311380486), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19105010497591,19163164202780)⟩,⟨powerIntervalFromScaled (228709953756339559/500000000000000000:ℚ) (3168389496635,3173830886326), powerIntervalFromScaled (97617953051244843/200000000000000000:ℚ) (3485422490283,3490911297107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11529165463/10278988800:ℚ) (12769536410360,12784201451375), powerIntervalFromScaled (28939349189/25697472000:ℚ) (12879663121757,12894974493349)⟩,⟨powerIntervalFromScaled (27745841137375157/200000000000000000:ℚ) (548819867221,551203260702), powerIntervalFromScaled (81273638943910441/500000000000000000:ℚ) (692703904604,695470361497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (266813542027/205579776000:ℚ) (17425070017978,17470559220348), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17580594709595,17627225260259)⟩,⟨powerIntervalFromScaled (151503041436989559/500000000000000000:ℚ) (1729821438809,1734358577246), powerIntervalFromScaled (66899174200824843/200000000000000000:ℚ) (2000322586608,2005134241215)⟩⟩])

private theorem secondRRLLLRLChecked : secondRRLLLRL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2748403358592,2765041092178), powerIntervalFromScaled (71/128:ℚ) (2833110614450,2849856861385)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19105010497591,19163164202780), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19241326783324,19300539647447)⟩,⟨powerIntervalFromScaled (92287108271514987/200000000000000000:ℚ) (3209347145767,3214797230216), powerIntervalFromScaled (15388414574988711/31250000000000000:ℚ) (3531053943200,3536545933679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28939349189/25697472000:ℚ) (12879663121757,12894974493349), powerIntervalFromScaled (19370523147/17131648000:ℚ) (12990291662466,13006256787134)⟩,⟨powerIntervalFromScaled (2140609681744707/15625000000000000:ℚ) (538791197596,541145938141), powerIntervalFromScaled (32219839245165013/200000000000000000:ℚ) (683654601829,686398393605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17580594709595,17627225260259), powerIntervalFromScaled (269044330153/205579776000:ℚ) (17736852747261,17784636580949)⟩,⟨powerIntervalFromScaled (61798792511594987/200000000000000000:ℚ) (1780286493596,1784879368035), powerIntervalFromScaled (10651217492182461/31250000000000000:ℚ) (2056310893791,2061172276656)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2833110614450,2849856861385), powerIntervalFromScaled (143/256:ℚ) (2875978230789,2892774854419)⟩ ![
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19241326783324,19300539647447), powerIntervalFromScaled (139996465753/102789888000:ℚ) (19309677765629,19369423429536)⟩,⟨powerIntervalFromScaled (470227350774423789/1000000000000000000:ℚ) (3299604015667,3305070519140), powerIntervalFromScaled (9795305841453759/20000000000000000:ℚ) (3503018794381,3508508933905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19370523147/17131648000:ℚ) (12990291662466,13006256787134), powerIntervalFromScaled (23291201989/20557977600:ℚ) (13045794200729,13062088992980)⟩,⟨powerIntervalFromScaled (2819363031658241/20000000000000000:ℚ) (561884819260,564305129832), powerIntervalFromScaled (154876161311376211/1000000000000000000:ℚ) (645201909993,647847363138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269044330153/205579776000:ℚ) (17736852747261,17784636580949), powerIntervalFromScaled (539204054369/411159552000:ℚ) (17815256894720,17863621857145)⟩,⟨powerIntervalFromScaled (319779947168123789/1000000000000000000:ℚ) (1872349907102,1877038994066), powerIntervalFromScaled (6783702696671759/20000000000000000:ℚ) (2041665588378,2046514185976)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (143/256:ℚ) (2875978230789,2892774854419), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (139996465753/102789888000:ℚ) (19309677765629,19369423429536), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19378157344677,19438437958769)⟩,⟨powerIntervalFromScaled (29511514592584957/62500000000000000:ℚ) (3319801961712,3325271631060), powerIntervalFromScaled (491832606769055259/1000000000000000000:ℚ) (3524768609862,3530260214362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23291201989/20557977600:ℚ) (13045794200729,13062088992980), powerIntervalFromScaled (429003239/377904000:ℚ) (13101422294507,13118048619086)⟩,⟨powerIntervalFromScaled (140206327199244741/1000000000000000000:ℚ) (557428317595,559836087264), powerIntervalFromScaled (9637757688040043/62500000000000000:ℚ) (641092051256,643726794472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (539204054369/411159552000:ℚ) (17815256894720,17863621857145), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17893844527141,17942793616012)⟩,⟨powerIntervalFromScaled (20171384149403707/62500000000000000:ℚ) (1897892005974,1902606572752), powerIntervalFromScaled (342268172493355259/1000000000000000000:ℚ) (2068994072716,2073866401947)⟩⟩]))

private theorem secondRRLLLRRChecked : secondRRLLLRR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split secondRRLLLRL secondRRLLLRR

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLLRLChecked secondRRLLLRRChecked

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (145/256:ℚ) (2962743124949,2979632609782)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19378157344677,19438437958769), powerIntervalFromScaled (140462207879/102789888000:ℚ) (19446765548255,19507583265574)⟩,⟨powerIntervalFromScaled (237057772347596821/500000000000000000:ℚ) (3339774541796,3345247161260), powerIntervalFromScaled (246937153589907383/500000000000000000:ℚ) (3546291110660,3551783967572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13101422294507,13118048619086), powerIntervalFromScaled (38973917357/34263296000:ℚ) (13157175976411,13174135701092)⟩,⟨powerIntervalFromScaled (69735224634192617/500000000000000000:ℚ) (553134377056,555530012827), powerIntervalFromScaled (76778980160903179/500000000000000000:ℚ) (637148356444,639772785663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17893844527141,17942793616012), powerIntervalFromScaled (108286968499/82231910400:ℚ) (17972615693823,18022151911509)⟩,⟨powerIntervalFromScaled (162842131470796821/500000000000000000:ℚ) (1923370120608,1928109591575), powerIntervalFromScaled (172665585886657383/500000000000000000:ℚ) (2096259625252,2101155093938)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (145/256:ℚ) (2962743124949,2979632609782), powerIntervalFromScaled (73/128:ℚ) (3006641070591,3023572987447)⟩ ![
    ⟨⟨powerIntervalFromScaled (140462207879/102789888000:ℚ) (19446765548255,19507583265574), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19515502404113,19576859380332)⟩,⟨powerIntervalFromScaled (476021252604089257/1000000000000000000:ℚ) (3359519822777,3364995183468), powerIntervalFromScaled (495890358575826219/1000000000000000000:ℚ) (3567584262169,3573078166230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38973917357/34263296000:ℚ) (13157175976411,13174135701092), powerIntervalFromScaled (58577311567/51394944000:ℚ) (13213055278993,13230350274577)⟩,⟨powerIntervalFromScaled (138760551999673781/1000000000000000000:ℚ) (549002104052,551386015649), powerIntervalFromScaled (152937704580310743/1000000000000000000:ℚ) (633370099565,635984613191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108286968499/82231910400:ℚ) (17972615693823,18022151911509), powerIntervalFromScaled (271275118279/205579776000:ℚ) (18051570443974,18101696797497)⟩,⟨powerIntervalFromScaled (328606267160889257/1000000000000000000:ℚ) (1948781247037,1953545054329), powerIntervalFromScaled (348374100292326219/1000000000000000000:ℚ) (2123459178529,2128377202666)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (3006641070591,3023572987447), powerIntervalFromScaled (147/256:ℚ) (3050883123857,3067854772254)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19515502404113,19576859380332), powerIntervalFromScaled (9395196667/6852659200:ℚ) (19584367939958,19646266333384)⟩,⟨powerIntervalFromScaled (238950662799494337/500000000000000000:ℚ) (3379035898263,3384513798081), powerIntervalFromScaled (497880726448923521/1000000000000000000:ℚ) (3588646056484,3594140809648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58577311567/51394944000:ℚ) (13213055278993,13230350274577), powerIntervalFromScaled (117387494197/102789888000:ℚ) (13269060234751,13286692375061)⟩,⟨powerIntervalFromScaled (138076669383376479/1000000000000000000:ℚ) (545030635650,547403235431), powerIntervalFromScaled (76171693456505663/500000000000000000:ℚ) (629756585552,632361584374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (18051570443974,18101696797497), powerIntervalFromScaled (31980331213/24185856000:ℚ) (18130708826717,18181428327744)⟩,⟨powerIntervalFromScaled (165754064792544337/500000000000000000:ℚ) (1974122422077,1978910005572), powerIntervalFromScaled (351396925884923521/1000000000000000000:ℚ) (2150589704980,2155529708720)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (147/256:ℚ) (3050883123857,3067854772254), powerIntervalFromScaled (37/64:ℚ) (3095469613747,3112478267293)⟩ ![
    ⟨⟨powerIntervalFromScaled (9395196667/6852659200:ℚ) (19584367939958,19646266333384), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19653362183457,19715804155025)⟩,⟨powerIntervalFromScaled (479755732271435683/1000000000000000000:ℚ) (3398320888420,3403801131970), powerIntervalFromScaled (499845376508269967/1000000000000000000:ℚ) (3609474512201,3614969923560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117387494197/102789888000:ℚ) (13269060234751,13286692375061), powerIntervalFromScaled (1960339421/1713164800:ℚ) (13325190876127,13343162038002)⟩,⟨powerIntervalFromScaled (137418835194030033/1000000000000000000:ℚ) (541219140236,543580843107), powerIntervalFromScaled (151775038249264317/1000000000000000000:ℚ) (626307150790,628903037896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31980331213/24185856000:ℚ) (18130708826717,18181428327744), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18210030891085,18261346555921)⟩,⟨powerIntervalFromScaled (334389820947335683/1000000000000000000:ℚ) (1999390722484,2004201529786), powerIntervalFromScaled (354399616597869967/1000000000000000000:ℚ) (2177648216111,2182609631740)⟩⟩]))

private theorem secondRRLLRLLChecked : secondRRLLRLL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3095469613747,3112478267293), powerIntervalFromScaled (149/256:ℚ) (3140400867343,3157443773870)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19653362183457,19715804155025), powerIntervalFromScaled (141393692131/102789888000:ℚ) (19722485162240,19785472875509)⟩,⟨powerIntervalFromScaled (48158444141015397/100000000000000000:ℚ) (3417372939774,3422855338286), powerIntervalFromScaled (501784274678264557/1000000000000000000:ℚ) (3630067674234,3635563559936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1960339421/1713164800:ℚ) (13325190876127,13343162038002), powerIntervalFromScaled (117853236323/102789888000:ℚ) (13381447235506,13399759298797)⟩,⟨powerIntervalFromScaled (136787082992935443/1000000000000000000:ℚ) (537566818163,539918041490), powerIntervalFromScaled (15123268932284603/100000000000000000:ℚ) (623021163649,625608344340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18210030891085,18261346555921), powerIntervalFromScaled (545896418747/411159552000:ℚ) (18289536686024,18341451535607)⟩,⟨powerIntervalFromScaled (33725131217295397/100000000000000000:ℚ) (2024583264121,2029416750536), powerIntervalFromScaled (357382140688064557/1000000000000000000:ℚ) (2204631761727,2209614029645)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (149/256:ℚ) (3140400867343,3157443773870), powerIntervalFromScaled (75/128:ℚ) (3185677209831,3202751591523)⟩ ![
    ⟨⟨powerIntervalFromScaled (141393692131/102789888000:ℚ) (19722485162240,19785472875509), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19791736903895,19855272525047)⟩,⟨powerIntervalFromScaled (483387421999542813/1000000000000000000:ℚ) (3436190225038,3441674596280), powerIntervalFromScaled (503697387095297233/1000000000000000000:ℚ) (3650423613634,3655919796797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117853236323/102789888000:ℚ) (13381447235506,13399759298797), powerIntervalFromScaled (59043053693/51394944000:ℚ) (13437829345218,13456484192784)⟩,⟨powerIntervalFromScaled (136181446131002767/1000000000000000000:ℚ) (534072902391,536414065920), powerIntervalFromScaled (150716370673857187/1000000000000000000:ℚ) (619898024991,622476906700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (545896418747/411159552000:ℚ) (18289536686024,18341451535607), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18369226260393,18421743320283)⟩,⟨powerIntervalFromScaled (340092574377942813/1000000000000000000:ℚ) (2049697201180,2054552829696), powerIntervalFromScaled (360344466618897233/1000000000000000000:ℚ) (2231537429169,2236539997870)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3185677209831,3202751591523), powerIntervalFromScaled (151/256:ℚ) (3231298964525,3248402018045)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19791736903895,19855272525047), powerIntervalFromScaled (141859434257/102789888000:ℚ) (19861117435971,19925203133806)⟩,⟨powerIntervalFromScaled (97032928643316679/200000000000000000:ℚ) (3454770942925,3460257111123), powerIntervalFromScaled (505584680105167961/1000000000000000000:ℚ) (3670540427403,3676036738037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59043053693/51394944000:ℚ) (13437829345218,13456484192784), powerIntervalFromScaled (39439659483/34263296000:ℚ) (13494337237536,13513336755240)⟩,⟨powerIntervalFromScaled (135601957751432039/1000000000000000000:ℚ) (530736659116,533068184884), powerIntervalFromScaled (30045222530223321/200000000000000000:ℚ) (616937168678,619508160883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18369226260393,18421743320283), powerIntervalFromScaled (548127206873/411159552000:ℚ) (18449099662964,18502221963340)⟩,⟨powerIntervalFromScaled (68582715773276679/200000000000000000:ℚ) (2074729725417,2079606966680), powerIntervalFromScaled (363286563058567961/1000000000000000000:ℚ) (2258362342604,2263384668647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (151/256:ℚ) (3231298964525,3248402018045), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (141859434257/102789888000:ℚ) (19861117435971,19925203133806), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19930626785979,19995264731911)⟩,⟨powerIntervalFromScaled (48691607442820681/100000000000000000:ℚ) (3473113317973,3478601113726), powerIntervalFromScaled (20297844810423211/40000000000000000:ℚ) (3690416238336,3695912513254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39439659483/34263296000:ℚ) (13494337237536,13513336755240), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13550970944679,13570317021384)⟩,⟨powerIntervalFromScaled (5401946031684789/40000000000000000:ℚ) (527557388393,529879700648), powerIntervalFromScaled (14976194541529319/100000000000000000:ℚ) (614138062063,616701576204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548127206873/411159552000:ℚ) (18449099662964,18502221963340), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18529156942423,18582887518073)⟩,⟨powerIntervalFromScaled (34571429712750681/100000000000000000:ℚ) (2099678065416,2104576397704), powerIntervalFromScaled (14648335955071211/40000000000000000:ℚ) (2285103662316,2290145210300)⟩⟩]))

private theorem secondRRLLRLRChecked : secondRRLLRLR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split secondRRLLRLL secondRRLLRLR

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLRLLChecked secondRRLLRLRChecked

private def secondRRLLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (153/256:ℚ) (3323579994575,3340731880288)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19930626785979,19995264731911), powerIntervalFromScaled (2790689733/2015488000:ℚ) (20000264981387,20065457349445)⟩,⟨powerIntervalFromScaled (3817513165544551/7812500000000000:ℚ) (3491215600387,3496704860579), powerIntervalFromScaled (509281674318209283/1000000000000000000:ℚ) (3710049194843,3715545277580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13550970944679,13570317021384), powerIntervalFromScaled (4751388823/4111595520:ℚ) (13607730498812,13627425026372)⟩,⟨powerIntervalFromScaled (134521557989090717/1000000000000000000:ℚ) (524534424743,526847949858), powerIntervalFromScaled (583296480235537/3906250000000000:ℚ) (611500206462,614056655858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18529156942423,18582887518073), powerIntervalFromScaled (550357994999/411159552000:ℚ) (18609398147371,18663740037685)⟩,⟨powerIntervalFromScaled (1361307425133213/3906250000000000:ℚ) (2124539485896,2129458395094), powerIntervalFromScaled (369109943142209283/1000000000000000000:ℚ) (2311758584036,2316818826574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (153/256:ℚ) (3323579994575,3340731880288), powerIntervalFromScaled (77/128:ℚ) (3370239907409,3387411903071)⟩ ![
    ⟨⟨powerIntervalFromScaled (2790689733/2015488000:ℚ) (20000264981387,20065457349445), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20070032049629,20135781016448)⟩,⟨powerIntervalFromScaled (490341445241286401/1000000000000000000:ℚ) (3509076065864,3514566633583), powerIntervalFromScaled (20443652369462873/40000000000000000:ℚ) (3729437470794,3734933211524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4751388823/4111595520:ℚ) (13607730498812,13627425026372), powerIntervalFromScaled (19836265273/17131648000:ℚ) (13664615932042,13684660805304)⟩,⟨powerIntervalFromScaled (5360828475113127/40000000000000000:ℚ) (521667137746,523972304139), powerIntervalFromScaled (148912003016213599/1000000000000000000:ℚ) (609023137626,611572937392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (550357994999/411159552000:ℚ) (18609398147371,18663740037685), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18689823326320,18744779575285)⟩,⟨powerIntervalFromScaled (351254761839686401/1000000000000000000:ℚ) (2149311287024,2154250266594), powerIntervalFromScaled (14879646604810873/40000000000000000:ℚ) (2338324338296,2343402755986)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3370239907409,3387411903071), powerIntervalFromScaled (155/256:ℚ) (3417246507449,3434435708888)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20070032049629,20135781016448), powerIntervalFromScaled (142790918509/102789888000:ℚ) (20139928018096,20206235762918)⟩,⟨powerIntervalFromScaled (61501915563413641/125000000000000000:ℚ) (3526693015449,3532184739901), powerIntervalFromScaled (512874992173194479/1000000000000000000:ℚ) (3748579265362,3754074520811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19836265273/17131648000:ℚ) (13664615932042,13684660805304), powerIntervalFromScaled (119250462701/102789888000:ℚ) (13721627276423,13742024393219)⟩,⟨powerIntervalFromScaled (133546144796705521/1000000000000000000:ℚ) (518954932625,521252170676), powerIntervalFromScaled (18565785906423859/125000000000000000:ℚ) (606706426186,609249993150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18689823326320,18744779575285), powerIntervalFromScaled (4420710265/3289276416:ℚ) (18770432527699,18826006183890)⟩,⟨powerIntervalFromScaled (44249306522051141/125000000000000000:ℚ) (2173990803761,2178949354714), powerIntervalFromScaled (374852034270394479/1000000000000000000:ℚ) (2364798189801,2369894271192)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (155/256:ℚ) (3417246507449,3434435708888), powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133)⟩ ![
    ⟨⟨powerIntervalFromScaled (142790918509/102789888000:ℚ) (20139928018096,20206235762918), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20209952914142,20276821618812)⟩,⟨powerIntervalFromScaled (493663293092198723/1000000000000000000:ℚ) (3544064775368,3549557511791), powerIntervalFromScaled (514632690482683719/1000000000000000000:ℚ) (3767472802877,3772967436237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119250462701/102789888000:ℚ) (13721627276423,13742024393219), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13778764563956,13799515825099)⟩,⟨powerIntervalFromScaled (133097888888616281/1000000000000000000:ℚ) (516397250813,518686992782), powerIntervalFromScaled (148166781075101277/1000000000000000000:ℚ) (604549678094,607087430714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4420710265/3289276416:ℚ) (18770432527699,18826006183890), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18851225799852,18907419916425)⟩,⟨powerIntervalFromScaled (356713744052498723/1000000000000000000:ℚ) (2198575405232,2203553036095), powerIntervalFromScaled (377692520243983719/1000000000000000000:ℚ) (2391177436825,2396290678393)⟩⟩]))

private theorem secondRRLLRRLChecked : secondRRLLRRL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133), powerIntervalFromScaled (157/256:ℚ) (3512301024593,3529515825578)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20209952914142,20276821618812), powerIntervalFromScaled (28651332127/20557977600:ℚ) (20280106765081,20347538614042)⟩,⟨powerIntervalFromScaled (247642660639797259/500000000000000000:ℚ) (3561189696893,3566683306470), powerIntervalFromScaled (4034096654010009/7812500000000000:ℚ) (3786116332667,3791610213510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13778764563956,13799515825099), powerIntervalFromScaled (39905401609/34263296000:ℚ) (13836027826585,13857135135865)⟩,⟨powerIntervalFromScaled (4146124253263089/31250000000000000:ℚ) (513993570506,516276250455), powerIntervalFromScaled (73916756869502741/500000000000000000:ℚ) (602552535041,605084893324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18851225799852,18907419916425), powerIntervalFromScaled (554819571251/411159552000:ℚ) (18932203191037,18989020825724)⟩,⟨powerIntervalFromScaled (179706304925297259/500000000000000000:ℚ) (2223062494119,2228058720906), powerIntervalFromScaled (5945509263773143/15625000000000000:ℚ) (2417459410631,2422589316740)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (157/256:ℚ) (3512301024593,3529515825578), powerIntervalFromScaled (79/128:ℚ) (3560349565092,3577572710393)⟩ ![
    ⟨⟨powerIntervalFromScaled (28651332127/20557977600:ℚ) (20280106765081,20347538614042), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20350389598189,20418386778480)⟩,⟨powerIntervalFromScaled (496881379529791783/1000000000000000000:ℚ) (3578066156193,3583560505966), powerIntervalFromScaled (518070003605671983/1000000000000000000:ℚ) (3804508128928,3810001133124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39905401609/34263296000:ℚ) (13836027826585,13857135135865), powerIntervalFromScaled (11994907589/10278988800:ℚ) (13893417096202,13914882360381)⟩,⟨powerIntervalFromScaled (132280438204228017/1000000000000000000:ℚ) (511743407201,514019460913), powerIntervalFromScaled (147526514319808217/1000000000000000000:ℚ) (600714674862,603242060281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (554819571251/411159552000:ℚ) (18932203191037,18989020825724), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19013364749428,19070808964529)⟩,⟨powerIntervalFromScaled (362091022125391783/1000000000000000000:ℚ) (2247449506073,2252463852250), powerIntervalFromScaled (383312222210571983/1000000000000000000:ℚ) (2443641474904,2448787557777)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3560349565092,3577572710393), powerIntervalFromScaled (159/256:ℚ) (3608746039629,3625974526168)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20350389598189,20418386778480), powerIntervalFromScaled (47907467587/34263296000:ℚ) (20420801440705,20489366141958)⟩,⟨powerIntervalFromScaled (62306429809682601/125000000000000000:ℚ) (3594692554196,3600187516980), powerIntervalFromScaled (129937388522485063/250000000000000000:ℚ) (3822646490583,3828138500209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11994907589/10278988800:ℚ) (13893417096202,13914882360381), powerIntervalFromScaled (120181946953/102789888000:ℚ) (13950932404643,13972757533451)⟩,⟨powerIntervalFromScaled (32977826690189937/250000000000000000:ℚ) (509646314218,511916179114), powerIntervalFromScaled (18405726465154899/125000000000000000:ℚ) (599035811926,601558647338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19013364749428,19070808964529), powerIntervalFromScaled (557050359377/411159552000:ℚ) (19094710523115,19152784385489)⟩,⟨powerIntervalFromScaled (45593619200170101/125000000000000000:ℚ) (2271733909144,2276765905596), powerIntervalFromScaled (96522844610760063/250000000000000000:ℚ) (2469721025207,2474882804888)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (159/256:ℚ) (3608746039629,3625974526168), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (47907467587/34263296000:ℚ) (20420801440705,20489366141958), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20491342319827,20560476734264)⟩,⟨powerIntervalFromScaled (124998867232401073/250000000000000000:ℚ) (3611067316458,3616562770752), powerIntervalFromScaled (521402991283477299/1000000000000000000:ℚ) (3840529741148,3846020644403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120181946953/102789888000:ℚ) (13950932404643,13972757533451), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14008573783691,14030760689824)⟩,⟨powerIntervalFromScaled (131568613160522701/1000000000000000000:ℚ) (507701883195,509965998260), powerIntervalFromScaled (36747858669148927/250000000000000000:ℚ) (597515697511,600034407076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (557050359377/411159552000:ℚ) (19094710523115,19152784385489), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19176240560103,19234947141166)⟩,⟨powerIntervalFromScaled (91846594292651073/250000000000000000:ℚ) (2295913203236,2300962388230), powerIntervalFromScaled (388850031973677299/1000000000000000000:ℚ) (2495695488461,2500872492782)⟩⟩]))

private theorem secondRRLLRRRChecked : secondRRLLRRR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split secondRRLLRRL secondRRLLRRR

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLLRRLChecked secondRRLLRRRChecked

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (161/256:ℚ) (3706584019003,3723814081167)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20491342319827,20560476734264), powerIntervalFromScaled (144188144887/102789888000:ℚ) (20562012262716,20631718585145)⟩,⟨powerIntervalFromScaled (501513441863578577/1000000000000000000:ℚ) (3627188893031,3632684722932), powerIntervalFromScaled (32689392718064149/62500000000000000:ℚ) (3858156228609,3863645919726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14008573783691,14030760689824), powerIntervalFromScaled (7096922887/6046464000:ℚ) (14066341265077,14088891864189)⟩,⟨powerIntervalFromScaled (8203274287910851/62500000000000000:ℚ) (505909744581,508168550281), powerIntervalFromScaled (146763411750021423/1000000000000000000:ℚ) (596154120154,598669129254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19176240560103,19234947141166), powerIntervalFromScaled (559281147503/411159552000:ℚ) (19257954908316,19317297284028)⟩,⟨powerIntervalFromScaled (370003265891178577/1000000000000000000:ℚ) (2319984919578,2325050838727), powerIntervalFromScaled (24474259586082899/62500000000000000:ℚ) (2521562322435,2526754086977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (161/256:ℚ) (3706584019003,3723814081167), powerIntervalFromScaled (81/128:ℚ) (3756026133808,3773252381829)⟩ ![
    ⟨⟨powerIntervalFromScaled (144188144887/102789888000:ℚ) (20562012262716,20631718585145), powerIntervalFromScaled (962806773/685265920:ℚ) (20632811296493,20703091724306)⟩,⟨powerIntervalFromScaled (503005328425125499/1000000000000000000:ℚ) (3643055758341,3648551853456), powerIntervalFromScaled (524631399191650693/1000000000000000000:ℚ) (3875524325284,3881012704445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7096922887/6046464000:ℚ) (14066341265077,14088891864189), powerIntervalFromScaled (60440280071/51394944000:ℚ) (14124234880478,14147151091177)⟩,⟨powerIntervalFromScaled (130962664121249307/1000000000000000000:ℚ) (504269568099,506523506305), powerIntervalFromScaled (146561771338774501/1000000000000000000:ℚ) (594950905988,597462641145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559281147503/411159552000:ℚ) (19257954908316,19317297284028), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19339853615591,19399834866455)⟩,⟨powerIntervalFromScaled (372599592985125499/1000000000000000000:ℚ) (2343946620214,2349028826443), powerIntervalFromScaled (394305713406550693/1000000000000000000:ℚ) (2547319015250,2552525083308)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3756026133808,3773252381829), powerIntervalFromScaled (163/256:ℚ) (3805817402624,3823036736366)⟩ ![
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (20632811296493,20703091724306), powerIntervalFromScaled (144653887013/102789888000:ℚ) (20703739448245,20774596181413)⟩,⟨powerIntervalFromScaled (252235549963021273/500000000000000000:ℚ) (3658666411063,3664162666419), powerIntervalFromScaled (32887894191119103/62500000000000000:ℚ) (3892632427726,3898119400969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60440280071/51394944000:ℚ) (14124234880478,14147151091177), powerIntervalFromScaled (8074228747/6852659200:ℚ) (14182254661516,14205538405363)⟩,⟨powerIntervalFromScaled (8168716909193397/62500000000000000:ℚ) (502781063187,505030577095), powerIntervalFromScaled (73193270837728727/500000000000000000:ℚ) (593905919068,596414807862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19339853615591,19399834866455), powerIntervalFromScaled (561511935629/411159552000:ℚ) (19421936729687,19482559940736)⟩,⟨powerIntervalFromScaled (187587665917921273/500000000000000000:ℚ) (2367795897506,2372893951009), powerIntervalFromScaled (24812667686887853/62500000000000000:ℚ) (2572963084914,2578183007454)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (163/256:ℚ) (3805817402624,3823036736366), powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735)⟩ ![
    ⟨⟨powerIntervalFromScaled (144653887013/102789888000:ℚ) (20703739448245,20774596181413), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20774796745017,20846231986089)⟩,⟨powerIntervalFromScaled (101182145568573157/200000000000000000:ℚ) (3674019374012,3679515689970), powerIntervalFromScaled (16492342997887317/31250000000000000:ℚ) (3909478956584,3914964435719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8074228747/6852659200:ℚ) (14182254661516,14205538405363), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14240400639762,14264053841263)⟩,⟨powerIntervalFromScaled (4076963704693933/31250000000000000:ℚ) (501443979432,503689513488), powerIntervalFromScaled (29247550166006843/200000000000000000:ℚ) (593019061665,595525532654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561511935629/411159552000:ℚ) (19421936729687,19482559940736), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19504204298275,19565472559073)⟩,⟨powerIntervalFromScaled (75546091197413157/200000000000000000:ℚ) (2391530373662,2396643841864), powerIntervalFromScaled (12489969788462317/31250000000000000:ℚ) (2598492078853,2603725414480)⟩⟩]))

private theorem secondRRLRLLLChecked : secondRRLRLLL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735), powerIntervalFromScaled (83/128:ℚ) (3957289134652,3974468885436)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20774796745017,20846231986089), powerIntervalFromScaled (72676250101/51394944000:ℚ) (20917298881619,20989897756437)⟩,⟨powerIntervalFromScaled (125398198189991929/250000000000000000:ℚ) (3628032267202,3633528113803), powerIntervalFromScaled (67058404211075069/125000000000000000:ℚ) (4004683315799,4010158328086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14240400639762,14264053841263), powerIntervalFromScaled (20302007399/17131648000:ℚ) (14357071313895,14381469215991)⟩,⟨powerIntervalFromScaled (15546952544499931/125000000000000000:ℚ) (467442654629,469585148768), powerIntervalFromScaled (37961704441383071/250000000000000000:ℚ) (626742462639,629339501190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19504204298275,19565472559073), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19669292989214,19731860636265)⟩,⟨powerIntervalFromScaled (93633387021441929/250000000000000000:ℚ) (2361846281207,2366940415070), powerIntervalFromScaled (51332940208925069/125000000000000000:ℚ) (2704109133292,2709394019722)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3957289134652,3974468885436), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (72676250101/51394944000:ℚ) (20917298881619,20989897756437), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21060317921916,21134089271521)⟩,⟨powerIntervalFromScaled (126065687367443119/250000000000000000:ℚ) (3656446152254,3661942390896), powerIntervalFromScaled (134864847181632153/250000000000000000:ℚ) (4037548909692,4043019520101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20302007399/17131648000:ℚ) (14357071313895,14381469215991), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14474247154390,14499397490360)⟩,⟨powerIntervalFromScaled (31002447347392847/250000000000000000:ℚ) (465423646082,467559907753), powerIntervalFromScaled (37940001825656881/250000000000000000:ℚ) (626216006810,628811652773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19669292989214,19731860636265), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19835120068156,19898999513857)⟩,⟨powerIntervalFromScaled (94865540057318119/250000000000000000:ℚ) (2407659063857,2412782806044), powerIntervalFromScaled (103987603240032153/250000000000000000:ℚ) (2755420162678,2760727854438)⟩⟩])

private theorem secondRRLRLLRChecked : secondRRLRLLR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLRLL : SmallRowFastTree := .split secondRRLRLLL secondRRLRLLR

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLLChecked secondRRLRLLRChecked

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (85/128:ℚ) (4164157678435,4181239807277)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21060317921916,21134089271521), powerIntervalFromScaled (4302470131/3023232000:ℚ) (21203854080924,21278806766861)⟩,⟨powerIntervalFromScaled (506827560364779987/1000000000000000000:ℚ) (3683807666811,3689303971381), powerIntervalFromScaled (542346108231509101/1000000000000000000:ℚ) (4069337629371,4074803602167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14474247154390,14499397490360), powerIntervalFromScaled (61371764323/51394944000:ℚ) (14591928411921,14617838938468)⟩,⟨powerIntervalFromScaled (123750674607790899/1000000000000000000:ℚ) (463995290782,466127135351), powerIntervalFromScaled (151779516387820013/1000000000000000000:ℚ) (626334305945,628930264893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19835120068156,19898999513857), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20001685913546,20066889606265)⟩,⟨powerIntervalFromScaled (384307774988779987/1000000000000000000:ℚ) (2452973554228,2458125301452), powerIntervalFromScaled (421154392171909101/1000000000000000000:ℚ) (2806226437758,2811555304205)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4164157678435,4181239807277), powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448)⟩ ![
    ⟨⟨powerIntervalFromScaled (4302470131/3023232000:ℚ) (21203854080924,21278806766861), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21347907573063,21424050477332)⟩,⟨powerIntervalFromScaled (31830437841659343/62500000000000000:ℚ) (3710106264884,3715602346837), powerIntervalFromScaled (109025430098752697/200000000000000000:ℚ) (4100037849980,4105498992070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61371764323/51394944000:ℚ) (14591928411921,14617838938468), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14710115336335,14736793833513)⟩,⟨powerIntervalFromScaled (24719702777627303/200000000000000000:ℚ) (463157167531,465286417192), powerIntervalFromScaled (9494097589609407/62500000000000000:ℚ) (627098789577,629696770313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20001685913546,20066889606265), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20168990902536,20235531326505)⟩,⟨powerIntervalFromScaled (24316886795546843/62500000000000000:ℚ) (2497772141370,2502950345408), powerIntervalFromScaled (85255047082212697/200000000000000000:ℚ) (2856509620911,2861858091203)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448), powerIntervalFromScaled (87/128:ℚ) (4376650483884,4393582368467)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21347907573063,21424050477332), powerIntervalFromScaled (24535911451/17131648000:ℚ) (21492478612161,21569820637166)⟩,⟨powerIntervalFromScaled (511640867196644877/1000000000000000000:ℚ) (3735331776492,3740827383385), powerIntervalFromScaled (547802276440820163/1000000000000000000:ℚ) (4129638318783,4135094478263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14710115336335,14736793833513), powerIntervalFromScaled (61837506449/51394944000:ℚ) (14828808176657,14856262447807)⟩,⟨powerIntervalFromScaled (123553542495079837/1000000000000000000:ℚ) (462909551295,465038033878), powerIntervalFromScaled (152138356476155123/1000000000000000000:ℚ) (628511512243,631113225462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20168990902536,20235531326505), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20337035410996,20404925086203)⟩,⟨powerIntervalFromScaled (393749200143944877/1000000000000000000:ℚ) (2542037645482,2547240812462), powerIntervalFromScaled (431312721344520163/1000000000000000000:ℚ) (2906251794139,2911618356513)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4376650483884,4393582368467), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (24535911451/17131648000:ℚ) (21492478612161,21569820637166), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21637567411455,21716117479958)⟩,⟨powerIntervalFromScaled (513888930322905591/1000000000000000000:ℚ) (3759474405038,3764969319060), powerIntervalFromScaled (137592812394671301/250000000000000000:ℚ) (4158128152481,4163579217173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61837506449/51394944000:ℚ) (14828808176657,14856262447807), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14948007181091,14976245052776)⟩,⟨powerIntervalFromScaled (30903998284878699/250000000000000000:ℚ) (463253421162,465382968948), powerIntervalFromScaled (152478113227494409/1000000000000000000:ℚ) (630575156655,633182313583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20337035410996,20404925086203), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20505819813519,20575071295606)⟩,⟨powerIntervalFromScaled (398344610206405591/1000000000000000000:ℚ) (2585753306323,2590979995983), powerIntervalFromScaled (109066657785871301/250000000000000000:ℚ) (2955435448206,2960818649229)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (89/128:ℚ) (4594785894645,4611513441073)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21637567411455,21716117479958), powerIntervalFromScaled (74073476479/51394944000:ℚ) (21783174183596,21862941238666)⟩,⟨powerIntervalFromScaled (516030981909138863/1000000000000000000:ℚ) (3782524724929,3788018761420), powerIntervalFromScaled (552833835935908923/1000000000000000000:ℚ) (4185496834755,4190942730730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14948007181091,14976245052776), powerIntervalFromScaled (48865293/40309760:ℚ) (15067712597032,15096741918968)⟩,⟨powerIntervalFromScaled (123786096033891077/1000000000000000000:ℚ) (464190466574,466322915101), powerIntervalFromScaled (152925041127261137/1000000000000000000:ℚ) (633293035586,635907346617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20505819813519,20575071295606), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20675344483435,20745970363593)⟩,⟨powerIntervalFromScaled (402856222115538863/1000000000000000000:ℚ) (2628902772331,2634151597268), powerIntervalFromScaled (441136748428608923/1000000000000000000:ℚ) (3004043472421,3009441916231)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4594785894645,4611513441073), powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912)⟩ ![
    ⟨⟨powerIntervalFromScaled (74073476479/51394944000:ℚ) (21783174183596,21862941238666), powerIntervalFromScaled (12384391257/8565824000:ℚ) (21929299140652,22010292145619)⟩,⟨powerIntervalFromScaled (64758351408109209/125000000000000000:ℚ) (3804473679388,3809966685350), powerIntervalFromScaled (111037960801735599/200000000000000000:ℚ) (4211734213994,4217174904087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15067712597032,15096741918968), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15187924671066,15217753316061)⟩,⟨powerIntervalFromScaled (24812815789424401/200000000000000000:ℚ) (465723091820,467860278676), powerIntervalFromScaled (19184918423940791/125000000000000000:ℚ) (636669092505,639292265814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20675344483435,20745970363593), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20845609792819,20917622697680)⟩,⟨powerIntervalFromScaled (50910480156096709/125000000000000000:ℚ) (2671470090411,2676739715300), powerIntervalFromScaled (89184571842955599/200000000000000000:ℚ) (3052059145015,3057471492536)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (21929299140652,22010292145619), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22223104454892,22306576330439)⟩,⟨powerIntervalFromScaled (253577318061365411/500000000000000000:ℚ) (3687301608019,3692797899115), powerIntervalFromScaled (286139757250063397/500000000000000000:ℚ) (4403613890100,4409009187406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15187924671066,15217753316061), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15429869775770,15461320777337)⟩,⟨powerIntervalFromScaled (56123020405036603/500000000000000000:ℚ) (402014704017,403948238708), powerIntervalFromScaled (83491405417934589/500000000000000000:ℚ) (720657540278,723492903086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20845609792819,20917622697680), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21188363812058,21263188787494)⟩,⟨powerIntervalFromScaled (199392850669715411/500000000000000000:ℚ) (2589961871479,2595190767144), powerIntervalFromScaled (233970380102813397/500000000000000000:ℚ) (3276052946550,3281515525360)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22223104454892,22306576330439), powerIntervalFromScaled (37618915897/25697472000:ℚ) (22518985039199,22604971880564)⟩,⟨powerIntervalFromScaled (255187845355149953/500000000000000000:ℚ) (3721766535128,3727262429207), powerIntervalFromScaled (72070237558806563/125000000000000000:ℚ) (4452121823608,4457503647334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15429869775770,15461320777337), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15673844451992,15706949576819)⟩,⟨powerIntervalFromScaled (14155041238005937/125000000000000000:ℚ) (407258539182,409209377303), powerIntervalFromScaled (84473888600950047/500000000000000000:ℚ) (733153584409,736019221356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21188363812058,21263188787494), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21534084823053,21611772798367)⟩,⟨powerIntervalFromScaled (203450813213449953/500000000000000000:ℚ) (2667786853143,2673054718538), powerIntervalFromScaled (59655249031344063/125000000000000000:ℚ) (3372187584666,3377664612706)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (22518985039199,22604971880564), powerIntervalFromScaled (157715779/107072800:ℚ) (22816942569490,22905480632277)⟩,⟨powerIntervalFromScaled (102633537783690311/200000000000000000:ℚ) (3751723362634,3757218524402), powerIntervalFromScaled (580414297729782341/1000000000000000000:ℚ) (4495903938850,4501272924101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15673844451992,15706949576819), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15919850643976,15954641841160)⟩,⟨powerIntervalFromScaled (114669581381917659/1000000000000000000:ℚ) (414834267994,416809925989), powerIntervalFromScaled (34269273960449689/200000000000000000:ℚ) (748499933112,751402314077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21534084823053,21611772798367), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21882775758098,21963377942483)⟩,⟨powerIntervalFromScaled (82935533460770311/200000000000000000:ℚ) (2743039599350,2748341920182), powerIntervalFromScaled (486204028750382341/1000000000000000000:ℚ) (3465652468418,3471139619649)⟩⟩])

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22816942569490,22905480632277), powerIntervalFromScaled (38084658023/25697472000:ℚ) (23116978712682,23208104412111)⟩,⟨powerIntervalFromScaled (25776452677374253/50000000000000000:ℚ) (3777119506115,3782613767253), powerIntervalFromScaled (291917477498203021/500000000000000000:ℚ) (4534893917809,4540250933937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15919850643976,15954641841160), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16167890283595,16204399683631)⟩,⟨powerIntervalFromScaled (58267758925796979/500000000000000000:ℚ) (424791508803,426799474474), powerIntervalFromScaled (8709006950195747/50000000000000000:ℚ) (766760907560,769706398331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21882775758098,21963377942483), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22234439530236,22318007411178)⟩,⟨powerIntervalFromScaled (21105618620414253/50000000000000000:ℚ) (2815611440425,2820944067214), powerIntervalFromScaled (247412627451553021/500000000000000000:ℚ) (3556329765303,3561823139606)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5646696774802,5661797155260), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (38084658023/25697472000:ℚ) (23116978712682,23208104412111), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23419095126793,23512845036959)⟩,⟨powerIntervalFromScaled (64682279730596907/125000000000000000:ℚ) (3797908195673,3803401529758), powerIntervalFromScaled (293411077549126631/500000000000000000:ℚ) (4569031040951,4574377166748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16167890283595,16204399683631), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16417965290513,16456225204306)⟩,⟨powerIntervalFromScaled (59419914083523369/500000000000000000:ℚ) (437191672917,439239384808), powerIntervalFromScaled (22181325632990593/125000000000000000:ℚ) (788009952473,791004788899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22234439530236,22318007411178), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22589079033533,22675664375236)⟩,⟨powerIntervalFromScaled (53650539950021907/125000000000000000:ℚ) (2885399204255,2890758338238), powerIntervalFromScaled (251552044462976631/500000000000000000:ℚ) (3644106900041,3649603009077)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23419095126793,23512845036959), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24029575355953,24128684041737)⟩,⟨powerIntervalFromScaled (15299818445428783/31250000000000000:ℚ) (3501220593510,3506710602908), powerIntervalFromScaled (6202721863920551/10000000000000000:ℚ) (4956819550585,4962015904963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16417965290513,16456225204306), powerIntervalFromScaled (548302621/428291200:ℚ) (16924229024865,16966087615634)⟩,⟨powerIntervalFromScaled (959874562182449/10000000000000000:ℚ) (319433828185,321080383775), powerIntervalFromScaled (6578712292946217/31250000000000000:ℚ) (1012947778231,1016416375782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22589079033533,22675664375236), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23307296716556,23400073371506)⟩,⟨powerIntervalFromScaled (12706018153991283/31250000000000000:ℚ) (2664809904021,2670076341768), powerIntervalFromScaled (5474111193689551/10000000000000000:ℚ) (4125305891376,4130762799967)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24029575355953,24128684041737), powerIntervalFromScaled (6541502223/4282912000:ℚ) (24648396346956,24753011993099)⟩,⟨powerIntervalFromScaled (30624158096522683/62500000000000000:ℚ) (3505344334996,3510834640763), powerIntervalFromScaled (624488923303088921/1000000000000000000:ℚ) (5006416357377,5011590213649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16924229024865,16966087615634), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17438656966419,17484245618402)⟩,⟨powerIntervalFromScaled (102387714166611079/1000000000000000000:ℚ) (351216956557,352977352579), powerIntervalFromScaled (13784256472777317/62500000000000000:ℚ) (1084648269325,1088251267938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23307296716556,23400073371506), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24037451590004,24136629897140)⟩,⟨powerIntervalFromScaled (26109916600291433/62500000000000000:ℚ) (2773040440098,2778355632696), powerIntervalFromScaled (562850713707188921/1000000000000000000:ℚ) (4297411482934,4302833482225)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (24648396346956,24753011993099), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25275571053729,25385843090119)⟩,⟨powerIntervalFromScaled (97724051716849451/200000000000000000:ℚ) (3490990643242,3496479886096), powerIntervalFromScaled (626946355084667079/1000000000000000000:ℚ) (5035393071689,5040553443752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17438656966419,17484245618402), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17961264049461,18010715555651)⟩,⟨powerIntervalFromScaled (110566398362132921/1000000000000000000:ℚ) (393205834172,395110070342), powerIntervalFromScaled (46470735893890549/200000000000000000:ℚ) (1171027746096,1174783280710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24037451590004,24136629897140), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24779566149374,24885358606708)⟩,⟨powerIntervalFromScaled (85505156577809451/200000000000000000:ℚ) (2868832418855,2874185490837), powerIntervalFromScaled (576897906743567079/1000000000000000000:ℚ) (4455935050268,4461315781275)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25275571053729,25385843090119), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26555032767919,26677070799675)⟩,⟨powerIntervalFromScaled (13031692180490801/31250000000000000:ℚ) (2765781259127,2771093381854), powerIntervalFromScaled (692620000795023051/1000000000000000000:ℚ) (5829214887354,5833913629123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17961264049461,18010715555651), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19031074480296,19088655635488)⟩,⟨powerIntervalFromScaled (66221515623676949/1000000000000000000:ℚ) (185130329738,186236209562), powerIntervalFromScaled (9825517207846699/31250000000000000:ℚ) (1826385458319,1831027376357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24779566149374,24885358606708), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26299762916911,26419429688834)⟩,⟨powerIntervalFromScaled (5740838427190713/15625000000000000:ℚ) (2296163747016,2301213108118), powerIntervalFromScaled (666855889710923051/1000000000000000000:ℚ) (5513379696934,5518282754274)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26555032767919,26677070799675), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (200061638395837231/500000000000000000:ℚ) (2602737386657,2607972916364), powerIntervalFromScaled (690338952027335229/1000000000000000000:ℚ) (5801025978399,5805744014377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19031074480296,19088655635488), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (89905362822964771/1000000000000000000:ℚ) (290138343779,291675776989), powerIntervalFromScaled (176136275985312769/500000000000000000:ℚ) (2158469172686,2163415463804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26299762916911,26419429688834), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (187298145845437231/500000000000000000:ℚ) (2362427730952,2367522248863), powerIntervalFromScaled (690338952027335229/1000000000000000000:ℚ) (5801025978399,5805744014377)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T15Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T15Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T15Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T15Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T15Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T15Pack4Fast.wy smallRowParametersB3T15Pack4Fast.wz smallRowParametersB3T15Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T16Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(8565463273129/8000000000000:ℚ),(3223127273129/8000000000000:ℚ),(-71387/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (3978399/1070728000:ℚ) (63075751,66705579)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1061381827658912221/1000000000000000000:ℚ) (10913428377155,10914854759591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1016120634210,1027036109666), powerIntervalFromScaled (379754819/3212184000:ℚ) (103653545377,105890532568)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (974543541901912221/1000000000000000000:ℚ) (9628167072120,9628711760173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (12240313/200761500:ℚ) (25126955802,25839776622)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1061381827658912221/1000000000000000000:ℚ) (10913428377155,10914854759591)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB3T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (63075751,66705579), powerIntervalFromScaled (1530954473/12848736000:ℚ) (105404220797,107670562860)⟩,⟨powerIntervalFromScaled (34371731867461313/40000000000000000:ℚ) (8002430381083,8005093121300), powerIntervalFromScaled (989449129975927763/1000000000000000000:ℚ) (9845341418487,9845570522114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (103653545377,105890532568), powerIntervalFromScaled (3002232961/12848736000:ℚ) (445420009920,451943228209)⟩,⟨powerIntervalFromScaled (32994641206065313/40000000000000000:ℚ) (7535755649827,7538939357994), powerIntervalFromScaled (979090083013327763/1000000000000000000:ℚ) (9694246030570,9694695462199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (25126955802,25839776622), powerIntervalFromScaled (306312941/1606092000:ℚ) (288433129552,293252141926)⟩,⟨powerIntervalFromScaled (33629405551197313/40000000000000000:ℚ) (7749754256525,7752704264031), powerIntervalFromScaled (986942741970827763/1000000000000000000:ℚ) (9808715214350,9808998045928)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (105404220797,107670562860), powerIntervalFromScaled (1515040877/8565824000:ℚ) (245460794802,249750050146)⟩,⟨powerIntervalFromScaled (481558958227378549/500000000000000000:ℚ) (9462747189725,9463527364540), powerIntervalFromScaled (1023572651676339759/1000000000000000000:ℚ) (10347776165726,10348305102826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (445420009920,451943228209), powerIntervalFromScaled (7487679607/25697472000:ℚ) (714393775738,723257745908)⟩,⟨powerIntervalFromScaled (457883573439278549/500000000000000000:ℚ) (8787063652500,8788760103016), powerIntervalFromScaled (989571072764039759/1000000000000000000:ℚ) (9847124498076,9847350980866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (288433129552,293252141926), powerIntervalFromScaled (821016319/3212184000:ℚ) (539709350638,547122315436)⟩,⟨powerIntervalFromScaled (466690344962878549/500000000000000000:ℚ) (9036534603302,9037901469813), powerIntervalFromScaled (1005269760800839759/1000000000000000000:ℚ) (10077417773289,10077533973655)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (245460794802,249750050146), powerIntervalFromScaled (1507084079/6424368000:ℚ) (449217982981,455778739298)⟩,⟨powerIntervalFromScaled (987440404332210653/1000000000000000000:ℚ) (9815984154562,9816256339331), powerIntervalFromScaled (1045096710878534721/1000000000000000000:ℚ) (10668616586406,10669649031977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (714393775738,723257745908), powerIntervalFromScaled (747574441/2141456000:ℚ) (1051726747605,1062853644790)⟩,⟨powerIntervalFromScaled (926732913783010653/1000000000000000000:ℚ) (8942116210062,8943609039004), powerIntervalFromScaled (998203412784934721/1000000000000000000:ℚ) (9973610583640,9973649929464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (539709350638,547122315436), powerIntervalFromScaled (257351689/803046000:ℚ) (875756407011,885779157970)⟩,⟨powerIntervalFromScaled (944440362465010653/1000000000000000000:ℚ) (9194315308416,9195468406516), powerIntervalFromScaled (1015671855294934721/1000000000000000000:ℚ) (10230791194038,10231140223899)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (449217982981,455778739298), powerIntervalFromScaled (265487967/1007744000:ℚ) (575819659601,583551973659)⟩,⟨powerIntervalFromScaled (252619321035673941/250000000000000000:ℚ) (10154107746386,10154339932819), powerIntervalFromScaled (1039148912797970989/1000000000000000000:ℚ) (10579646243712,10580537597658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1051726747605,1062853644790), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1246588056668,1258776293663)⟩,⟨powerIntervalFromScaled (235738713035573941/250000000000000000:ℚ) (9173071868856,9174253985234), powerIntervalFromScaled (978898036335570989/1000000000000000000:ℚ) (9691451924295,9691905397409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (875756407011,885779157970), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1076447326333,1087717664729)⟩,⟨powerIntervalFromScaled (240015178758923941/250000000000000000:ℚ) (9418640684132,9419482922740), powerIntervalFromScaled (996495070394970989/1000000000000000000:ℚ) (9948538037072,9948614668881)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (575819659601,583551973659), powerIntervalFromScaled (7511550001/25697472000:ℚ) (719276389182,728177763830)⟩,⟨powerIntervalFromScaled (1010584934162431291/1000000000000000000:ℚ) (10155695035401,10155929631638), powerIntervalFromScaled (41549816228108621/40000000000000000:ℚ) (10573618968767,10574500804913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1246588056668,1258776293663), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1459179071784,1472362089928)⟩,⟨powerIntervalFromScaled (936166501552631291/1000000000000000000:ℚ) (9076195597259,9077509112942), powerIntervalFromScaled (38866742639840621/40000000000000000:ℚ) (9586457061484,9587061529021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1076447326333,1087717664729), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1299322709140,1311772548549)⟩,⟨powerIntervalFromScaled (952225455690531291/1000000000000000000:ℚ) (9305901828073,9306901302548), powerIntervalFromScaled (39547305561180621/40000000000000000:ℚ) (9834135948386,9834381511215)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (719276389182,728177763830), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1057724642688,1068886591179)⟩,⟨powerIntervalFromScaled (247227322675388359/250000000000000000:ℚ) (9837448985724,9837689684165), powerIntervalFromScaled (260648155604102397/250000000000000000:ℚ) (10631130174797,10632103037393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1459179071784,1472362089928), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1938274228436,1953192539537)⟩,⟨powerIntervalFromScaled (225119673966438359/250000000000000000:ℚ) (8572341655407,8574313335889), powerIntervalFromScaled (242150588539052397/250000000000000000:ℚ) (9542036416139,9542704250566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1299322709140,1311772548549), powerIntervalFromScaled (144618763/321218400:ℚ) (1812707984801,1827231634559)⟩,⟨powerIntervalFromScaled (228268696590888359/250000000000000000:ℚ) (8749127203606,8750872855464), powerIntervalFromScaled (246146997605152397/250000000000000000:ℚ) (9774344656061,9774677721303)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1057724642688,1068886591179), powerIntervalFromScaled (747574441/1606092000:ℚ) (1946578021045,1961521059259)⟩,⟨powerIntervalFromScaled (459045715601968081/500000000000000000:ℚ) (8819855905565,8821509629644), powerIntervalFromScaled (510958767865712769/500000000000000000:ℚ) (10323234248142,10323725278144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1938274228436,1953192539537), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (400438413234518081/500000000000000000:ℚ) (7215915204368,7219431221054), powerIntervalFromScaled (466931288578312769/500000000000000000:ℚ) (9043391157008,9044748818804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1812707984801,1827231634559), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (400438413234518081/500000000000000000:ℚ) (7215915204368,7219431221054), powerIntervalFromScaled (473209600760062769/500000000000000000:ℚ) (9222637935519,9223752231468)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T16Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1946578021045,1961521059259), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4609255960336,4625968216217)⟩,⟨powerIntervalFromScaled (6650931783783/10000000000000:ℚ) (5491977312832,5496893255793), powerIntervalFromScaled (247972429096726059/250000000000000000:ℚ) (9881047937609,9881224466854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (306420629/377904000:ℚ) (6384459455935,6397860526850)⟩,⟨powerIntervalFromScaled (97580789463/200000000000:ℚ) (3483472783556,3488961434563), powerIntervalFromScaled (218720831242376059/250000000000000000:ℚ) (8216685857828,8219095673681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (674132563/803046000:ℚ) (6876547517642,6888590993863)⟩,⟨powerIntervalFromScaled (4388309006137/10000000000000:ℚ) (2980997520818,2986388885350), powerIntervalFromScaled (218720831242376059/250000000000000000:ℚ) (8216685857828,8219095673681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4609255960336,4625968216217), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8506660524999,8513092068309)⟩,⟨powerIntervalFromScaled (334428002810365279/1000000000000000000:ℚ) (1999726211351,2004537323774), powerIntervalFromScaled (36975762039754687/40000000000000000:ℚ) (8908972759713,8910509453268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6384459455935,6397860526850), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990)⟩,⟨powerIntervalFromScaled (94339040242265279/1000000000000000000:ℚ) (311405256327,313022323274), powerIntervalFromScaled (29874948057358687/40000000000000000:ℚ) (6512365928512,6516537097898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6876547517642,6888590993863), powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27906595810530687/40000000000000000:ℚ) (5891713853156,5896369092923)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB3T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8506660524999,8513092068309), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13669857019453,13689934227848)⟩,⟨powerIntervalFromScaled (14546646279887779/1000000000000000000:ℚ) (19962284432,20148413687), powerIntervalFromScaled (177612952500309689/200000000000000000:ℚ) (8399244869517,8401432595622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16710350783303,16750680200921)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (129555719534529689/200000000000000000:ℚ) (5283168716592,5288203770241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245), powerIntervalFromScaled (1090913437/803046000:ℚ) (19204199926669,19263123866054)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (542772317540712221/1000000000000000000:ℚ) (4074037814450,4079503070017)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13669857019453,13689934227848), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16736341925955,16776856485784)⟩,⟨powerIntervalFromScaled (29644918818146979/500000000000000000:ℚ) (157367358823,158345800991), powerIntervalFromScaled (121846734833210549/200000000000000000:ℚ) (4827735605114,4832987023785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16710350783303,16750680200921), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20105106643793,20171135868045)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61036859556210549/200000000000000000:ℚ) (1748125468359,1752683073630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19204199926669,19263123866054), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23322797579784,23415709025317)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (302297708158503021/500000000000000000:ℚ) (4773821636005,4779094536054)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16736341925955,16776856485784), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (290872903702362769/500000000000000000:ℚ) (4511068215452,4516432605311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20105106643793,20171135868045), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23834541142203,23931929748652)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (418105895692723051/1000000000000000000:ℚ) (2776428082307,2781744697803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23322797579784,23415709025317), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (38449878989087231/500000000000000000:ℚ) (230613673690,231915174478), powerIntervalFromScaled (825160714335123051/1000000000000000000:ℚ) (7539712060518,7542891529469)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB3T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T16Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T16Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3052899057456,3069872444449)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (165168416934303021/500000000000000000:ℚ) (1963881227690,1968659261330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1016120634210,1027036109666), powerIntervalFromScaled (49037531/100380750:ℚ) (2158734644037,2174255011064)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (208396225182153021/500000000000000000:ℚ) (2763620819646,2768932023243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (322836769/535364000:ℚ) (3387773698402,3404952468057)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (170247623402962769/500000000000000000:ℚ) (2053264420818,2058123157005)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3052899057456,3069872444449), powerIntervalFromScaled (19124323/30232320:ℚ) (3753057617122,3770284180356)⟩,⟨powerIntervalFromScaled (27924153392590311/200000000000000000:ℚ) (554010637349,556408753313), powerIntervalFromScaled (25621782451807899/62500000000000000:ℚ) (2697193487246,2702475189392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2158734644037,2174255011064), powerIntervalFromScaled (120138137/214145600:ℚ) (2902682390895,2919508882494)⟩,⟨powerIntervalFromScaled (44939659349830311/200000000000000000:ℚ) (1114773231765,1118430555777), powerIntervalFromScaled (31210310035676649/62500000000000000:ℚ) (3604377772798,3609873039718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3387773698402,3404952468057), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4319411184345,4336388380890)⟩,⟨powerIntervalFromScaled (16602069381910311/200000000000000000:ℚ) (258037348744,259450093230), powerIntervalFromScaled (23528815945895399/62500000000000000:ℚ) (2379729491454,2384835339606)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3753057617122,3770284180356), powerIntervalFromScaled (739617643/1070728000:ℚ) (4530666962138,4547459694172)⟩,⟨powerIntervalFromScaled (64637338860476073/250000000000000000:ℚ) (1370068453704,1374140239069), powerIntervalFromScaled (496534169223112221/1000000000000000000:ℚ) (3574392641903,3579886840696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2902682390895,2919508882494), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922)⟩,⟨powerIntervalFromScaled (83771667966726073/250000000000000000:ℚ) (2005516504769,2010332870111), powerIntervalFromScaled (581571691845812221/1000000000000000000:ℚ) (4509084323880,4514449319270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4319411184345,4336388380890), powerIntervalFromScaled (120138137/160609200:ℚ) (5372400917875,5388021374141)⟩,⟨powerIntervalFromScaled (43623296861251073/250000000000000000:ℚ) (768786820316,771737053391), powerIntervalFromScaled (439898812500812221/1000000000000000000:ℚ) (2991663788613,2997058462571)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4530666962138,4547459694172), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4948818765717,4965112718509)⟩,⟨powerIntervalFromScaled (14941963244865313/40000000000000000:ℚ) (2352729141537,2357817225516), powerIntervalFromScaled (482366033409089741/1000000000000000000:ℚ) (3425526178235,3431009450445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4240930752190,4257964308808)⟩,⟨powerIntervalFromScaled (17770556883669313/40000000000000000:ℚ) (3035388661877,3040796310941), powerIntervalFromScaled (558946601133189741/1000000000000000000:ℚ) (4253680201843,4259112063066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5372400917875,5388021374141), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5944954583091,5959419007425)⟩,⟨powerIntervalFromScaled (10964738089201313/40000000000000000:ℚ) (1492999027883,1497244075217), powerIntervalFromScaled (398192637835389741/1000000000000000000:ℚ) (2584303804992,2589529732499)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4948818765717,4965112718509), powerIntervalFromScaled (12581456729/17131648000:ℚ) (5165281818378,5181251860016)⟩,⟨powerIntervalFromScaled (207855803207390123/500000000000000000:ℚ) (2753095827837,2758402517601), powerIntervalFromScaled (468746294150235819/1000000000000000000:ℚ) (3284343509539,3289807498668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4240930752190,4257964308808), powerIntervalFromScaled (8838385661/12848736000:ℚ) (4490315329702,4507146916603)⟩,⟨powerIntervalFromScaled (241561050378040123/500000000000000000:ℚ) (3433419058381,3438903148786), powerIntervalFromScaled (539535095502935819/1000000000000000000:ℚ) (4038381579534,4043852073218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5944954583091,5959419007425), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6242837055438,6256596658912)⟩,⟨powerIntervalFromScaled (154088563262590123/500000000000000000:ℚ) (1773375033350,1777960402177), powerIntervalFromScaled (369132712412835819/1000000000000000000:ℚ) (2311968143306,2317028530993)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (12581456729/17131648000:ℚ) (5165281818378,5181251860016), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5386688153881,5402283105381)⟩,⟨powerIntervalFromScaled (210957668572762803/500000000000000000:ℚ) (2813680336097,2819012192963), powerIntervalFromScaled (472927255713227763/1000000000000000000:ℚ) (3327481366961,3332952191793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8838385661/12848736000:ℚ) (4490315329702,4507146916603), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4747304528569,4763860341065)⟩,⟨powerIntervalFromScaled (242878806788562803/500000000000000000:ℚ) (3460977523384,3466464258542), powerIntervalFromScaled (540423904580827763/1000000000000000000:ℚ) (4048161351545,4053630455117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6242837055438,6256596658912), powerIntervalFromScaled (878544601/1070728000:ℚ) (6548489874839,6561457404148)⟩,⟨powerIntervalFromScaled (152998953634412803/500000000000000000:ℚ) (1754978184269,1759543378116), powerIntervalFromScaled (365171732007227763/1000000000000000000:ℚ) (2275604337768,2280639111366)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5386688153881,5402283105381), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5613051364756,5628218944347)⟩,⟨powerIntervalFromScaled (212635513517328549/500000000000000000:ℚ) (2846626506316,2851971228610), powerIntervalFromScaled (948544256980499/2000000000000000:ℚ) (3341395523714,3346868374771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4747304528569,4763860341065), powerIntervalFromScaled (3101375929/4282912000:ℚ) (5011926089770,5028130088379)⟩,⟨powerIntervalFromScaled (242639956315728549/500000000000000000:ℚ) (3455977181344,3461463461033), powerIntervalFromScaled (1076420982042899/2000000000000000:ℚ) (4023820682293,4029293180156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6548489874839,6561457404148), powerIntervalFromScaled (431016251/513949440:ℚ) (6861937379608,6874023586743)⟩,⟨powerIntervalFromScaled (150345281397528549/500000000000000000:ℚ) (1710431234086,1714946375338), powerIntervalFromScaled (716183912788899/2000000000000000:ℚ) (2211069242091,2216056411622)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1017558514500,1028482640076), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5613051364756,5628218944347), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5844384818343,5859071657351)⟩,⟨powerIntervalFromScaled (106450468856542389/250000000000000000:ℚ) (2851849591904,2857196301336), powerIntervalFromScaled (472807937280439759/1000000000000000000:ℚ) (3326247785483,3331718426489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (5011926089770,5028130088379), powerIntervalFromScaled (190739977/256974720:ℚ) (5284207148329,5299981101190)⟩,⟨powerIntervalFromScaled (120427732760567389/250000000000000000:ℚ) (3418692005289,3424174547119), powerIntervalFromScaled (532920464779039759/1000000000000000000:ℚ) (3965837228457,3971316924168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6861937379608,6874023586743), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7183203449963,7194317124913)⟩,⟨powerIntervalFromScaled (73069332167492389/250000000000000000:ℚ) (1640569829936,1645002965277), powerIntervalFromScaled (347919335795239759/1000000000000000000:ℚ) (2119387099378,2124301780008)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5844384818343,5859071657351), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6080701664708,6094853322921)⟩,⟨powerIntervalFromScaled (423532945969910653/1000000000000000000:ℚ) (2829546725380,2834884849556), powerIntervalFromScaled (234282024282774833/500000000000000000:ℚ) (3282467250338,3287930923033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5284207148329,5299981101190), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5564174261243,5579437784698)⟩,⟨powerIntervalFromScaled (475074499792210653/1000000000000000000:ℚ) (3349705748899,3355179768830), powerIntervalFromScaled (262290907783474833/500000000000000000:ℚ) (3874986093231,3880474514796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7183203449963,7194317124913), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7512311526279,7522359528515)⟩,⟨powerIntervalFromScaled (280782325410510653/1000000000000000000:ℚ) (1546637144862,1550952972047), powerIntervalFromScaled (167341092701774833/500000000000000000:ℚ) (2001960071146,2006773213077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6080701664708,6094853322921), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678)⟩,⟨powerIntervalFromScaled (104622873593289921/250000000000000000:ℚ) (2780191603841,2785509792877), powerIntervalFromScaled (461572623887934721/1000000000000000000:ℚ) (3210748289807,3216198657835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5564174261243,5579437784698), powerIntervalFromScaled (1557/2000:ℚ) (5851853433466,5866524030961)⟩,⟨powerIntervalFromScaled (116349168436214921/250000000000000000:ℚ) (3249913193208,3255371119869), powerIntervalFromScaled (513225364234434721/1000000000000000000:ℚ) (3752343000113,3757838142954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7512311526279,7522359528515), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7849284626241,7858171915061)⟩,⟨powerIntervalFromScaled (66557971333714921/250000000000000000:ℚ) (1430306503984,1434465163810), powerIntervalFromScaled (318411637730834721/1000000000000000000:ℚ) (1860588803624,1865265983503)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6568337094262,6581250857977)⟩,⟨powerIntervalFromScaled (102676848927723941/250000000000000000:ℚ) (2704533675951,2709818756998), powerIntervalFromScaled (451869226681970989/1000000000000000000:ℚ) (3112052596111,3117480732421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5851853433466,5866524030961), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6147270142154,6161263241533)⟩,⟨powerIntervalFromScaled (113176539338823941/250000000000000000:ℚ) (3120526374465,3125956600889), powerIntervalFromScaled (498885367749470989/1000000000000000000:ℚ) (3599292061450,3604787173519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7849284626241,7858171915061), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8194145360994,8201775024788)⟩,⟨powerIntervalFromScaled (62163744757448941/250000000000000000:ℚ) (1293719004722,1297674964975), powerIntervalFromScaled (299142248471970989/1000000000000000000:ℚ) (1697504644993,1702004939405)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6568337094262,6581250857977), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6819680956762,6831889936202)⟩,⟨powerIntervalFromScaled (400213716925231291/1000000000000000000:ℚ) (2603601927479,2608837902733), powerIntervalFromScaled (17579746489464621/40000000000000000:ℚ) (2987615728657,2993009153320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6147270142154,6161263241533), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6450449359293,6463678348619)⟩,⟨powerIntervalFromScaled (437034875683531291/1000000000000000000:ℚ) (2963086358840,2968472037753), powerIntervalFromScaled (19264014297896621/40000000000000000:ℚ) (3417538907246,3423021323832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8194145360994,8201775024788), powerIntervalFromScaled (397992053/428291200:ℚ) (8546915950362,8553189234848)⟩,⟨powerIntervalFromScaled (228083787060631291/1000000000000000000:ℚ) (1139541880535,1143242957100), powerIntervalFromScaled (11076513422536621/40000000000000000:ℚ) (1515417609027,1519692584064)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6819680956762,6831889936202), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7337482744144,7348105406691)⟩,⟨powerIntervalFromScaled (90246852287588359/250000000000000000:ℚ) (2237390786145,2242397706911), powerIntervalFromScaled (108138041414602397/250000000000000000:ℚ) (2918532559611,2923903392152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6450449359293,6463678348619), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7080192806788,7091625751820)⟩,⟨powerIntervalFromScaled (96658843659363359/250000000000000000:ℚ) (2474836217599,2480001027627), powerIntervalFromScaled (117368831351327397/250000000000000000:ℚ) (3291852474745,3297317714263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8546915950362,8553189234848), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9276273700995,9279530728813)⟩,⟨powerIntervalFromScaled (41961219234538359/250000000000000000:ℚ) (726131328426,728979992151), powerIntervalFromScaled (64957166574602397/250000000000000000:ℚ) (1380041855862,1384128293686)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7337482744144,7348105406691), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (196970862792912769/500000000000000000:ℚ) (2543864336093,2549068508334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7080192806788,7091625751820), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (209835359660712769/500000000000000000:ℚ) (2791711180341,2797034138500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9276273700995,9279530728813), powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689)⟩,⟨powerIntervalFromScaled (15579523780468081/500000000000000000:ℚ) (61142993448,61610047725), powerIntervalFromScaled (100031314950362769/500000000000000000:ℚ) (939885351964,943209176044)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371)⟩,⟨powerIntervalFromScaled (404529036629/10000000000000:ℚ) (89729546949,90363202952), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (429021187/401523000:ℚ) (11515333117445,11522963572406)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85789949885651059/250000000000000000:ℚ) (2076919196861,2081798306942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10826806200267,10830844895689), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (762740155741/2500000000000:ℚ) (1747382810216,1751939590672)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11525997448938,11533685094213)⟩,⟨powerIntervalFromScaled (32368700219965279/1000000000000000000:ℚ) (64662657873,65151153779), powerIntervalFromScaled (135549477834689347/1000000000000000000:ℚ) (530434850566,532765502922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11515333117445,11522963572406), powerIntervalFromScaled (473147337/428291200:ℚ) (12363400565313,12375721079396)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (70828409993489347/1000000000000000000:ℚ) (204361369136,205551795227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14303803284830,14327860622964), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15253529223600,15283795990232)⟩,⟨powerIntervalFromScaled (208018606745010653/1000000000000000000:ℚ) (995319157306,998753567626), powerIntervalFromScaled (342642389381934721/1000000000000000000:ℚ) (2072319077507,2077194257174)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11525997448938,11533685094213), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12204419416124,12215839213342)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (57343666818421451/500000000000000000:ℚ) (414928643749,416904609626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12363400565313,12375721079396), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13243504679109,13260982838529)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104831357608939759/1000000000000000000:ℚ) (363603394056,365406965990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15253529223600,15283795990232), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16235705280057,16272687586657)⟩,⟨powerIntervalFromScaled (129032921914678549/500000000000000000:ℚ) (1366305059647,1370371287842), powerIntervalFromScaled (406001832421739759/1000000000000000000:ℚ) (2659122344361,2664386040724)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12204419416124,12215839213342), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12551358028357,12564755868790)⟩,⟨powerIntervalFromScaled (9448975569972237/1000000000000000000:ℚ) (10589150561,10698005640), powerIntervalFromScaled (36397205351987197/500000000000000000:ℚ) (212751073336,213977517301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13243504679109,13260982838529), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13695612744897,13715848992311)⟩,⟨powerIntervalFromScaled (15557057797262803/500000000000000000:ℚ) (61013473813,61479733362), powerIntervalFromScaled (105660336782127763/1000000000000000000:ℚ) (367836404830,369654585910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16235705280057,16272687586657), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16739000924282,16779534435670)⟩,⟨powerIntervalFromScaled (165167087844662803/500000000000000000:ℚ) (1963858005328,1968636017223), powerIntervalFromScaled (412028881118027763/1000000000000000000:ℚ) (2717330868044,2722621768898)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1454848666549,1468012949626), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12551358028357,12564755868790), powerIntervalFromScaled (567930197/503872000:ℚ) (12903460195735,12918911817267)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (33203702373959877/500000000000000000:ℚ) (185894487645,187003782165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13695612744897,13715848992311), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14155780220572,14178896119566)⟩,⟨powerIntervalFromScaled (24009033453040123/500000000000000000:ℚ) (115437213029,116208696953), powerIntervalFromScaled (126137782678535819/1000000000000000000:ℚ) (477206977555,479379429839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16739000924282,16779534435670), powerIntervalFromScaled (331943657/256974720:ℚ) (17250455293823,17294670877703)⟩,⟨powerIntervalFromScaled (176178442422290123/500000000000000000:ℚ) (2159228542071,2164175436851), powerIntervalFromScaled (437715258492235819/1000000000000000000:ℚ) (2969867533332,2975255383791)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (29/64:ℚ) (1837835224880,1852441026827)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12903460195735,12918911817267), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13081450343508,13097957510647)⟩,⟨powerIntervalFromScaled (10151519312410259/1000000000000000000:ℚ) (11766034767,11885117954), powerIntervalFromScaled (46241902580753963/1000000000000000000:ℚ) (109217413923,109956421743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14155780220572,14178896119566), powerIntervalFromScaled (10161559929/8565824000:ℚ) (14388891330857,14413493116876)⟩,⟨powerIntervalFromScaled (78990099902946037/1000000000000000000:ℚ) (239883923477,241223548560), powerIntervalFromScaled (121402041310489741/1000000000000000000:ℚ) (451112788613,453204494833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17250455293823,17294670877703), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17509246695595,17555352833640)⟩,⟨powerIntervalFromScaled (388457607228046037/1000000000000000000:ℚ) (2491995267495,2497170127737), powerIntervalFromScaled (435588012986889741/1000000000000000000:ℚ) (2948682381518,2954063370860)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1837835224880,1852441026827), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13081450343508,13097957510647), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13260734644885,13278316595140)⟩,⟨powerIntervalFromScaled (88864762006159/12500000000000000:ℚ) (6970824605,7046881004), powerIntervalFromScaled (44085451093196723/1000000000000000000:ℚ) (101815571645,102515235723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10161559929/8565824000:ℚ) (14388891330857,14413493116876), powerIntervalFromScaled (614351017/513949440:ℚ) (14624023378802,14650142010407)⟩,⟨powerIntervalFromScaled (86658647641703277/1000000000000000000:ℚ) (274872980509,276351821411), powerIntervalFromScaled (1625917007077591/12500000000000000:ℚ) (499245721598,501484700892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17509246695595,17555352833640), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17770083389775,17818113328072)⟩,⟨powerIntervalFromScaled (398694184115503277/1000000000000000000:ℚ) (2589088502088,2594316940799), powerIntervalFromScaled (5585881154158841/12500000000000000:ℚ) (3061594891281,3067009865199)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (31/64:ℚ) (2119770678262,2135192637595)⟩ ![
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13260734644885,13278316595140), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13441314175487,13459990246365)⟩,⟨powerIntervalFromScaled (2268289351287793/500000000000000000:ℚ) (3602474878,3645371081), powerIntervalFromScaled (8480014812090111/200000000000000000:ℚ) (96147455653,96816448096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14624023378802,14650142010407), powerIntervalFromScaled (30950421913/25697472000:ℚ) (14861178364706,14888844987411)⟩,⟨powerIntervalFromScaled (18785759866249889/200000000000000000:ℚ) (309417357424,311027075292), powerIntervalFromScaled (69174447701012207/500000000000000000:ℚ) (546610412900,548987517485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17770083389775,17818113328072), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18032967223099,18082954382186)⟩,⟨powerIntervalFromScaled (81706960085709889/200000000000000000:ℚ) (2683536383032,2688811718954), powerIntervalFromScaled (228879917439762207/500000000000000000:ℚ) (3171850086343,3177292241107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2119770678262,2135192637595), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13441314175487,13459990246365), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516)⟩,⟨powerIntervalFromScaled (1218228132663739/500000000000000000:ℚ) (1445056183,1464258618), powerIntervalFromScaled (1647529179150687/40000000000000000:ℚ) (92136533229,92783520096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (14861178364706,14888844987411), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (4031927577725313/40000000000000000:ℚ) (343233891150,344966114845), powerIntervalFromScaled (73113001237786261/500000000000000000:ℚ) (592949054460,595455334507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18032967223099,18082954382186), powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183)⟩,⟨powerIntervalFromScaled (16719083011297313/40000000000000000:ℚ) (2775171131921,2780487220186), powerIntervalFromScaled (234126690450686261/500000000000000000:ℚ) (3279269646782,3284732776504)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (33/64:ℚ) (2423230279069,2439334439408)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13806363197203,13827285919442)⟩,⟨powerIntervalFromScaled (811477120487779/1000000000000000000:ℚ) (287231639,291751341), powerIntervalFromScaled (2528269056143797/62500000000000000:ℚ) (89727595285,90361240440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15341565086029,15372421869971)⟩,⟨powerIntervalFromScaled (6704032635899953/62500000000000000:ℚ) (376072150945,377918547215), powerIntervalFromScaled (153702117932412221/1000000000000000000:ℚ) (638027513005,640654244650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18297900031217,18349878005183), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18564883638842,18618886194421)⟩,⟨powerIntervalFromScaled (26688668607756203/62500000000000000:ℚ) (2863833598294,2869184813121), powerIntervalFromScaled (478348550377412221/1000000000000000000:ℚ) (3383683624499,3389162104157)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2423230279069,2439334439408), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13806363197203,13827285919442), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13990834810116,14012910260717)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (40194621515622751/1000000000000000000:ℚ) (88888940411,89517918089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15341565086029,15372421869971), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15584800757030,15617300079749)⟩,⟨powerIntervalFromScaled (113325567366977249/1000000000000000000:ℚ) (407709087157,409661407244), powerIntervalFromScaled (160774752634567939/1000000000000000000:ℚ) (681632319136,684371021425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18564883638842,18618886194421), powerIntervalFromScaled (1017399767/755808000:ℚ) (18833919859885,18889980935576)⟩,⟨powerIntervalFromScaled (435657422648277249/1000000000000000000:ℚ) (2949372864500,2954754081039), powerIntervalFromScaled (488042838217267939/1000000000000000000:ℚ) (3484930072405,3490418840030)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (35/64:ℚ) (2748403358592,2765041092178)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13990834810116,14012910260717), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14176605895990,14199853807715)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20208718956110441/500000000000000000:ℚ) (89613970256,90246983730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15584800757030,15617300079749), powerIntervalFromScaled (125027083/100774400:ℚ) (15830067237516,15864240981825)⟩,⟨powerIntervalFromScaled (59489578389589559/500000000000000000:ℚ) (437945088145,439995197828), powerIntervalFromScaled (83720743905948657/500000000000000000:ℚ) (723568315370,726410758871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18833919859885,18889980935576), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19105010497591,19163164202780)⟩,⟨powerIntervalFromScaled (221945533532339559/500000000000000000:ℚ) (3031645898110,3037052473535), powerIntervalFromScaled (248666904953698657/500000000000000000:ℚ) (3582854716236,3588349254365)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2748403358592,2765041092178), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14176605895990,14199853807715), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14363677501411,14388117704680)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2570184592658793/62500000000000000:ℚ) (91922039133,92567841913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (15830067237516,15864240981825), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16077366463841,16113246694322)⟩,⟨powerIntervalFromScaled (7763948791878707/62500000000000000:ℚ) (466601005916,468740903564), powerIntervalFromScaled (2714062048236543/15625000000000000:ℚ) (763656791622,766595000659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19105010497591,19163164202780), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19378157344677,19438437958769)⟩,⟨powerIntervalFromScaled (28232344167347457/62500000000000000:ℚ) (3110517245699,3115944999620), powerIntervalFromScaled (15819346797869961/31250000000000000:ℚ) (3677310663626,3682806980094)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (37/64:ℚ) (3095469613747,3112478267293)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14363677501411,14388117704680), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14552050667359,14577703089796)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42313311583264317/1000000000000000000:ℚ) (95858481420,96525896955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16077366463841,16113246694322), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16326700360095,16364319322097)⟩,⟨powerIntervalFromScaled (129055584659735683/1000000000000000000:ℚ) (493515870314,495737696060), powerIntervalFromScaled (89773956416057383/500000000000000000:ℚ) (801733989224,804760239121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19378157344677,19438437958769), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19653362183457,19715804155025)⟩,⟨powerIntervalFromScaled (459134672743335683/1000000000000000000:ℚ) (3185858762814,3191303957098), powerIntervalFromScaled (257348198062457383/500000000000000000:ℚ) (3768158145919,3773652754050)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3095469613747,3112478267293), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14552050667359,14577703089796), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14741726429274,14768611095258)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4399060243299319/100000000000000000:ℚ) (101493838819,102191774852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16326700360095,16364319322097), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16578070838266,16617460956923)⟩,⟨powerIntervalFromScaled (13347436684060681/100000000000000000:ℚ) (518545106814,520841145014), powerIntervalFromScaled (184983082819664557/1000000000000000000:ℚ) (837649889115,840756699497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19653362183457,19715804155025), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19930626785979,19995264731911)⟩,⟨powerIntervalFromScaled (46614054917680681/100000000000000000:ℚ) (3257549375860,3263008693898), powerIntervalFromScaled (522763460318464557/1000000000000000000:ℚ) (3855264288911,3860754187159)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14741726429274,14768611095258), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14932705817114,14960842847338)⟩,⟨powerIntervalFromScaled (1179775892490717/1000000000000000000:ℚ) (497802996,505221166), powerIntervalFromScaled (46156865790001277/1000000000000000000:ℚ) (108922401563,109659856030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16578070838266,16617460956923), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16831479798406,16872673677660)⟩,⟨powerIntervalFromScaled (137477575109198723/1000000000000000000:ℚ) (541559132085,543921808607), powerIntervalFromScaled (190003307139709283/1000000000000000000:ℚ) (871267223120,874447348034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19930626785979,19995264731911), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20209952914142,20276821618812)⟩,⟨powerIntervalFromScaled (472733169880498723/1000000000000000000:ℚ) (3325474872273,3330945397754), powerIntervalFromScaled (530418101254909283/1000000000000000000:ℚ) (3938502909332,3943985560433)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14932705817114,14960842847338), powerIntervalFromScaled (1040238779/856582400:ℚ) (15124989855422,15154399466452)⟩,⟨powerIntervalFromScaled (46086610089357/15625000000000000:ℚ) (1913577980,1938193533), powerIntervalFromScaled (12203523357373927/250000000000000000:ℚ) (118260241717,119046298201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16831479798406,16872673677660), powerIntervalFromScaled (826156537/642436800:ℚ) (17086929128786,17129959550431)⟩,⟨powerIntervalFromScaled (35265826174926073/250000000000000000:ℚ) (562442239645,564864115104), powerIntervalFromScaled (6081452042255661/31250000000000000:ℚ) (902460663319,905707078769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20209952914142,20276821618812), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20491342319827,20560476734264)⟩,⟨powerIntervalFromScaled (119727654068326073/250000000000000000:ℚ) (3389527715958,3395006911185), powerIntervalFromScaled (8400909120866893/15625000000000000:ℚ) (4017754334335,4023227643983)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15124989855422,15154399466452), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15318579563381,15349282067226)⟩,⟨powerIntervalFromScaled (325835518929601/62500000000000000:ℚ) (4419193430,4470450679), powerIntervalFromScaled (10392846287886843/200000000000000000:ℚ) (129642942161,130486754140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17086929128786,17129959550431), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17344420706055,17389320628786)⟩,⟨powerIntervalFromScaled (28845939179393157/200000000000000000:ℚ) (581091713174,583565472978), powerIntervalFromScaled (12424405490820399/62500000000000000:ℚ) (931116155896,934422045243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20491342319827,20560476734264), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20774796745017,20846231986089)⟩,⟨powerIntervalFromScaled (96934203000213157/200000000000000000:ℚ) (3449606885443,3455092569228), powerIntervalFromScaled (34030101473964149/62500000000000000:ℚ) (4092905241701,4098367536808)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15318579563381,15349282067226), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15513475954883,15545491758559)⟩,⟨powerIntervalFromScaled (996670762399931/125000000000000000:ℚ) (8250817213,8338740256), powerIntervalFromScaled (13902295588506881/250000000000000000:ℚ) (143223214028,144133978243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17344420706055,17389320628786), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17603956395393,17650758953865)⟩,⟨powerIntervalFromScaled (36743732978343119/250000000000000000:ℚ) (597417122406,599935564222), powerIntervalFromScaled (25319169178925069/125000000000000000:ℚ) (957130374007,960489111591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20774796745017,20846231986089), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21060317921916,21134089271521)⟩,⟨powerIntervalFromScaled (122503133952393119/250000000000000000:ℚ) (3505617732583,3511108057743), powerIntervalFromScaled (68860798149625069/125000000000000000:ℚ) (4163848518771,4169298525310)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15513475954883,15545491758559), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15907192817936,15941896820252)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (84011335404894409/1000000000000000000:ℚ) (262622663600,264053568729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17603956395393,17650758953865), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18129167514528,18179875447692)⟩,⟨powerIntervalFromScaled (125036708646105591/1000000000000000000:ℚ) (471098251591,473251996984), powerIntervalFromScaled (232452976314609101/1000000000000000000:ℚ) (1171763210025,1175520001433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21060317921916,21134089271521), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21637567411455,21716117479958)⟩,⟨powerIntervalFromScaled (470672861298405591/1000000000000000000:ℚ) (3304198885367,3309666125232), powerIntervalFromScaled (586077179541209101/1000000000000000000:ℚ) (4560509956034,4565858835966)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15907192817936,15941896820252), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16306148451973,16343623410581)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (47527998074434589/500000000000000000:ℚ) (314889148579,316519049362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18129167514528,18179875447692), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18662577183826,18717325118929)⟩,⟨powerIntervalFromScaled (63570736755165411/500000000000000000:ℚ) (482797283728,484986752679), powerIntervalFromScaled (238272223962208923/1000000000000000000:ℚ) (1215121273455,1218950951654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21637567411455,21716117479958), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22223104454892,22306576330439)⟩,⟨powerIntervalFromScaled (238990731601515411/500000000000000000:ℚ) (3379868567946,3385346572347), powerIntervalFromScaled (597197345113208923/1000000000000000000:ℚ) (4688229749376,4693534881893)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16306148451973,16343623410581), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16710350783303,16750680200921)⟩,⟨powerIntervalFromScaled (1108408436730937/125000000000000000:ℚ) (9645191332,9745701055), powerIntervalFromScaled (21623193960829689/200000000000000000:ℚ) (380467011518,382328353385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18662577183826,18717325118929), powerIntervalFromScaled (1090913437/803046000:ℚ) (19204199926669,19263123866054)⟩,⟨powerIntervalFromScaled (25505380676230311/200000000000000000:ℚ) (484949552274,487145546740), powerIntervalFromScaled (30297137377431563/125000000000000000:ℚ) (1246007038041,1249887220471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22223104454892,22306576330439), powerIntervalFromScaled (157715779/107072800:ℚ) (22816942569490,22905480632277)⟩,⟨powerIntervalFromScaled (96715926097550311/200000000000000000:ℚ) (3438198206419,3443682779071), powerIntervalFromScaled (75826596955219063/125000000000000000:ℚ) (4797247152040,4802510829505)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16710350783303,16750680200921), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17534526848085,17580818639928)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5665007627977467/31250000000000000:ℚ) (813126683595,816178743364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19204199926669,19263123866054), powerIntervalFromScaled (527069327/377904000:ℚ) (20312141881389,20379831267261)⟩,⟨powerIntervalFromScaled (2128270945041283/31250000000000000:ℚ) (192917941646,194058402803), powerIntervalFromScaled (150503820255703021/500000000000000000:ℚ) (1713082319657,1717600487735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22816942569490,22905480632277), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24029575355953,24128684041737)⟩,⟨powerIntervalFromScaled (3354522925964227/7812500000000000:ℚ) (2887124364278,2892484121338), powerIntervalFromScaled (337946458979503021/500000000000000000:ℚ) (5623521546387,5628356341178)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17534526848085,17580818639928), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18379782866008,18432379824484)⟩,⟨powerIntervalFromScaled (7574293558411079/1000000000000000000:ℚ) (7651174571,7733578767), powerIntervalFromScaled (44553338260570549/200000000000000000:ℚ) (1100719511651,1104351645644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20312141881389,20379831267261), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21453106243104,21530121243020)⟩,⟨powerIntervalFromScaled (10998962405509451/200000000000000000:ℚ) (140904047782,141803520360), powerIntervalFromScaled (302199848295188921/1000000000000000000:ℚ) (1723062093848,1727591601229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24029575355953,24128684041737), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25275571053729,25385843090119)⟩,⟨powerIntervalFromScaled (85347631896789451/200000000000000000:ℚ) (2861069263110,2866419445340), powerIntervalFromScaled (687772033005088921/1000000000000000000:ℚ) (5769356577769,5774096046399)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18379782866008,18432379824484), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (208700856699712769/500000000000000000:ℚ) (2769559324789,2774873048788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21453106243104,21530121243020), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23834541142203,23931929748652)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (418105895692723051/1000000000000000000:ℚ) (2776428082307,2781744697803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25275571053729,25385843090119), powerIntervalFromScaled (649651937/401523000:ℚ) (27868061520427,28002477935076)⟩,⟨powerIntervalFromScaled (136088552686337231/500000000000000000:ℚ) (1477487105888,1481711151445), powerIntervalFromScaled (825160714335123051/1000000000000000000:ℚ) (7539712060518,7542891529469)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T16Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T16Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T16Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T16Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T16Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T16Pack4Fast.wy smallRowParametersB3T16Pack4Fast.wz smallRowParametersB3T16Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T17Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(8677738273129/8000000000000:ℚ),(5324530273129/8000000000000:ℚ),(-355249/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (3978399/1070728000:ℚ) (63075751,66705579)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1061381827658912221/1000000000000000000:ℚ) (10913428377155,10914854759591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (915142267526012221/1000000000000000000:ℚ) (8778254177164,8779962074860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1016120634210,1027036109666), powerIntervalFromScaled (379754819/3212184000:ℚ) (103653545377,105890532568)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (974543541901912221/1000000000000000000:ℚ) (9628167072120,9628711760173)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB3T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (63075751,66705579), powerIntervalFromScaled (1530954473/12848736000:ℚ) (105404220797,107670562860)⟩,⟨powerIntervalFromScaled (34371731867461313/40000000000000000:ℚ) (8002430381083,8005093121300), powerIntervalFromScaled (989449129975927763/1000000000000000000:ℚ) (9845341418487,9845570522114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357), powerIntervalFromScaled (1776981197/6424368000:ℚ) (639093180593,647359699120)⟩,⟨powerIntervalFromScaled (32212975322421313/40000000000000000:ℚ) (7274877873693,7278334191613), powerIntervalFromScaled (965321310764227763/1000000000000000000:ℚ) (9494576542521,9495311738672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (103653545377,105890532568), powerIntervalFromScaled (3002232961/12848736000:ℚ) (445420009920,451943228209)⟩,⟨powerIntervalFromScaled (32994641206065313/40000000000000000:ℚ) (7535755649827,7538939357994), powerIntervalFromScaled (979090083013327763/1000000000000000000:ℚ) (9694246030570,9694695462199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (105404220797,107670562860), powerIntervalFromScaled (1507084079/6424368000:ℚ) (449217982981,455778739298)⟩,⟨powerIntervalFromScaled (471257523769778549/500000000000000000:ℚ) (9166785485741,9167976175184), powerIntervalFromScaled (1059102368279034721/1000000000000000000:ℚ) (10879055235535,10880425806134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (639093180593,647359699120), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1244949531293,1257129474433)⟩,⟨powerIntervalFromScaled (431189987013028549/500000000000000000:ℚ) (8044707196640,8047320700186), powerIntervalFromScaled (1005733472299434721/1000000000000000000:ℚ) (10084239230894,10084365712733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (445420009920,451943228209), powerIntervalFromScaled (747574441/2141456000:ℚ) (1051726747605,1062853644790)⟩,⟨powerIntervalFromScaled (440903778495178549/500000000000000000:ℚ) (8312424634578,8314718726501), powerIntervalFromScaled (1025100789366734721/1000000000000000000:ℚ) (10370451731815,10371015770751)⟩⟩])

private theorem firstLRLChecked : firstLRL.check smallRowParametersB3T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (449217982981,455778739298), powerIntervalFromScaled (7511550001/25697472000:ℚ) (719276389182,728177763830)⟩,⟨powerIntervalFromScaled (249003676281398941/250000000000000000:ℚ) (9941491572165,9941578665995), powerIntervalFromScaled (42056222934588621/40000000000000000:ℚ) (10763246843014,10764430575062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1244949531293,1257129474433), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1628950452258,1642822143575)⟩,⟨powerIntervalFromScaled (226137566787773941/250000000000000000:ℚ) (8629359809631,8631259178280), powerIntervalFromScaled (38873296741340621/40000000000000000:ℚ) (9588832671098,9589433741126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1051726747605,1062853644790), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1459179071784,1472362089928)⟩,⟨powerIntervalFromScaled (230399068128948941/250000000000000000:ℚ) (8869377816962,8870966672477), powerIntervalFromScaled (39646187876092621/40000000000000000:ℚ) (9870290034156,9870482423647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (719276389182,728177763830), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1057724642688,1068886591179)⟩,⟨powerIntervalFromScaled (247227322675388359/250000000000000000:ℚ) (9837448985724,9837689684165), powerIntervalFromScaled (260648155604102397/250000000000000000:ℚ) (10631130174797,10632103037393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1628950452258,1642822143575), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2068329845953,2083616736348)⟩,⟨powerIntervalFromScaled (221859069046163359/250000000000000000:ℚ) (8390511456434,8392709942845), powerIntervalFromScaled (237906304027202397/250000000000000000:ℚ) (9297283088271,9298294499752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1459179071784,1472362089928), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1938274228436,1953192539537)⟩,⟨powerIntervalFromScaled (225119673966438359/250000000000000000:ℚ) (8572341655407,8574313335889), powerIntervalFromScaled (242150588539052397/250000000000000000:ℚ) (9542036416139,9542704250566)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1057724642688,1068886591179), powerIntervalFromScaled (747574441/1606092000:ℚ) (1946578021045,1961521059259)⟩,⟨powerIntervalFromScaled (459045715601968081/500000000000000000:ℚ) (8819855905565,8821509629644), powerIntervalFromScaled (510958767865712769/500000000000000000:ℚ) (10323234248142,10323725278144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2068329845953,2083616736348), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (400438413234518081/500000000000000000:ℚ) (7215915204368,7219431221054), powerIntervalFromScaled (460428507702462769/500000000000000000:ℚ) (8858925058991,8860527640938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1938274228436,1953192539537), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (400438413234518081/500000000000000000:ℚ) (7215915204368,7219431221054), powerIntervalFromScaled (466931288578312769/500000000000000000:ℚ) (9043391157008,9044748818804)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB3T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB3T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB3T17Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1946578021045,1961521059259), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3127333988188,3144367245219)⟩,⟨powerIntervalFromScaled (8132532754781/10000000000000:ℚ) (7380373134825,7383720865813), powerIntervalFromScaled (473239330382831919/500000000000000000:ℚ) (9223489391400,9224602518840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (51477517/75580800:ℚ) (4396034248939,4412949994335)⟩,⟨powerIntervalFromScaled (1372790001133/2000000000000:ℚ) (5752390262238,5757141106426), powerIntervalFromScaled (414736134674131919/500000000000000000:ℚ) (7597674512739,7600791521965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (2978362567/4282912000:ℚ) (4596107790295,4612833948693)⟩,⟨powerIntervalFromScaled (6664066051307/10000000000000:ℚ) (5507922074842,5512828429818), powerIntervalFromScaled (414736134674131919/500000000000000000:ℚ) (7597674512739,7600791521965)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3127333988188,3144367245219), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4609255960336,4625968216217)⟩,⟨powerIntervalFromScaled (169565729260922603/250000000000000000:ℚ) (5652521712542,5657337996024), powerIntervalFromScaled (218453529918151059/250000000000000000:ℚ) (8201933965144,8204361464883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4396034248939,4412949994335), powerIntervalFromScaled (837540147/1070728000:ℚ) (5911785316183,5926323979200)⟩,⟨powerIntervalFromScaled (137056835186347603/250000000000000000:ℚ) (4134347947182,4139803284634), powerIntervalFromScaled (186736023399376059/250000000000000000:ℚ) (6513267894755,6517438294314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/4282912000:ℚ) (4596107790295,4612833948693), powerIntervalFromScaled (306420629/377904000:ℚ) (6384459455935,6397860526850)⟩,⟨powerIntervalFromScaled (125268421495097603/250000000000000000:ℚ) (3622516121240,3628011853304), powerIntervalFromScaled (181734184865476059/250000000000000000:ℚ) (6258518741069,6262899064531)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4609255960336,4625968216217), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6400121703881,6413482218913)⟩,⟨powerIntervalFromScaled (544388987749965279/1000000000000000000:ℚ) (4091882007931,4097344466926), powerIntervalFromScaled (403180741248521451/500000000000000000:ℚ) (7288649056040,7292091327972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5911785316183,5926323979200), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7668533551011,7678052007329)⟩,⟨powerIntervalFromScaled (417932008908365279/1000000000000000000:ℚ) (2774731444880,2780047348516), powerIntervalFromScaled (338054273456171451/500000000000000000:ℚ) (5626158089015,5630991210059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6384459455935,6397860526850), powerIntervalFromScaled (11901515071/12848736000:ℚ) (8488433455408,8494936364626)⟩,⟨powerIntervalFromScaled (336243573178665279/1000000000000000000:ℚ) (2015699645686,2020525188559), powerIntervalFromScaled (314420566468571451/500000000000000000:ℚ) (5057771720667,5062921508539)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6400121703881,6413482218913), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8506660524999,8513092068309)⟩,⟨powerIntervalFromScaled (414615355618072237/1000000000000000000:ℚ) (2742433923377,2747735979316), powerIntervalFromScaled (29812299065574687/40000000000000000:ℚ) (6492307516960,6496495757964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7668533551011,7678052007329), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755)⟩,⟨powerIntervalFromScaled (298730611073472237/1000000000000000000:ℚ) (1694073236399,1698569564999), powerIntervalFromScaled (24738651677054687/40000000000000000:ℚ) (4935627116846,4940832859145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11901515071/12848736000:ℚ) (8488433455408,8494936364626), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990)⟩,⟨powerIntervalFromScaled (174526393049972237/1000000000000000000:ℚ) (769001812655,771952548520), powerIntervalFromScaled (21459052059466687/40000000000000000:ℚ) (4004782786064,4010257785634)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB3T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8506660524999,8513092068309), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10930253357281,10934818814514)⟩,⟨powerIntervalFromScaled (290058187613287779/1000000000000000000:ℚ) (1622298361286,1626709322837), powerIntervalFromScaled (172854655660248927/250000000000000000:ℚ) (5814362968091,5819071900830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11911428670755,11921214221279)⟩,⟨powerIntervalFromScaled (191418646936787779/1000000000000000000:ℚ) (880820963080,884021565851), powerIntervalFromScaled (143760544111873927/250000000000000000:ℚ) (4434888000260,4440274701648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10909522173288,10913981693990), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13646512929262,13666446188273)⟩,⟨powerIntervalFromScaled (16895450237387779/1000000000000000000:ℚ) (24873494126,25097172867), powerIntervalFromScaled (112783114453023927/250000000000000000:ℚ) (3104599034244,3110025303604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10930253357281,10934818814514), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13669857019453,13689934227848)⟩,⟨powerIntervalFromScaled (10696759515042101/62500000000000000:ℚ) (747227878530,750127231825), powerIntervalFromScaled (129141095854669689/200000000000000000:ℚ) (5258341378908,5263389785022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11911428670755,11921214221279), powerIntervalFromScaled (762384863/642436800:ℚ) (14399665725764,14424336623144)⟩,⟨powerIntervalFromScaled (6106744544442101/62500000000000000:ℚ) (327882580253,329559841391), powerIntervalFromScaled (109517589585189689/200000000000000000:ℚ) (4127264251726,4132720822542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13646512929262,13666446188273), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16710350783303,16750680200921)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (74815904415049689/200000000000000000:ℚ) (2357640150710,2362731500045)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13669857019453,13689934227848), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16736341925955,16776856485784)⟩,⟨powerIntervalFromScaled (29644918818146979/500000000000000000:ℚ) (157367358823,158345800991), powerIntervalFromScaled (121846734833210549/200000000000000000:ℚ) (4827735605114,4832987023785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14399665725764,14424336623144), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17139550872376,17182961867979)⟩,⟨powerIntervalFromScaled (9339649708396979/500000000000000000:ℚ) (28826557561,29079380850), powerIntervalFromScaled (107250560706990549/200000000000000000:ℚ) (4002331329356,4007806641259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16710350783303,16750680200921), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20105106643793,20171135868045)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61036859556210549/200000000000000000:ℚ) (1748125468359,1752683073630)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16736341925955,16776856485784), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18393448863550,18446149296908)⟩,⟨powerIntervalFromScaled (130472149481676949/1000000000000000000:ℚ) (501496569137,503742259828), powerIntervalFromScaled (13653398843802949/31250000000000000:ℚ) (2961829975154,2967215249191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17139550872376,17182961867979), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18604710048304,18659016177419)⟩,⟨powerIntervalFromScaled (109185461430576949/1000000000000000000:ℚ) (386010393775,387890478666), powerIntervalFromScaled (3098342721559331/7812500000000000:ℚ) (2569013491777,2574231305476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20105106643793,20171135868045), powerIntervalFromScaled (37151953307/25697472000:ℚ) (21927764787431,22008744895576)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225787410385123051/1000000000000000000:ℚ) (1122722334606,1126393789121)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18393448863550,18446149296908), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (89905362822964771/1000000000000000000:ℚ) (290138343779,291675776989), powerIntervalFromScaled (208017556822612769/500000000000000000:ℚ) (2756244715891,2761552762402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18604710048304,18659016177419), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (89905362822964771/1000000000000000000:ℚ) (290138343779,291675776989), powerIntervalFromScaled (197454497584912769/500000000000000000:ℚ) (2553048177296,2558257373910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (21927764787431,22008744895576), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23834541142203,23931929748652)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (283284133384935229/1000000000000000000:ℚ) (1566930009860,1571271884769)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T17Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T17Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3052899057456,3069872444449)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (165168416934303021/500000000000000000:ℚ) (1963881227690,1968659261330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (120138137/321218400:ℚ) (1218889185753,1230935846551)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (237867879140153021/500000000000000000:ℚ) (3356559412361,3362034373127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1016120634210,1027036109666), powerIntervalFromScaled (49037531/100380750:ℚ) (2158734644037,2174255011064)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (208396225182153021/500000000000000000:ℚ) (2763620819646,2768932023243)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3052899057456,3069872444449), powerIntervalFromScaled (739617643/1070728000:ℚ) (4530666962138,4547459694172)⟩,⟨powerIntervalFromScaled (12380643116270311/200000000000000000:ℚ) (167665000799,168691505233), powerIntervalFromScaled (566550025189712221/1000000000000000000:ℚ) (4338980341942,4344392351065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1218889185753,1230935846551), powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837)⟩,⟨powerIntervalFromScaled (53860456942970311/200000000000000000:ℚ) (1454611772049,1458804401407), powerIntervalFromScaled (749951012360012221/1000000000000000000:ℚ) (6551834124906,6555971434298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2158734644037,2174255011064), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922)⟩,⟨powerIntervalFromScaled (27688106401270311/200000000000000000:ℚ) (547142525372,549521145760), powerIntervalFromScaled (655966466531612221/1000000000000000000:ℚ) (5381589617000,5386570033521)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4530666962138,4547459694172), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4948818765717,4965112718509)⟩,⟨powerIntervalFromScaled (14941963244865313/40000000000000000:ℚ) (2352729141537,2357817225516), powerIntervalFromScaled (482366033409089741/1000000000000000000:ℚ) (3425526178235,3431009450445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837), powerIntervalFromScaled (713423611/1284873600:ℚ) (2839241505728,2855995142396)⟩,⟨powerIntervalFromScaled (23378433549317313/40000000000000000:ℚ) (4542039616422,4547394384591), powerIntervalFromScaled (689702749345389741/1000000000000000000:ℚ) (5793171656736,5797895032330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4240930752190,4257964308808)⟩,⟨powerIntervalFromScaled (17770556883669313/40000000000000000:ℚ) (3035388661877,3040796310941), powerIntervalFromScaled (558946601133189741/1000000000000000000:ℚ) (4253680201843,4259112063066)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4948818765717,4965112718509), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5386688153881,5402283105381)⟩,⟨powerIntervalFromScaled (196804240939140123/500000000000000000:ℚ) (2540702769056,2545905200189), powerIntervalFromScaled (494573560979327763/1000000000000000000:ℚ) (3553671882852,3559165124291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2839241505728,2855995142396), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3250701992512,3267816324895)⟩,⟨powerIntervalFromScaled (303527579963440123/500000000000000000:ℚ) (4802389000786,4807650631040), powerIntervalFromScaled (705531286978227763/1000000000000000000:ℚ) (5989590879996,5994176009608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4240930752190,4257964308808), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4747304528569,4763860341065)⟩,⟨powerIntervalFromScaled (228725379154940123/500000000000000000:ℚ) (3168703519668,3174144979017), powerIntervalFromScaled (565362362332027763/1000000000000000000:ℚ) (4325620741055,4331036025961)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5386688153881,5402283105381), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5844384818343,5859071657351)⟩,⟨powerIntervalFromScaled (201092877867128549/500000000000000000:ℚ) (2622475947882,2627721543391), powerIntervalFromScaled (495444258367939759/1000000000000000000:ℚ) (3562869128606,3568362817183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3250701992512,3267816324895), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3691943923344,3709174525395)⟩,⟨powerIntervalFromScaled (308587734464928549/500000000000000000:ℚ) (4920496911330,4925709273031), powerIntervalFromScaled (709042874504839759/1000000000000000000:ℚ) (6033449583071,6038002519795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4747304528569,4763860341065), powerIntervalFromScaled (190739977/256974720:ℚ) (5284207148329,5299981101190)⟩,⟨powerIntervalFromScaled (229047405675178549/500000000000000000:ℚ) (3175261454505,3180704357941), powerIntervalFromScaled (559382620899139759/1000000000000000000:ℚ) (4258557114031,4263987908570)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5844384818343,5859071657351), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6080701664708,6094853322921)⟩,⟨powerIntervalFromScaled (423532945969910653/1000000000000000000:ℚ) (2829546725380,2834884849556), powerIntervalFromScaled (234282024282774833/500000000000000000:ℚ) (3282467250338,3287930923033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3691943923344,3709174525395), powerIntervalFromScaled (331943657/513949440:ℚ) (3923811276604,3941002144570)⟩,⟨powerIntervalFromScaled (638918063805010653/1000000000000000000:ℚ) (5177318342434,5182409102576), powerIntervalFromScaled (341904069032724833/500000000000000000:ℚ) (5720560919634,5725332903142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5284207148329,5299981101190), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5564174261243,5579437784698)⟩,⟨powerIntervalFromScaled (475074499792210653/1000000000000000000:ℚ) (3349705748899,3355179768830), powerIntervalFromScaled (262290907783474833/500000000000000000:ℚ) (3874986093231,3880474514796)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (662304973886,670759899964), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6080701664708,6094853322921), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678)⟩,⟨powerIntervalFromScaled (104622873593289921/250000000000000000:ℚ) (2780191603841,2785509792877), powerIntervalFromScaled (461572623887934721/1000000000000000000:ℚ) (3210748289807,3216198657835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3923811276604,3941002144570), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422)⟩,⟨powerIntervalFromScaled (158504790949689921/250000000000000000:ℚ) (5119089311275,5124209343280), powerIntervalFromScaled (677261662698334721/1000000000000000000:ℚ) (5640264188497,5645088323320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5564174261243,5579437784698), powerIntervalFromScaled (1557/2000:ℚ) (5851853433466,5866524030961)⟩,⟨powerIntervalFromScaled (116349168436214921/250000000000000000:ℚ) (3249913193208,3255371119869), powerIntervalFromScaled (513225364234434721/1000000000000000000:ℚ) (3752343000113,3757838142954)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6568337094262,6581250857977)⟩,⟨powerIntervalFromScaled (102676848927723941/250000000000000000:ℚ) (2704533675951,2709818756998), powerIntervalFromScaled (451869226681970989/1000000000000000000:ℚ) (3112052596111,3117480732421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4410188699255,4427092407267)⟩,⟨powerIntervalFromScaled (156530810195473941/250000000000000000:ℚ) (5025681400252,5030846319400), powerIntervalFromScaled (667749066410370989/1000000000000000000:ℚ) (5524234564345,5529131038943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5851853433466,5866524030961), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6147270142154,6161263241533)⟩,⟨powerIntervalFromScaled (113176539338823941/250000000000000000:ℚ) (3120526374465,3125956600889), powerIntervalFromScaled (498885367749470989/1000000000000000000:ℚ) (3599292061450,3604787173519)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6568337094262,6581250857977), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6819680956762,6831889936202)⟩,⟨powerIntervalFromScaled (400213716925231291/1000000000000000000:ℚ) (2603601927479,2608837902733), powerIntervalFromScaled (17579746489464621/40000000000000000:ℚ) (2987615728657,2993009153320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4410188699255,4427092407267), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4664756619698,4681408267320)⟩,⟨powerIntervalFromScaled (615261883813431291/1000000000000000000:ℚ) (4898094413424,4903316448556), powerIntervalFromScaled (26212340069492621/40000000000000000:ℚ) (5373659236213,5378644155332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6147270142154,6161263241533), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6450449359293,6463678348619)⟩,⟨powerIntervalFromScaled (437034875683531291/1000000000000000000:ℚ) (2963086358840,2968472037753), powerIntervalFromScaled (19264014297896621/40000000000000000:ℚ) (3417538907246,3423021323832)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6819680956762,6831889936202), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7337482744144,7348105406691)⟩,⟨powerIntervalFromScaled (90246852287588359/250000000000000000:ℚ) (2237390786145,2242397706911), powerIntervalFromScaled (108138041414602397/250000000000000000:ℚ) (2918532559611,2923903392152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4664756619698,4681408267320), powerIntervalFromScaled (157715779/214145600:ℚ) (5196790608883,5212709929521)⟩,⟨powerIntervalFromScaled (143631739216838359/250000000000000000:ℚ) (4429050207342,4434438538346), powerIntervalFromScaled (162011149841202397/250000000000000000:ℚ) (5286357014371,5291390340681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6450449359293,6463678348619), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7080192806788,7091625751820)⟩,⟨powerIntervalFromScaled (96658843659363359/250000000000000000:ℚ) (2474836217599,2480001027627), powerIntervalFromScaled (117368831351327397/250000000000000000:ℚ) (3291852474745,3297317714263)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7337482744144,7348105406691), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (196970862792912769/500000000000000000:ℚ) (2543864336093,2549068508334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5196790608883,5212709929521), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (238787880136168081/500000000000000000:ℚ) (3375653786259,3381131258133), powerIntervalFromScaled (304005469555962769/500000000000000000:ℚ) (4813504063553,4818761240311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7080192806788,7091625751820), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (135092137716018081/500000000000000000:ℚ) (1461617759798,1465820067684), powerIntervalFromScaled (209835359660712769/500000000000000000:ℚ) (2791711180341,2797034138500)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9611939284376,9613717167602)⟩,⟨powerIntervalFromScaled (831591416199/5000000000000:ℚ) (716447088125,719272177517), powerIntervalFromScaled (148874371960681919/500000000000000000:ℚ) (1685897356269,1690384193782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7634060705725,7643697299759)⟩,⟨powerIntervalFromScaled (3633202700241/10000000000000:ℚ) (2258670262774,2263692812835), powerIntervalFromScaled (252908417404831919/500000000000000000:ℚ) (3673017422431,3678513737360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (1066432811/1070728000:ℚ) (9914350878671,9914749397343)⟩,⟨powerIntervalFromScaled (1362150602657/10000000000000:ℚ) (534266631300,536608353514), powerIntervalFromScaled (148874371960681919/500000000000000000:ℚ) (1685897356269,1690384193782)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9611939284376,9613717167602), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371)⟩,⟨powerIntervalFromScaled (13405660582072603/250000000000000000:ℚ) (135768204548,136642466332), powerIntervalFromScaled (56338397513451059/250000000000000000:ℚ) (1119553852294,1123219684567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7634060705725,7643697299759), powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192)⟩,⟨powerIntervalFromScaled (59086169886547603/250000000000000000:ℚ) (1200703817081,1204509519812), powerIntervalFromScaled (105785361979726059/250000000000000000:ℚ) (2825704084951,2831040703485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1070728000:ℚ) (9914350878671,9914749397343), powerIntervalFromScaled (429021187/401523000:ℚ) (11515333117445,11522963572406)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48778107656076059/250000000000000000:ℚ) (905910680942,909164328070)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12204419416124,12215839213342)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90237417313671451/500000000000000000:ℚ) (807823512156,810863587638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10572323930305,10575086722522)⟩,⟨powerIntervalFromScaled (128228537389065279/1000000000000000000:ℚ) (488875369762,491083230211), powerIntervalFromScaled (181599043570721451/500000000000000000:ℚ) (2257554160432,2262575898209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11515333117445,11522963572406), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13243504679109,13260982838529)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (140361074211634721/1000000000000000000:ℚ) (558332635032,560742953813)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12204419416124,12215839213342), powerIntervalFromScaled (567930197/503872000:ℚ) (12903460195735,12918911817267)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50550632985609877/500000000000000000:ℚ) (344751503074,346489103658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10572323930305,10575086722522), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11383434706101,11390361688030)⟩,⟨powerIntervalFromScaled (126888393645972237/1000000000000000000:ℚ) (481385731810,483570913246), powerIntervalFromScaled (132155407276559877/500000000000000000:ℚ) (1415166013225,1419303200923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13243504679109,13260982838529), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14155780220572,14178896119566)⟩,⟨powerIntervalFromScaled (1403630163640123/500000000000000000:ℚ) (1779480935,1802567022), powerIntervalFromScaled (151965049507627763/1000000000000000000:ℚ) (627459697860,630058632586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12903460195735,12918911817267), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3798945098158687/40000000000000000:ℚ) (314488266415,316116693396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11383434706101,11390361688030), powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245)⟩,⟨powerIntervalFromScaled (96150777752610259/1000000000000000000:ℚ) (320232830401,321882304027), powerIntervalFromScaled (9879047056694687/40000000000000000:ℚ) (1280904037543,1284839907169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14155780220572,14178896119566), powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925)⟩,⟨powerIntervalFromScaled (1210335001189313/40000000000000000:ℚ) (58563574124,59014722364), powerIntervalFromScaled (193013151715389741/1000000000000000000:ℚ) (891623881535,894847453019)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13990834810116,14012910260717)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (58511940736622751/1000000000000000000:ℚ) (154342685981,155306821884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12659911265333,12673937373860)⟩,⟨powerIntervalFromScaled (116146331678687779/1000000000000000000:ℚ) (422708462845,424709698972), powerIntervalFromScaled (198188835480822751/1000000000000000000:ℚ) (926977971815,930275354922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15100358275720,15129604220925), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15584800757030,15617300079749)⟩,⟨powerIntervalFromScaled (89204886336077249/1000000000000000000:ℚ) (286822594362,288347405466), powerIntervalFromScaled (178189938910212221/1000000000000000000:ℚ) (792839247917,795845178768)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13990834810116,14012910260717), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14363677501411,14388117704680)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3731253879371293/62500000000000000:ℚ) (158969956799,159955943573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12659911265333,12673937373860), powerIntervalFromScaled (429003239/377904000:ℚ) (13101422294507,13118048619086)⟩,⟨powerIntervalFromScaled (53588874231001343/500000000000000000:ℚ) (375625173620,377470045560), powerIntervalFromScaled (12049526034265043/62500000000000000:ℚ) (890125872527,893346270755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15584800757030,15617300079749), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16077366463841,16113246694322)⟩,⟨powerIntervalFromScaled (6231033288841207/62500000000000000:ℚ) (337735562672,339448221305), powerIntervalFromScaled (96171029530798657/500000000000000000:ℚ) (887072039489,890285957048)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (37/64:ℚ) (3095469613747,3112478267293)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14363677501411,14388117704680), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14552050667359,14577703089796)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42313311583264317/1000000000000000000:ℚ) (95858481420,96525896955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13101422294507,13118048619086), powerIntervalFromScaled (1960339421/1713164800:ℚ) (13325190876127,13343162038002)⟩,⟨powerIntervalFromScaled (61283907788692617/500000000000000000:ℚ) (457492698584,459604350755), powerIntervalFromScaled (168538832273664317/1000000000000000000:ℚ) (730547280247,733406629396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16077366463841,16113246694322), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16326700360095,16364319322097)⟩,⟨powerIntervalFromScaled (129055584659735683/1000000000000000000:ℚ) (493515870314,495737696060), powerIntervalFromScaled (89773956416057383/500000000000000000:ℚ) (801733989224,804760239121)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3095469613747,3112478267293), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14552050667359,14577703089796), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14741726429274,14768611095258)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4399060243299319/100000000000000000:ℚ) (101493838819,102191774852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1960339421/1713164800:ℚ) (13325190876127,13343162038002), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13550970944679,13570317021384)⟩,⟨powerIntervalFromScaled (119731310734235443/1000000000000000000:ℚ) (442019486961,444082530131), powerIntervalFromScaled (16667658155619319/100000000000000000:ℚ) (718716289901,721546920685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16326700360095,16364319322097), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16578070838266,16617460956923)⟩,⟨powerIntervalFromScaled (13347436684060681/100000000000000000:ℚ) (518545106814,520841145014), powerIntervalFromScaled (184983082819664557/1000000000000000000:ℚ) (837649889115,840756699497)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14741726429274,14768611095258), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14932705817114,14960842847338)⟩,⟨powerIntervalFromScaled (1179775892490717/1000000000000000000:ℚ) (497802996,505221166), powerIntervalFromScaled (46156865790001277/1000000000000000000:ℚ) (108922401563,109659856030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13550970944679,13570317021384), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13778764563956,13799515825099)⟩,⟨powerIntervalFromScaled (117312478116390717/1000000000000000000:ℚ) (428959813203,430981199248), powerIntervalFromScaled (165232414249501277/1000000000000000000:ℚ) (709584002566,712392266698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16578070838266,16617460956923), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16831479798406,16872673677660)⟩,⟨powerIntervalFromScaled (137477575109198723/1000000000000000000:ℚ) (541559132085,543921808607), powerIntervalFromScaled (190003307139709283/1000000000000000000:ℚ) (871267223120,874447348034)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3464600108992,3481803587133), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14932705817114,14960842847338), powerIntervalFromScaled (1040238779/856582400:ℚ) (15124989855422,15154399466452)⟩,⟨powerIntervalFromScaled (46086610089357/15625000000000000:ℚ) (1913577980,1938193533), powerIntervalFromScaled (12203523357373927/250000000000000000:ℚ) (118260241717,119046298201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13778764563956,13799515825099), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14008573783691,14030760689824)⟩,⟨powerIntervalFromScaled (1801772198570607/15625000000000000:ℚ) (418261473088,420248291108), powerIntervalFromScaled (41052054686323927/250000000000000000:ℚ) (703130089803,705922441166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16831479798406,16872673677660), powerIntervalFromScaled (826156537/642436800:ℚ) (17086929128786,17129959550431)⟩,⟨powerIntervalFromScaled (35265826174926073/250000000000000000:ℚ) (562442239645,564864115104), powerIntervalFromScaled (6081452042255661/31250000000000000:ℚ) (902460663319,905707078769)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15124989855422,15154399466452), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15318579563381,15349282067226)⟩,⟨powerIntervalFromScaled (325835518929601/62500000000000000:ℚ) (4419193430,4470450679), powerIntervalFromScaled (10392846287886843/200000000000000000:ℚ) (129642942161,130486754140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14008573783691,14030760689824), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14240400639762,14264053841263)⟩,⟨powerIntervalFromScaled (7108511931198351/62500000000000000:ℚ) (409881788632,411841244830), powerIntervalFromScaled (32721167722506843/200000000000000000:ℚ) (699343033331,702126006101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17086929128786,17129959550431), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17344420706055,17389320628786)⟩,⟨powerIntervalFromScaled (28845939179393157/200000000000000000:ℚ) (581091713174,583565472978), powerIntervalFromScaled (12424405490820399/62500000000000000:ℚ) (931116155896,934422045243)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3855958126392,3873167421735), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15318579563381,15349282067226), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15513475954883,15545491758559)⟩,⟨powerIntervalFromScaled (996670762399931/125000000000000000:ℚ) (8250817213,8338740256), powerIntervalFromScaled (13902295588506881/250000000000000000:ℚ) (143223214028,144133978243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14240400639762,14264053841263), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14474247154390,14499397490360)⟩,⟨powerIntervalFromScaled (14072849114887431/125000000000000000:ℚ) (403788287148,405727685648), powerIntervalFromScaled (40856768678981881/250000000000000000:ℚ) (698220434532,701000621313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17344420706055,17389320628786), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17603956395393,17650758953865)⟩,⟨powerIntervalFromScaled (36743732978343119/250000000000000000:ℚ) (597417122406,599935564222), powerIntervalFromScaled (25319169178925069/125000000000000000:ℚ) (957130374007,960489111591)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15513475954883,15545491758559), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15709680038577,15743029643689)⟩,⟨powerIntervalFromScaled (11231604085690899/1000000000000000000:ℚ) (13650741408,13785841313), powerIntervalFromScaled (3734425446096907/62500000000000000:ℚ) (159168559649,160155479700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14474247154390,14499397490360), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14710115336335,14736793833513)⟩,⟨powerIntervalFromScaled (111855185103290899/1000000000000000000:ℚ) (399959302178,401886026647), powerIntervalFromScaled (10229605449178157/62500000000000000:ℚ) (699769258594,702553288436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17603956395393,17650758953865), powerIntervalFromScaled (33744874669/25697472000:ℚ) (17865538050656,17914276554565)⟩,⟨powerIntervalFromScaled (9331077307090593/62500000000000000:ℚ) (611339768559,613895787719), powerIntervalFromScaled (205893087001909101/1000000000000000000:ℚ) (980410270280,983815403547)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4269699893373,4286713570448), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15709680038577,15743029643689), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15907192817936,15941896820252)⟩,⟨powerIntervalFromScaled (14990105250579837/1000000000000000000:ℚ) (20862913407,21056052928), powerIntervalFromScaled (64390927035494409/1000000000000000000:ℚ) (177659091590,178731333362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14710115336335,14736793833513), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14948007181091,14976245052776)⟩,⟨powerIntervalFromScaled (111555281998179837/1000000000000000000:ℚ) (398384478906,400305974767), powerIntervalFromScaled (164347397259694409/1000000000000000000:ℚ) (704006009132,706800525344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (17865538050656,17914276554565), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18129167514528,18179875447692)⟩,⟨powerIntervalFromScaled (151194874172405591/1000000000000000000:ℚ) (622792255002,625378828222), powerIntervalFromScaled (208807757493420163/1000000000000000000:ℚ) (1000872713975,1004317944325)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15907192817936,15941896820252), powerIntervalFromScaled (1512547361/1209292800:ℚ) (16106015291307,16142094380343)⟩,⟨powerIntervalFromScaled (19250849896391077/1000000000000000000:ℚ) (30131956318,30394218842), powerIntervalFromScaled (8691415662640791/125000000000000000:ℚ) (198885572921,200052213585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14948007181091,14976245052776), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15187924671066,15217753316061)⟩,⟨powerIntervalFromScaled (111684956324591077/1000000000000000000:ℚ) (399065169064,400988926043), powerIntervalFromScaled (20681236123203291/125000000000000000:ℚ) (710956830926,713768468545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18129167514528,18179875447692), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18394846618663,18447557638117)⟩,⟨powerIntervalFromScaled (19083268044759209/125000000000000000:ℚ) (631718165288,634328333019), powerIntervalFromScaled (211295475881008923/1000000000000000000:ℚ) (1018444201316,1021923363869)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4705975210774,4722579849912), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (1512547361/1209292800:ℚ) (16106015291307,16142094380343), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16306148451973,16343623410581)⟩,⟨powerIntervalFromScaled (12007888742836603/500000000000000000:ℚ) (41702917628,42045486809), powerIntervalFromScaled (37586874405884589/500000000000000000:ℚ) (223047706384,224317678709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15187924671066,15217753316061), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15429869775770,15461320777337)⟩,⟨powerIntervalFromScaled (56123020405036603/500000000000000000:ℚ) (402014704017,403948238708), powerIntervalFromScaled (83491405417934589/500000000000000000:ℚ) (720657540278,723492903086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18394846618663,18447557638117), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18662577183826,18717325118929)⟩,⟨powerIntervalFromScaled (76854691961915411/500000000000000000:ℚ) (638071835478,640698683152), powerIntervalFromScaled (106677196674563397/500000000000000000:ℚ) (1033060630146,1036567672560)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16306148451973,16343623410581), powerIntervalFromScaled (130061674567/102789888000:ℚ) (16507593288201,16546484992162)⟩,⟨powerIntervalFromScaled (3660848546218437/125000000000000000:ℚ) (55821220853,56255270905), powerIntervalFromScaled (40659954790800047/500000000000000000:ℚ) (250352673248,251734706747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15429869775770,15461320777337), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15673844451992,15706949576819)⟩,⟨powerIntervalFromScaled (14155041238005937/125000000000000000:ℚ) (407258539182,409209377303), powerIntervalFromScaled (84473888600950047/500000000000000000:ℚ) (733153584409,736019221356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18662577183826,18717325118929), powerIntervalFromScaled (11558786307/8565824000:ℚ) (18932361020029,18989179871586)⟩,⟨powerIntervalFromScaled (77161481801849953/500000000000000000:ℚ) (641818211567,644454849953), powerIntervalFromScaled (26872837446581563/125000000000000000:ℚ) (1044667132115,1048196092596)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5164927998811,5180898604926), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (130061674567/102789888000:ℚ) (16507593288201,16546484992162), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16710350783303,16750680200921)⟩,⟨powerIntervalFromScaled (35065745405817659/1000000000000000000:ℚ) (72732679846,73269275223), powerIntervalFromScaled (17594297236269689/200000000000000000:ℚ) (281013905713,282516465937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15673844451992,15706949576819), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15919850643976,15954641841160)⟩,⟨powerIntervalFromScaled (114669581381917659/1000000000000000000:ℚ) (414834267994,416809925989), powerIntervalFromScaled (34269273960449689/200000000000000000:ℚ) (748499933112,751402314077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11558786307/8565824000:ℚ) (18932361020029,18989179871586), powerIntervalFromScaled (1090913437/803046000:ℚ) (19204199926669,19263123866054)⟩,⟨powerIntervalFromScaled (30901057400290311/200000000000000000:ℚ) (642932785863,645572330732), powerIntervalFromScaled (216178621107482341/1000000000000000000:ℚ) (1053217957381,1056762941982)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16710350783303,16750680200921), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17119807658900,17163075776842)⟩,⟨powerIntervalFromScaled (10333954265246979/500000000000000000:ℚ) (33446904870,33732763313), powerIntervalFromScaled (15400569386640593/125000000000000000:ℚ) (460989436359,463111963974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15919850643976,15954641841160), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16417965290513,16456225204306)⟩,⟨powerIntervalFromScaled (45676482892046979/500000000000000000:ℚ) (297029109674,298592593148), powerIntervalFromScaled (25281821128228093/125000000000000000:ℚ) (955056397296,958410960755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19204199926669,19263123866054), powerIntervalFromScaled (1179165737/856582400:ℚ) (19754050096571,19817287403713)⟩,⟨powerIntervalFromScaled (15772544905434407/125000000000000000:ℚ) (477443695594,479616870418), powerIntervalFromScaled (122376627078303021/500000000000000000:ℚ) (1263998440167,1267907512502)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17119807658900,17163075776842), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17534526848085,17580818639928)⟩,⟨powerIntervalFromScaled (345143537888449/10000000000000000:ℚ) (71058273456,71585004729), powerIntervalFromScaled (2192727445868421/15625000000000000:ℚ) (558177636615,560587518638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16417965290513,16456225204306), powerIntervalFromScaled (548302621/428291200:ℚ) (16924229024865,16966087615634)⟩,⟨powerIntervalFromScaled (959874562182449/10000000000000000:ℚ) (319433828185,321080383775), powerIntervalFromScaled (6578712292946217/31250000000000000:ℚ) (1012947778231,1016416375782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (19754050096571,19817287403713), powerIntervalFromScaled (527069327/377904000:ℚ) (20312141881389,20379831267261)⟩,⟨powerIntervalFromScaled (3846552725985033/31250000000000000:ℚ) (460357995901,462478562578), powerIntervalFromScaled (2453869089444551/10000000000000000:ℚ) (1268810148048,1272726881712)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17534526848085,17580818639928), powerIntervalFromScaled (67647347827/51394944000:ℚ) (17954516044164,18003917209533)⟩,⟨powerIntervalFromScaled (50420555053511079/1000000000000000000:ℚ) (124023281943,124838775987), powerIntervalFromScaled (9969895077652317/62500000000000000:ℚ) (673818968806,676537922595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16924229024865,16966087615634), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17438656966419,17484245618402)⟩,⟨powerIntervalFromScaled (102387714166611079/1000000000000000000:ℚ) (351216956557,352977352579), powerIntervalFromScaled (13784256472777317/62500000000000000:ℚ) (1084648269325,1088251267938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20312141881389,20379831267261), powerIntervalFromScaled (18153228181/12848736000:ℚ) (20878489307379,20950770817127)⟩,⟨powerIntervalFromScaled (7390198880497683/62500000000000000:ℚ) (433970019636,436007456431), powerIntervalFromScaled (244264805705888921/1000000000000000000:ℚ) (1260293357001,1264196511346)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (17954516044164,18003917209533), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18379782866008,18432379824484)⟩,⟨powerIntervalFromScaled (68399971478832921/1000000000000000000:ℚ) (194148400810,195294282266), powerIntervalFromScaled (36153554338990549/200000000000000000:ℚ) (809751056140,812795493560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17438656966419,17484245618402), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17961264049461,18010715555651)⟩,⟨powerIntervalFromScaled (110566398362132921/1000000000000000000:ℚ) (393205834172,395110070342), powerIntervalFromScaled (46470735893890549/200000000000000000:ℚ) (1171027746096,1174783280710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (20878489307379,20950770817127), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21453106243104,21530121243020)⟩,⟨powerIntervalFromScaled (22325910925309451/200000000000000000:ℚ) (398774307472,400697098480), powerIntervalFromScaled (241374170374767079/1000000000000000000:ℚ) (1238437988949,1242305901518)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18379782866008,18432379824484), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19246179499427,19305430152909)⟩,⟨powerIntervalFromScaled (44544063881576949/1000000000000000000:ℚ) (103375796223,104083818794), powerIntervalFromScaled (2129411476534331/7812500000000000:ℚ) (1480579714466,1484807966492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17961264049461,18010715555651), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19031074480296,19088655635488)⟩,⟨powerIntervalFromScaled (66221515623676949/1000000000000000000:ℚ) (185130329738,186236209562), powerIntervalFromScaled (9825517207846699/31250000000000000:ℚ) (1826385458319,1831027376357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21453106243104,21530121243020), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22627203351969,22714114652277)⟩,⟨powerIntervalFromScaled (271622411821919/7812500000000000:ℚ) (71825965495,72357226594), powerIntervalFromScaled (296324386055223051/1000000000000000000:ℚ) (1674059401775,1678532391930)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19246179499427,19305430152909), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (89905362822964771/1000000000000000000:ℚ) (290138343779,291675776989), powerIntervalFromScaled (165381025028762769/500000000000000000:ℚ) (1967597126854,1972378634752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19031074480296,19088655635488), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (89905362822964771/1000000000000000000:ℚ) (290138343779,291675776989), powerIntervalFromScaled (176136275985312769/500000000000000000:ℚ) (2158469172686,2163415463804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22627203351969,22714114652277), powerIntervalFromScaled (2414697937/1606092000:ℚ) (23834541142203,23931929748652)⟩,⟨powerIntervalFromScaled (3670167598337231/500000000000000000:ℚ) (7306419004,7385618494), powerIntervalFromScaled (283284133384935229/1000000000000000000:ℚ) (1566930009860,1571271884769)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T17Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T17Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T17Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T17Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T17Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T17Pack4Fast.wy smallRowParametersB3T17Pack4Fast.wz smallRowParametersB3T17Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB3T18Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(313/100:ℚ), (157/50:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)],![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9265734273129/8000000000000:ℚ),(5765526273129/8000000000000:ℚ),(-30807/62500:ℚ)⟩

private def firstL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (85987307/1606092000:ℚ) (19025707148,19590890102)⟩,⟨powerIntervalFromScaled (951285357287231/500000000000000000:ℚ) (1004699120,1018602498), powerIntervalFromScaled (1061381827658912221/1000000000000000000:ℚ) (10913428377155,10914854759591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (915142267526012221/1000000000000000000:ℚ) (8778254177164,8779962074860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (3978399/1070728000:ℚ) (63075751,66705579)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1061381827658912221/1000000000000000000:ℚ) (10913428377155,10914854759591)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (19025707148,19590890102), powerIntervalFromScaled (477677323/3212184000:ℚ) (169353902566,172612350637)⟩,⟨powerIntervalFromScaled (34111964716353313/40000000000000000:ℚ) (7913715338991,7916480314174), powerIntervalFromScaled (1071601879368934721/1000000000000000000:ℚ) (11067965501446,11069644802335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (241341267868,245577959357), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1244949531293,1257129474433)⟩,⟨powerIntervalFromScaled (29773896221169313/40000000000000000:ℚ) (6480021803931,6484220455615), powerIntervalFromScaled (1045508663571934721/1000000000000000000:ℚ) (10674787576379,10675829849390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (63075751,66705579), powerIntervalFromScaled (1507084079/6424368000:ℚ) (449217982981,455778739298)⟩,⟨powerIntervalFromScaled (32979299161709313/40000000000000000:ℚ) (7530607111437,7533796331522), powerIntervalFromScaled (1069636482783634721/1000000000000000000:ℚ) (11038193077341,11039823399388)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (169353902566,172612350637), powerIntervalFromScaled (1605006583/6424368000:ℚ) (514000229308,521178928495)⟩,⟨powerIntervalFromScaled (254178647164773941/250000000000000000:ℚ) (10246206391428,10246579013706), powerIntervalFromScaled (274396217769502397/250000000000000000:ℚ) (11463953775769,11466295803157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1244949531293,1257129474433), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2068329845953,2083616736348)⟩,⟨powerIntervalFromScaled (215117701968448941/250000000000000000:ℚ) (8018549819266,8021193825558), powerIntervalFromScaled (247506327051327397/250000000000000000:ℚ) (9853767356211,9853984070839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (449217982981,455778739298), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1057724642688,1068886591179)⟩,⟨powerIntervalFromScaled (240485955597673941/250000000000000000:ℚ) (9445800648271,9446604705487), powerIntervalFromScaled (267399615759127397/250000000000000000:ℚ) (11037617394519,11039246770689)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (514000229308,521178928495), powerIntervalFromScaled (18788821/53536400:ℚ) (1063740710949,1074937656364)⟩,⟨powerIntervalFromScaled (503374885746718081/500000000000000000:ℚ) (10099194705430,10099343752713), powerIntervalFromScaled (538144988534712769/500000000000000000:ℚ) (11139085249117,11140882034504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2068329845953,2083616736348), powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608)⟩,⟨powerIntervalFromScaled (400438413234518081/500000000000000000:ℚ) (7215915204368,7219431221054), powerIntervalFromScaled (460428507702462769/500000000000000000:ℚ) (8858925058991,8860527640938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1057724642688,1068886591179), powerIntervalFromScaled (747574441/1606092000:ℚ) (1946578021045,1961521059259)⟩,⟨powerIntervalFromScaled (459045715601968081/500000000000000000:ℚ) (8819855905565,8821509629644), powerIntervalFromScaled (510958767865712769/500000000000000000:ℚ) (10323234248142,10323725278144)⟩⟩])))

private theorem firstLChecked : firstL.check smallRowParametersB3T18Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1063740710949,1074937656364), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1828752886528,1843329181275)⟩,⟨powerIntervalFromScaled (377342832749/400000000000:ℚ) (9178822377753,9179996646239), powerIntervalFromScaled (517381195887631919/500000000000000000:ℚ) (10514182538758,10514970793547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3116641935219,3133667106608), powerIntervalFromScaled (51477517/75580800:ℚ) (4396034248939,4412949994335)⟩,⟨powerIntervalFromScaled (1372790001133/2000000000000:ℚ) (5752390262238,5757141106426), powerIntervalFromScaled (414736134674131919/500000000000000000:ℚ) (7597674512739,7600791521965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1946578021045,1961521059259), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3127333988188,3144367245219)⟩,⟨powerIntervalFromScaled (8132532754781/10000000000000:ℚ) (7380373134825,7383720865813), powerIntervalFromScaled (473239330382831919/500000000000000000:ℚ) (9223489391400,9224602518840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1828752886528,1843329181275), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2816880180874,2833606564783)⟩,⟨powerIntervalFromScaled (214374770546772603/250000000000000000:ℚ) (7977888571664,7980579741230), powerIntervalFromScaled (250918057459651059/250000000000000000:ℚ) (10053928451641,10054009301233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4396034248939,4412949994335), powerIntervalFromScaled (837540147/1070728000:ℚ) (5911785316183,5926323979200)⟩,⟨powerIntervalFromScaled (137056835186347603/250000000000000000:ℚ) (4134347947182,4139803284634), powerIntervalFromScaled (186736023399376059/250000000000000000:ℚ) (6513267894755,6517438294314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3127333988188,3144367245219), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4609255960336,4625968216217)⟩,⟨powerIntervalFromScaled (169565729260922603/250000000000000000:ℚ) (5652521712542,5657337996024), powerIntervalFromScaled (218453529918151059/250000000000000000:ℚ) (8201933965144,8204361464883)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2816880180874,2833606564783), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4034556958555,4051706018587)⟩,⟨powerIntervalFromScaled (780566607782565279/1000000000000000000:ℚ) (6948614472828,6952392026009), powerIntervalFromScaled (492799530221621451/500000000000000000:ℚ) (9789097771488,9789409296616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5911785316183,5926323979200), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7668533551011,7678052007329)⟩,⟨powerIntervalFromScaled (417932008908365279/1000000000000000000:ℚ) (2774731444880,2780047348516), powerIntervalFromScaled (338054273456171451/500000000000000000:ℚ) (5626158089015,5630991210059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4609255960336,4625968216217), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6400121703881,6413482218913)⟩,⟨powerIntervalFromScaled (544388987749965279/1000000000000000000:ℚ) (4091882007931,4097344466926), powerIntervalFromScaled (403180741248521451/500000000000000000:ℚ) (7288649056040,7292091327972)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4034556958555,4051706018587), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5487265030163,5502675462158)⟩,⟨powerIntervalFromScaled (715657016233172237/1000000000000000000:ℚ) (6116335321692,6120826123151), powerIntervalFromScaled (39274558046878687/40000000000000000:ℚ) (9734632000893,9735022883045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7668533551011,7678052007329), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755)⟩,⟨powerIntervalFromScaled (298730611073472237/1000000000000000000:ℚ) (1694073236399,1698569564999), powerIntervalFromScaled (24738651677054687/40000000000000000:ℚ) (4935627116846,4940832859145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6400121703881,6413482218913), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8506660524999,8513092068309)⟩,⟨powerIntervalFromScaled (414615355618072237/1000000000000000000:ℚ) (2742433923377,2747735979316), powerIntervalFromScaled (29812299065574687/40000000000000000:ℚ) (6492307516960,6496495757964)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB3T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5487265030163,5502675462158), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6303275015461,6316883425844)⟩,⟨powerIntervalFromScaled (751851726480287779/1000000000000000000:ℚ) (6576249855292,6580366040595), powerIntervalFromScaled (56878565004077543/62500000000000000:ℚ) (8706668319743,8708468747364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10760780962855,10764485887674)⟩,⟨powerIntervalFromScaled (307091480297287779/1000000000000000000:ℚ) (1764202406246,1768777751714), powerIntervalFromScaled (30733815274258793/62500000000000000:ℚ) (3523804389883,3529295933691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8506660524999,8513092068309), powerIntervalFromScaled (25310114221/25697472000:ℚ) (9680190980622,9681661371374)⟩,⟨powerIntervalFromScaled (415373931927287779/1000000000000000000:ℚ) (2749810268367,2755115536763), powerIntervalFromScaled (38007343161352543/62500000000000000:ℚ) (4814743693312,4820000371008)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6303275015461,6316883425844), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7179795347414,7190919696017)⟩,⟨powerIntervalFromScaled (368896024887942617/500000000000000000:ℚ) (6396334106277,6400602745460), powerIntervalFromScaled (227939293398698927/250000000000000000:ℚ) (8730580628090,8732350244569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10760780962855,10764485887674), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11911428670755,11921214221279)⟩,⟨powerIntervalFromScaled (132381298624842617/500000000000000000:ℚ) (1418722006683,1422864259128), powerIntervalFromScaled (116501644713848927/250000000000000000:ℚ) (3256173693544,3261632762896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/25697472000:ℚ) (9680190980622,9681661371374), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10930253357281,10934818814514)⟩,⟨powerIntervalFromScaled (181701068963092617/500000000000000000:ℚ) (2259418199006,2264441292944), powerIntervalFromScaled (143516394269673927/250000000000000000:ℚ) (4423824541878,4429214321883)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7179795347414,7190919696017), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8117343922355,8125259613979)⟩,⟨powerIntervalFromScaled (45475975851723351/62500000000000000:ℚ) (6267109353677,6271482846667), powerIntervalFromScaled (917379396151794409/1000000000000000000:ℚ) (8809805986147,8811472824048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11911428670755,11921214221279), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13124267175196,13141029974091)⟩,⟨powerIntervalFromScaled (14127411101023351/62500000000000000:ℚ) (1124558085386,1128232791187), powerIntervalFromScaled (444216063817694409/1000000000000000000:ℚ) (3034908172218,3040315683836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10930253357281,10934818814514), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12259462941248,12271193490518)⟩,⟨powerIntervalFromScaled (19563889123354601/62500000000000000:ℚ) (1814495974505,1819125411801), powerIntervalFromScaled (542333595165094409/1000000000000000000:ℚ) (4069199662972,4074665656699)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8117343922355,8125259613979), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9116412954309,9120354681705)⟩,⟨powerIntervalFromScaled (721424819760191077/1000000000000000000:ℚ) (6188909352058,6193344371699), powerIntervalFromScaled (185399284553189689/200000000000000000:ℚ) (8945852795063,8947340667218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13124267175196,13141029974091), powerIntervalFromScaled (762384863/642436800:ℚ) (14399665725764,14424336623144)⟩,⟨powerIntervalFromScaled (191026625616291077/1000000000000000000:ℚ) (878171432660,881366371933), powerIntervalFromScaled (85260819496369689/200000000000000000:ℚ) (2856793834417,2862142411736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12259462941248,12271193490518), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13669857019453,13689934227848)⟩,⟨powerIntervalFromScaled (264466865145891077/1000000000000000000:ℚ) (1416393969191,1420532907356), powerIntervalFromScaled (102556904175329689/200000000000000000:ℚ) (3747607608909,3753102892514)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB3T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9116412954309,9120354681705), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10176634993497,10177471581335)⟩,⟨powerIntervalFromScaled (359614164040596979/500000000000000000:ℚ) (6161239510888,6165695948670), powerIntervalFromScaled (29396063343583717/31250000000000000:ℚ) (9140485658443,9141712144577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14399665725764,14424336623144), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15737979533869,15771522479066)⟩,⟨powerIntervalFromScaled (79911619154046979/500000000000000000:ℚ) (675712506213,678436258370), powerIntervalFromScaled (6442949216393421/15625000000000000:ℚ) (2720431359302,2725723656610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13669857019453,13689934227848), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15161977161674,15191632892782)⟩,⟨powerIntervalFromScaled (108906098468246979/500000000000000000:ℚ) (1064933926331,1068500698047), powerIntervalFromScaled (15166550640008717/31250000000000000:ℚ) (3456497391344,3461983718921)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10176634993497,10177471581335), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11294511306412,11300968085920)⟩,⟨powerIntervalFromScaled (720715467414811079/1000000000000000000:ℚ) (6179969105109,6184411065266), powerIntervalFromScaled (191711175352330549/200000000000000000:ℚ) (9396954445969,9397827087202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15737979533869,15771522479066), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17139550872376,17182961867979)⟩,⟨powerIntervalFromScaled (132516089208911079/1000000000000000000:ℚ) (513083615120,515363617230), powerIntervalFromScaled (80484284544890549/200000000000000000:ℚ) (2624734385220,2629981118253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15161977161674,15191632892782), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16736341925955,16776856485784)⟩,⟨powerIntervalFromScaled (173126627428411079/1000000000000000000:ℚ) (759955601547,762885103528), powerIntervalFromScaled (92004331988790549/200000000000000000:ℚ) (3194907028638,3200354137243)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB3T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11294511306412,11300968085920), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11876671480003,11886265402851)⟩,⟨powerIntervalFromScaled (786460538887376949/1000000000000000000:ℚ) (7025851601147,7029555132759), powerIntervalFromScaled (18252431820753121/20000000000000000:ℚ) (8742746656360,8744500559347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17139550872376,17182961867979), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17864161779579,17912890050176)⟩,⟨powerIntervalFromScaled (183798074154876949/1000000000000000000:ℚ) (829776486295,832865837100), powerIntervalFromScaled (6562352688825121/20000000000000000:ℚ) (1944524450738,1949284215983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16736341925955,16776856485784), powerIntervalFromScaled (22311859659/17131648000:ℚ) (17554522297344,17600961054985)⟩,⟨powerIntervalFromScaled (214990973673976949/1000000000000000000:ℚ) (1044726215301,1048255286862), powerIntervalFromScaled (7368770581667121/20000000000000000:ℚ) (2305581886181,2310637837730)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11876671480003,11886265402851), powerIntervalFromScaled (950273073/856582400:ℚ) (12474376818275,12487331802846)⟩,⟨powerIntervalFromScaled (792439865270466829/1000000000000000000:ℚ) (7104485966933,7108112836984), powerIntervalFromScaled (28839868987402949/31250000000000000:ℚ) (8887479162630,8889044204254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17864161779579,17912890050176), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18604710048304,18659016177419)⟩,⟨powerIntervalFromScaled (175271427813166829/1000000000000000000:ℚ) (773830645559,776792650680), powerIntervalFromScaled (10128961801227949/31250000000000000:ℚ) (1909869101119,1914595438440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22311859659/17131648000:ℚ) (17554522297344,17600961054985), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18393448863550,18446149296908)⟩,⟨powerIntervalFromScaled (196558115864266829/1000000000000000000:ℚ) (915791493422,919065743491), powerIntervalFromScaled (2774146295803081/7812500000000000:ℚ) (2183891378353,2188857662755)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12474376818275,12487331802846), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13087673979667,13104218263073)⟩,⟨powerIntervalFromScaled (799487015172964771/1000000000000000000:ℚ) (7197521497566,7201055990819), powerIntervalFromScaled (934203956577486341/1000000000000000000:ℚ) (9048249494478,9049600629411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18604710048304,18659016177419), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19361235239098,19421383554068)⟩,⟨powerIntervalFromScaled (167770486073464771/1000000000000000000:ℚ) (725658453555,728505970672), powerIntervalFromScaled (321170633574586341/1000000000000000000:ℚ) (1884327581986,1889028681826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18393448863550,18446149296908), powerIntervalFromScaled (69902006347/51394944000:ℚ) (19253180822944,19312486007751)⟩,⟨powerIntervalFromScaled (178660240705164771/1000000000000000000:ℚ) (795916139511,798929115987), powerIntervalFromScaled (342296752049986341/1000000000000000000:ℚ) (2069247948609,2074120495762)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13087673979667,13104218263073), powerIntervalFromScaled (232871063/200761500:ℚ) (13716608706429,13736974771101)⟩,⟨powerIntervalFromScaled (807609598480995357/1000000000000000000:ℚ) (7305233261510,7308658566796), powerIntervalFromScaled (473306301016762769/500000000000000000:ℚ) (9225407521197,9226518015832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19361235239098,19421383554068), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (161303596933795357/1000000000000000000:ℚ) (684929630054,687676626094), powerIntervalFromScaled (159628238045212769/500000000000000000:ℚ) (1867847691925,1872532233872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69902006347/51394944000:ℚ) (19253180822944,19312486007751), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (161303596933795357/1000000000000000000:ℚ) (684929630054,687676626094), powerIntervalFromScaled (165030958852912769/500000000000000000:ℚ) (1961479972258,1966255755207)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB3T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB3T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB3T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB3T18Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB3T18Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (683772251018612221/1000000000000000000:ℚ) (5720119754223,5724892028876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (426687555050,433023365907), powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (829171175430312221/1000000000000000000:ℚ) (7593622148075,7596743545586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1880676799167,1895418967236), powerIntervalFromScaled (739617643/1070728000:ℚ) (4530666962138,4547459694172)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (683772251018612221/1000000000000000000:ℚ) (5720119754223,5724892028876)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3764861284897,3782086529922), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4344872463583,4361829938932)⟩,⟨powerIntervalFromScaled (17355094363173313/40000000000000000:ℚ) (2931681238136,2937056557086), powerIntervalFromScaled (612969309061327763/1000000000000000000:ℚ) (4871298097420,4876531502351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2457299802775,2473469002837), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3250701992512,3267816324895)⟩,⟨powerIntervalFromScaled (21731148819321313/40000000000000000:ℚ) (4079624618128,4085089010642), powerIntervalFromScaled (743725457273527763/1000000000000000000:ℚ) (6472066906717,6476272280702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4530666962138,4547459694172), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5386688153881,5402283105381)⟩,⟨powerIntervalFromScaled (13193281697377313/40000000000000000:ℚ) (1959472847205,1964246745510), powerIntervalFromScaled (536388741337227763/1000000000000000000:ℚ) (4003822317817,4009297440024)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4344872463583,4361829938932), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4651524291310,4668190670220)⟩,⟨powerIntervalFromScaled (260636927223678549/500000000000000000:ℚ) (3839132062795,3844623057005), powerIntervalFromScaled (599625827397739759/1000000000000000000:ℚ) (4716271476632,4721566303908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3250701992512,3267816324895), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3691943923344,3709174525395)⟩,⟨powerIntervalFromScaled (308587734464928549/500000000000000000:ℚ) (4920496911330,4925709273031), powerIntervalFromScaled (709042874504839759/1000000000000000000:ℚ) (6033449583071,6038002519795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5386688153881,5402283105381), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5844384818343,5859071657351)⟩,⟨powerIntervalFromScaled (201092877867128549/500000000000000000:ℚ) (2622475947882,2627721543391), powerIntervalFromScaled (495444258367939759/1000000000000000000:ℚ) (3562869128606,3568362817183)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4651524291310,4668190670220), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494)⟩,⟨powerIntervalFromScaled (534457731712610653/1000000000000000000:ℚ) (3982659333293,3988137070273), powerIntervalFromScaled (604490361227734721/1000000000000000000:ℚ) (4772602743370,4777876118606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3691943923344,3709174525395), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422)⟩,⟨powerIntervalFromScaled (614988365219810653/1000000000000000000:ℚ) (4894894977602,4900118381794), powerIntervalFromScaled (700448398024334721/1000000000000000000:ℚ) (5926288474418,5930919223130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5844384818343,5859071657351), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678)⟩,⟨powerIntervalFromScaled (399460695794210653/1000000000000000000:ℚ) (2596406400799,2601638654701), powerIntervalFromScaled (485204308524434721/1000000000000000000:ℚ) (3455186005917,3460672212550)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4969340354792,4985605465494), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5132450144233,5148472082288)⟩,⟨powerIntervalFromScaled (138496318319948941/250000000000000000:ℚ) (4198313340925,4203756724493), powerIntervalFromScaled (587136675616870989/1000000000000000000:ℚ) (4572630075005,4577975030417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4163216446857,4180299130422), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4410188699255,4427092407267)⟩,⟨powerIntervalFromScaled (156530810195473941/250000000000000000:ℚ) (5025681400252,5030846319400), powerIntervalFromScaled (667749066410370989/1000000000000000000:ℚ) (5524234564345,5529131038943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6322014844141,6335575824678), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6568337094262,6581250857977)⟩,⟨powerIntervalFromScaled (102676848927723941/250000000000000000:ℚ) (2704533675951,2709818756998), powerIntervalFromScaled (451869226681970989/1000000000000000000:ℚ) (3112052596111,3117480732421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (386802125619,392725744261), powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5132450144233,5148472082288), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5298369036922,5314118801569)⟩,⟨powerIntervalFromScaled (551990830388531291/1000000000000000000:ℚ) (4176121386491,4181569083237), powerIntervalFromScaled (23323294289580621/40000000000000000:ℚ) (4526306289734,4531665985202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4410188699255,4427092407267), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4664756619698,4681408267320)⟩,⟨powerIntervalFromScaled (615261883813431291/1000000000000000000:ℚ) (4898094413424,4903316448556), powerIntervalFromScaled (26212340069492621/40000000000000000:ℚ) (5373659236213,5378644155332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6568337094262,6581250857977), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6819680956762,6831889936202)⟩,⟨powerIntervalFromScaled (400213716925231291/1000000000000000000:ℚ) (2603601927479,2608837902733), powerIntervalFromScaled (17579746489464621/40000000000000000:ℚ) (2987615728657,2993009153320)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (278113917275,282808663556), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5298369036922,5314118801569), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5638657470941,5653773993316)⟩,⟨powerIntervalFromScaled (132605137621963359/250000000000000000:ℚ) (3938529633743,3944012282092), powerIntervalFromScaled (146170839410602397/250000000000000000:ℚ) (4544580975119,4549934939758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4664756619698,4681408267320), powerIntervalFromScaled (157715779/214145600:ℚ) (5196790608883,5212709929521)⟩,⟨powerIntervalFromScaled (143631739216838359/250000000000000000:ℚ) (4429050207342,4434438538346), powerIntervalFromScaled (162011149841202397/250000000000000000:ℚ) (5286357014371,5291390340681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6819680956762,6831889936202), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7337482744144,7348105406691)⟩,⟨powerIntervalFromScaled (90246852287588359/250000000000000000:ℚ) (2237390786145,2242397706911), powerIntervalFromScaled (108138041414602397/250000000000000000:ℚ) (2918532559611,2923903392152)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5638657470941,5653773993316), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5990251608231,6004613257017)⟩,⟨powerIntervalFromScaled (256891105714068081/500000000000000000:ℚ) (3758327195498,3763822147693), powerIntervalFromScaled (560836305378683139/1000000000000000000:ℚ) (4274829570750,4280256745904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5196790608883,5212709929521), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5759534719538,5774402937853)⟩,⟨powerIntervalFromScaled (268401621672268081/500000000000000000:ℚ) (4008369740019,4013844278548), powerIntervalFromScaled (605022991584483139/1000000000000000000:ℚ) (4778783567125,4784054527962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7337482744144,7348105406691), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7875516856890,7884310923756)⟩,⟨powerIntervalFromScaled (162906222377118081/500000000000000000:ℚ) (1924482613778,1929223160636), powerIntervalFromScaled (390953778058383139/1000000000000000000:ℚ) (2515561843158,2520750219145)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (26496178269,27241087235), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5990251608231,6004613257017), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (97590054595219257/200000000000000000:ℚ) (3483958825925,3489447515928), powerIntervalFromScaled (264332419588562769/500000000000000000:ℚ) (3919387346049,3924871895772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5759534719538,5774402937853), powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575)⟩,⟨powerIntervalFromScaled (97590054595219257/200000000000000000:ℚ) (3483958825925,3489447515928), powerIntervalFromScaled (275868264023212769/500000000000000000:ℚ) (4173294493487,4178742727041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7875516856890,7884310923756), powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978)⟩,⟨powerIntervalFromScaled (56111757627159257/200000000000000000:ℚ) (1544828088181,1549141574033), powerIntervalFromScaled (170069157155612769/500000000000000000:ℚ) (2050102305179,2054958287078)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7113311299885,7124642354462)⟩,⟨powerIntervalFromScaled (2076128822769/5000000000000:ℚ) (2748369001380,2753673644418), powerIntervalFromScaled (252908417404831919/500000000000000000:ℚ) (3673017422431,3678513737360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6353196280605,6366677768575), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7634060705725,7643697299759)⟩,⟨powerIntervalFromScaled (3633202700241/10000000000000:ℚ) (2258670262774,2263692812835), powerIntervalFromScaled (252908417404831919/500000000000000000:ℚ) (3673017422431,3678513737360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8433877189488,8440592616978), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9611939284376,9613717167602)⟩,⟨powerIntervalFromScaled (831591416199/5000000000000:ℚ) (716447088125,719272177517), powerIntervalFromScaled (148874371960681919/500000000000000000:ℚ) (1685897356269,1690384193782)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (116785097548,119239000702), powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7113311299885,7124642354462), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7919340865829,7927978287610)⟩,⟨powerIntervalFromScaled (87015477476097603/250000000000000000:ℚ) (2120663476154,2125579206050), powerIntervalFromScaled (118804097125726059/250000000000000000:ℚ) (3351175987974,3356650211494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7634060705725,7643697299759), powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192)⟩,⟨powerIntervalFromScaled (59086169886547603/250000000000000000:ℚ) (1200703817081,1204509519812), powerIntervalFromScaled (105785361979726059/250000000000000000:ℚ) (2825704084951,2831040703485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9611939284376,9613717167602), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371)⟩,⟨powerIntervalFromScaled (13405660582072603/250000000000000000:ℚ) (135768204548,136642466332), powerIntervalFromScaled (56338397513451059/250000000000000000:ℚ) (1119553852294,1123219684567)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (514744385791,521929949644), powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7919340865829,7927978287610), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8339675288054,8346753796063)⟩,⟨powerIntervalFromScaled (351061830034965279/1000000000000000000:ℚ) (2147576725715,2152514313872), powerIntervalFromScaled (430427635155089347/1000000000000000000:ℚ) (2897492241242,2902855710480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9040889913892,9045150591192), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9791983314710,9792945221668)⟩,⟨powerIntervalFromScaled (206442687474465279/1000000000000000000:ℚ) (984258401185,987671123413), powerIntervalFromScaled (318272730348789347/1000000000000000000:ℚ) (1859396169996,1864072136245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10868122439033,10872370963371), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11525997448938,11533685094213)⟩,⟨powerIntervalFromScaled (32368700219965279/1000000000000000000:ℚ) (64662657873,65151153779), powerIntervalFromScaled (135549477834689347/1000000000000000000:ℚ) (530434850566,532765502922)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (829810730289,839519032163), powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8339675288054,8346753796063), powerIntervalFromScaled (355453673/377904000:ℚ) (8771608653891,8776982494690)⟩,⟨powerIntervalFromScaled (343568676774960241/1000000000000000000:ℚ) (2080556690860,2085438898093), powerIntervalFromScaled (216659774862621451/500000000000000000:ℚ) (2926144306391,2931517746864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9791983314710,9792945221668), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10572323930305,10575086722522)⟩,⟨powerIntervalFromScaled (163758253991760241/1000000000000000000:ℚ) (700300624048,703085971172), powerIntervalFromScaled (144044373529821451/500000000000000000:ℚ) (1606137681585,1610528774701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11525997448938,11533685094213), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12204419416124,12215839213342)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (57343666818421451/500000000000000000:ℚ) (414928643749,416904609626)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1225820592973,1237902956758), powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8771608653891,8776982494690), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9215179346559,9218699573051)⟩,⟨powerIntervalFromScaled (344054605143872237/1000000000000000000:ℚ) (2084882298359,2089768176273), powerIntervalFromScaled (222191171097259877/500000000000000000:ℚ) (3036577685824,3041985674525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10572323930305,10575086722522), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11383434706101,11390361688030)⟩,⟨powerIntervalFromScaled (126888393645972237/1000000000000000000:ℚ) (481385731810,483570913246), powerIntervalFromScaled (132155407276559877/500000000000000000:ℚ) (1415166013225,1419303200923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12204419416124,12215839213342), powerIntervalFromScaled (567930197/503872000:ℚ) (12903460195735,12918911817267)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50550632985609877/500000000000000000:ℚ) (344751503074,346489103658)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1704876964211,1719029233066), powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9215179346559,9218699573051), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9441340475868,9443877057234)⟩,⟨powerIntervalFromScaled (375559564653710259/1000000000000000000:ℚ) (2371360191799,2376460582776), powerIntervalFromScaled (430712550788096723/1000000000000000000:ℚ) (2900311082486,2905675551411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11383434706101,11390361688030), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11800934632712,11810112658780)⟩,⟨powerIntervalFromScaled (138936004499110259/1000000000000000000:ℚ) (550022482179,552409293130), powerIntervalFromScaled (213887014833896723/1000000000000000000:ℚ) (1036852574464,1040366799046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12903460195735,12918911817267), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13260734644885,13278316595140)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61884465870496723/1000000000000000000:ℚ) (167590380388,168616540030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1976124673794,1991154354867), powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9441340475868,9443877057234), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755)⟩,⟨powerIntervalFromScaled (191670825981787793/500000000000000000:ℚ) (2443917179496,2449063430477), powerIntervalFromScaled (17647423977626687/40000000000000000:ℚ) (3004532330239,3009930921349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11800934632712,11810112658780), powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245)⟩,⟨powerIntervalFromScaled (63369555357287793/500000000000000000:ℚ) (480553726263,482736377624), powerIntervalFromScaled (8209047350250687/40000000000000000:ℚ) (975747294897,979143201949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13260734644885,13278316595140), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2369847301558687/40000000000000000:ℚ) (157197119842,158174759136)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2268797888291,2284578625575), powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9670424986934,9671939513755), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902437468503,9902891147374)⟩,⟨powerIntervalFromScaled (393250954327287779/1000000000000000000:ℚ) (2537312212181,2542512769568), powerIntervalFromScaled (453788442542522751/1000000000000000000:ℚ) (3131495233580,3136928114531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12226421057551,12237964926245), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12659911265333,12673937373860)⟩,⟨powerIntervalFromScaled (116146331678687779/1000000000000000000:ℚ) (422708462845,424709698972), powerIntervalFromScaled (198188835480822751/1000000000000000000:ℚ) (926977971815,930275354922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13623190004993,13642979633516), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13990834810116,14012910260717)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (58511940736622751/1000000000000000000:ℚ) (154342685981,155306821884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2583091189694,2599481606079), powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9902437468503,9902891147374), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136736122289,10137382465567)⟩,⟨powerIntervalFromScaled (202622181906951343/500000000000000000:ℚ) (2651835333886,2657095491378), powerIntervalFromScaled (29283737264452543/62500000000000000:ℚ) (3282217592939,3287681223408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12659911265333,12673937373860), powerIntervalFromScaled (429003239/377904000:ℚ) (13101422294507,13118048619086)⟩,⟨powerIntervalFromScaled (53588874231001343/500000000000000000:ℚ) (375625173620,377470045560), powerIntervalFromScaled (12049526034265043/62500000000000000:ℚ) (890125872527,893346270755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13990834810116,14012910260717), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14363677501411,14388117704680)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3731253879371293/62500000000000000:ℚ) (158969956799,159955943573)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2919188955986,2936033334352), powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10136736122289,10137382465567), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10373478562978,10375264480244)⟩,⟨powerIntervalFromScaled (209678785676592617/500000000000000000:ℚ) (2788650626233,2793972324255), powerIntervalFromScaled (48552205693999319/100000000000000000:ℚ) (3458511541973,3463998053860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13101422294507,13118048619086), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13550970944679,13570317021384)⟩,⟨powerIntervalFromScaled (49926158619592617/500000000000000000:ℚ) (338511354632,340226781893), powerIntervalFromScaled (18905343971819319/100000000000000000:ℚ) (864874181436,868040515827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14363677501411,14388117704680), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14741726429274,14768611095258)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6282791902779319/100000000000000000:ℚ) (171358284256,172401792109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3277266452893,3294395349510), powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10373478562978,10375264480244), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10613122554990,10616087972662)⟩,⟨powerIntervalFromScaled (435655263360090717/1000000000000000000:ℚ) (2949351383257,2954732592732), powerIntervalFromScaled (126184204710773927/250000000000000000:ℚ) (3661498633896,3666994907655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13550970944679,13570317021384), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14008573783691,14030760689824)⟩,⟨powerIntervalFromScaled (94187991643890717/1000000000000000000:ℚ) (310672849115,312287210639), powerIntervalFromScaled (46746895168248927/250000000000000000:ℚ) (851022064273,854158274787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14741726429274,14768611095258), powerIntervalFromScaled (1040238779/856582400:ℚ) (15124989855422,15154399466452)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16978008053373927/250000000000000000:ℚ) (192116607076,193253531949)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3657490755664,3674721555932), powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10613122554990,10616087972662), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10855672145735,10859857361786)⟩,⟨powerIntervalFromScaled (28384739927929601/62500000000000000:ℚ) (3135221555409,3140655325084), powerIntervalFromScaled (131538720798281881/250000000000000000:ℚ) (3892073434132,3897560455089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14008573783691,14030760689824), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14474247154390,14499397490360)⟩,⟨powerIntervalFromScaled (5637614124342101/62500000000000000:ℚ) (291545333264,293088105279), powerIntervalFromScaled (46652440080756881/250000000000000000:ℚ) (848496420915,851627102770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15124989855422,15154399466452), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15513475954883,15545491758559)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18742038287481881/250000000000000000:ℚ) (222151864858,223418078857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4060021534771,4077158959396), powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10855672145735,10859857361786), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11101131345241,11106577026231)⟩,⟨powerIntervalFromScaled (474876865831490899/1000000000000000000:ℚ) (3347658225699,3353131960497), powerIntervalFromScaled (549791716319694409/1000000000000000000:ℚ) (4151695681319,4157147921857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14474247154390,14499397490360), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14948007181091,14976245052776)⟩,⟨powerIntervalFromScaled (87910063176990899/1000000000000000000:ℚ) (280725628394,282227079680), powerIntervalFromScaled (187934215454194409/1000000000000000000:ℚ) (857360624108,860510660478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15513475954883,15545491758559), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15907192817936,15941896820252)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (84011335404894409/1000000000000000000:ℚ) (262622663600,264053568729)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4485011731333,4501848299561), powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11101131345241,11106577026231), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11349504126886,11356251305053)⟩,⟨powerIntervalFromScaled (497835157425391077/1000000000000000000:ℚ) (3588163408566,3593658144342), powerIntervalFromScaled (287831071709184589/500000000000000000:ℚ) (4441915909124,4447300633461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14948007181091,14976245052776), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15429869775770,15461320777337)⟩,⟨powerIntervalFromScaled (87328210196991077/1000000000000000000:ℚ) (277999505752,279490448265), powerIntervalFromScaled (95487279916684589/500000000000000000:ℚ) (877819730732,881013917326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15907192817936,15941896820252), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16306148451973,16343623410581)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (47527998074434589/500000000000000000:ℚ) (314889148579,316519049362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4932608142184,4948924597562), powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11349504126886,11356251305053), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11600794428113,11608884498515)⟩,⟨powerIntervalFromScaled (65380854716805937/125000000000000000:ℚ) (3858335673180,3863825351338), powerIntervalFromScaled (120756080462569689/200000000000000000:ℚ) (4764368113531,4769644686878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15429869775770,15461320777337), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15919850643976,15954641841160)⟩,⟨powerIntervalFromScaled (11058887933743437/125000000000000000:ℚ) (283362273413,284873850803), powerIntervalFromScaled (39148767484889689/200000000000000000:ℚ) (910221939097,913484595554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16306148451973,16343623410581), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16710350783303,16750680200921)⟩,⟨powerIntervalFromScaled (1108408436730937/125000000000000000:ℚ) (9645191332,9745701055), powerIntervalFromScaled (21623193960829689/200000000000000000:ℚ) (380467011518,382328353385)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5402951930182,5418517633405), powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11600794428113,11608884498515), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11855006151118,11864480868826)⟩,⟨powerIntervalFromScaled (275263699666046979/500000000000000000:ℚ) (4159861865017,4165312610247), powerIntervalFromScaled (79270023826515593/125000000000000000:ℚ) (5120762632899,5125881837461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15919850643976,15954641841160), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16417965290513,16456225204306)⟩,⟨powerIntervalFromScaled (45676482892046979/500000000000000000:ℚ) (297029109674,298592593148), powerIntervalFromScaled (25281821128228093/125000000000000000:ℚ) (955056397296,958410960755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16710350783303,16750680200921), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17119807658900,17163075776842)⟩,⟨powerIntervalFromScaled (10333954265246979/500000000000000000:ℚ) (33446904870,33732763313), powerIntervalFromScaled (15400569386640593/125000000000000000:ℚ) (460989436359,463111963974)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5896179072100,5910752364776), powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11855006151118,11864480868826), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12112143163525,12123044640865)⟩,⟨powerIntervalFromScaled (5802917536951449/10000000000000000:ℚ) (4494509131252,4499878535356), powerIntervalFromScaled (2604744950444449/3906250000000000:ℚ) (5512879367593,5517782727581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16417965290513,16456225204306), powerIntervalFromScaled (548302621/428291200:ℚ) (16924229024865,16966087615634)⟩,⟨powerIntervalFromScaled (959874562182449/10000000000000000:ℚ) (319433828185,321080383775), powerIntervalFromScaled (6578712292946217/31250000000000000:ℚ) (1012947778231,1016416375782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17119807658900,17163075776842), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17534526848085,17580818639928)⟩,⟨powerIntervalFromScaled (345143537888449/10000000000000000:ℚ) (71058273456,71585004729), powerIntervalFromScaled (2192727445868421/15625000000000000:ℚ) (558177636615,560587518638)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6412420753991,6425749296576), powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12112143163525,12123044640865), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12372209299034,12384580002877)⟩,⟨powerIntervalFromScaled (612354275719111079/1000000000000000000:ℚ) (4864117392993,4869353807408), powerIntervalFromScaled (43859793106152317/62500000000000000:ℚ) (5942561423461,5947180540915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16924229024865,16966087615634), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17438656966419,17484245618402)⟩,⟨powerIntervalFromScaled (102387714166611079/1000000000000000000:ℚ) (351216956557,352977352579), powerIntervalFromScaled (13784256472777317/62500000000000000:ℚ) (1084648269325,1088251267938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17534526848085,17580818639928), powerIntervalFromScaled (67647347827/51394944000:ℚ) (17954516044164,18003917209533)⟩,⟨powerIntervalFromScaled (50420555053511079/1000000000000000000:ℚ) (124023281943,124838775987), powerIntervalFromScaled (9969895077652317/62500000000000000:ℚ) (673818968806,676537922595)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6951803722009,6963624808688), powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12372209299034,12384580002877), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12635208358060,12649091107159)⟩,⟨powerIntervalFromScaled (646728843211332921/1000000000000000000:ℚ) (5270592353730,5275634192919), powerIntervalFromScaled (147799689241590549/200000000000000000:ℚ) (6411709228108,6415965131016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17438656966419,17484245618402), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17961264049461,18010715555651)⟩,⟨powerIntervalFromScaled (110566398362132921/1000000000000000000:ℚ) (393205834172,395110070342), powerIntervalFromScaled (46470735893890549/200000000000000000:ℚ) (1171027746096,1174783280710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (17954516044164,18003917209533), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18379782866008,18432379824484)⟩,⟨powerIntervalFromScaled (68399971478832921/1000000000000000000:ℚ) (194148400810,195294282266), powerIntervalFromScaled (36153554338990549/200000000000000000:ℚ) (809751056140,812795493560)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7514450595221,7524491448105), powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12635208358060,12649091107159), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12901144108340,12916582070716)⟩,⟨powerIntervalFromScaled (683428872100876949/1000000000000000000:ℚ) (5715899089962,5720674147456), powerIntervalFromScaled (15571037717457121/20000000000000000:ℚ) (6922275140873,6926077644733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17961264049461,18010715555651), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18492065027983,18545513575376)⟩,⟨powerIntervalFromScaled (120535721634876949/1000000000000000000:ℚ) (446390276939,448467131919), powerIntervalFromScaled (4918926334655121/20000000000000000:ℚ) (1273062906818,1276986389117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18379782866008,18432379824484), powerIntervalFromScaled (23047498903/17131648000:ℚ) (18810334859581,18866214744723)⟩,⟨powerIntervalFromScaled (88465604700176949/1000000000000000000:ℚ) (283336393398,284847871574), powerIntervalFromScaled (4081888701561121/20000000000000000:ℚ) (967850402855,971230608915)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8100480145741,8108458190450), powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12901144108340,12916582070716), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13170020285537,13187056975906)⟩,⟨powerIntervalFromScaled (722467347964466829/1000000000000000000:ℚ) (6202056236632,6206481015061), powerIntervalFromScaled (801199750745307/976562500000000:ℚ) (7476258556352,7479505639990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18492065027983,18545513575376), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19031074480296,19088655635488)⟩,⟨powerIntervalFromScaled (132307482006266829/1000000000000000000:ℚ) (511897155371,514173662308), powerIntervalFromScaled (8166764149965449/31250000000000000:ℚ) (1391826063082,1395929674886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23047498903/17131648000:ℚ) (18810334859581,18866214744723), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19246179499427,19305430152909)⟩,⟨powerIntervalFromScaled (110630030264166829/1000000000000000000:ℚ) (393538413377,395443761042), powerIntervalFromScaled (7172170926221699/31250000000000000:ℚ) (1150024251473,1153743601103)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8710007550659,8715630675072), powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13170020285537,13187056975906), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13441840593820,13460519871061)⟩,⟨powerIntervalFromScaled (763856854374164771/1000000000000000000:ℚ) (6731130755916,6735109812023), powerIntervalFromScaled (864639609851286341/1000000000000000000:ℚ) (8075701486041,8078278682259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19031074480296,19088655635488), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19578306813466,19640157508591)⟩,⟨powerIntervalFromScaled (145893090621164771/1000000000000000000:ℚ) (590966365860,593467233044), powerIntervalFromScaled (278534190375386341/1000000000000000000:ℚ) (1528474143719,1532766319652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19246179499427,19305430152909), powerIntervalFromScaled (4155155623/3023232000:ℚ) (19687324190104,19750034155965)⟩,⟨powerIntervalFromScaled (134905425883764771/1000000000000000000:ℚ) (526735420992,529055346528), powerIntervalFromScaled (257023688462286341/1000000000000000000:ℚ) (1358204739819,1362258954140)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9343144619453,9346111417189), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13441840593820,13460519871061), powerIntervalFromScaled (232871063/200761500:ℚ) (13716608706429,13736974771101)⟩,⟨powerIntervalFromScaled (807609598480995357/1000000000000000000:ℚ) (7305233261510,7308658566796), powerIntervalFromScaled (455597970309112769/500000000000000000:ℚ) (8722684592654,8724464394030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19578306813466,19640157508591), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (161303596933795357/1000000000000000000:ℚ) (684929630054,687676626094), powerIntervalFromScaled (148774659326812769/500000000000000000:ℚ) (1684238312613,1688723216978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4155155623/3023232000:ℚ) (19687324190104,19750034155965), powerIntervalFromScaled (371798021/267682000:ℚ) (20133776267581,20200034786573)⟩,⟨powerIntervalFromScaled (161303596933795357/1000000000000000000:ℚ) (684929630054,687676626094), powerIntervalFromScaled (143323790494912769/500000000000000000:ℚ) (1594344676220,1598721117390)⟩⟩]))

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB3T18Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB3T18Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB3T18Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB3T18Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB3T18Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB3T18Pack4Fast.wy smallRowParametersB3T18Pack4Fast.wz smallRowParametersB3T18Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7859540273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4593452273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-140067/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8565463273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3223127273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-71387/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8677738273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5324530273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-355249/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((313/100:ℚ)):ℝ)≤p → p≤(((157/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9265734273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5765526273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-30807/62500:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB3T15Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB3T16Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB3T17Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB3T18Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
