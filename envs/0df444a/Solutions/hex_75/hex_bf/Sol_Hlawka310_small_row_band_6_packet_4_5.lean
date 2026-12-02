-- Prove2me | solution 1 for Hlawka310.small_row_band_6_packet_4_5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:17:02.170148+00:00
-- url     : https://prove2.me/submissions/161ba81b-3c36-4278-95f9-628c9d660adf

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

def smallRowParametersB6T4Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(5458139273129/8000000000000:ℚ),(4521179273129/8000000000000:ℚ),(153269/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (559686231/4282912000:ℚ) (120827523324,123311567630)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106582072298699511/200000000000000000:ℚ) (3982035857455,3987386567934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20157456407,20742336930), powerIntervalFromScaled (2414697937/12848736000:ℚ) (265818509997,270299470697)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105142907336139511/200000000000000000:ℚ) (3903620338555,3908979056510)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (120827523324,123311567630), powerIntervalFromScaled (6508454567/25697472000:ℚ) (507907730523,514930893421)⟩,⟨powerIntervalFromScaled (94081393794512221/200000000000000000:ℚ) (3317731396192,3323073827831), powerIntervalFromScaled (14178609528009139/20000000000000000:ℚ) (6045589687553,6050028228645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943), powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770)⟩,⟨powerIntervalFromScaled (84137077027532221/200000000000000000:ℚ) (2817498151157,2822707747351), powerIntervalFromScaled (13589362035093139/20000000000000000:ℚ) (5681585806869,5686272028348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/12848736000:ℚ) (265818509997,270299470697), powerIntervalFromScaled (1595946611/5139494400:ℚ) (790410274209,799708288440)⟩,⟨powerIntervalFromScaled (88385845894132221/200000000000000000:ℚ) (3028057897098,3033337987679), powerIntervalFromScaled (13888627554663139/20000000000000000:ℚ) (5865561386811,5870126541269)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (507907730523,514930893421), powerIntervalFromScaled (1077816421/3426329600:ℚ) (812910957358,822367277104)⟩,⟨powerIntervalFromScaled (63686060657804209/100000000000000000:ℚ) (5168020105504,5172997397938), powerIntervalFromScaled (753338641626759183/1000000000000000000:ℚ) (6607562561788,6611556618876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1399305871152,1412045017505)⟩,⟨powerIntervalFromScaled (57789283253794209/100000000000000000:ℚ) (4483234257305,4488482370596), powerIntervalFromScaled (703982373466959183/1000000000000000000:ℚ) (5983958014638,5988440792484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/5139494400:ℚ) (790410274209,799708288440), powerIntervalFromScaled (19109803291/51394944000:ℚ) (1168500030759,1180117824418)⟩,⟨powerIntervalFromScaled (60108555184664209/100000000000000000:ℚ) (4748888561383,4754048534943), powerIntervalFromScaled (725088387258159183/1000000000000000000:ℚ) (6248231760534,6252518448200)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (812910957358,822367277104), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1196245480243,1208008488143)⟩,⟨powerIntervalFromScaled (340730774172628563/500000000000000000:ℚ) (5705988239336,5710658895954), powerIntervalFromScaled (159162830696635673/200000000000000000:ℚ) (7159639088265,7163128560716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1399305871152,1412045017505), powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000)⟩,⟨powerIntervalFromScaled (306924637079778563/500000000000000000:ℚ) (4897136223189,4902237511170), powerIntervalFromScaled (147434932420755673/200000000000000000:ℚ) (6401185298242,6405351007422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/51394944000:ℚ) (1168500030759,1180117824418), powerIntervalFromScaled (927505853/2141456000:ℚ) (1627190059291,1640862566351)⟩,⟨powerIntervalFromScaled (319088070262228563/500000000000000000:ℚ) (5183645202980,5188614701111), powerIntervalFromScaled (152051049228615673/200000000000000000:ℚ) (6696502706137,6700419874670)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1196245480243,1208008488143), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1418055735201,1430877808118)⟩,⟨powerIntervalFromScaled (732274513629388151/1000000000000000000:ℚ) (6339032167900,6343247686690), powerIntervalFromScaled (395114060190595103/500000000000000000:ℚ) (7086236869350,7089797113059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000), powerIntervalFromScaled (296642737/604646400:ℚ) (2132499697830,2147739753764)⟩,⟨powerIntervalFromScaled (660588319064788151/1000000000000000000:ℚ) (5452121948834,5456946968453), powerIntervalFromScaled (361444938993795103/500000000000000000:ℚ) (6220535398704,6224843413209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1627190059291,1640862566351), powerIntervalFromScaled (381364945/822319104:ℚ) (1887434317763,1901992689379)⟩,⟨powerIntervalFromScaled (685163025503288151/1000000000000000000:ℚ) (5751386906398,5756028201710), powerIntervalFromScaled (373566831238195103/500000000000000000:ℚ) (6528094130344,6532155412775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1418055735201,1430877808118), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1660329146621,1674124557468)⟩,⟨powerIntervalFromScaled (185195855408950783/250000000000000000:ℚ) (6447081073048,6451209436377), powerIntervalFromScaled (99792070772271823/125000000000000000:ℚ) (7192862734428,7196319812961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2132499697830,2147739753764), powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178)⟩,⟨powerIntervalFromScaled (166299763441200783/250000000000000000:ℚ) (5507883953506,5512676516316), powerIntervalFromScaled (90861521239409323/125000000000000000:ℚ) (6270984496352,6275253529998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381364945/822319104:ℚ) (1887434317763,1901992689379), powerIntervalFromScaled (25410477653/51394944000:ℚ) (2168605608056,2183934717428)⟩,⟨powerIntervalFromScaled (172450601409950783/250000000000000000:ℚ) (5808449475202,5813053125383), powerIntervalFromScaled (93924838490246823/125000000000000000:ℚ) (6582684749687,6586700002390)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1660329146621,1674124557468), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1923320327156,1937987282892)⟩,⟨powerIntervalFromScaled (744786567250809201/1000000000000000000:ℚ) (6498113825998,6502200104618), powerIntervalFromScaled (801969427596964319/1000000000000000000:ℚ) (7240797959624,7244207906342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010)⟩,⟨powerIntervalFromScaled (665486513239009201/1000000000000000000:ℚ) (5511366416861,5516156925285), powerIntervalFromScaled (726591842568664319/1000000000000000000:ℚ) (6267194381192,6271466363980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25410477653/51394944000:ℚ) (2168605608056,2183934717428), powerIntervalFromScaled (1058260637/2015488000:ℚ) (2470932966863,2486902961287)⟩,⟨powerIntervalFromScaled (689894999411309201/1000000000000000000:ℚ) (5809590155948,5814193045247), powerIntervalFromScaled (751141781453464319/1000000000000000000:ℚ) (6579392138770,6583410186487)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1923320327156,1937987282892), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2062660653173,2077720396322)⟩,⟨powerIntervalFromScaled (379392679767499379/500000000000000000:ℚ) (6677570060396,6681503741135), powerIntervalFromScaled (15773977420013881/20000000000000000:ℚ) (7066183831616,7069763217429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2872036305711,2888595605359)⟩,⟨powerIntervalFromScaled (338848919315649379/500000000000000000:ℚ) (5659943202070,5664643100290), powerIntervalFromScaled (14191364466173881/20000000000000000:ℚ) (6053547746062,6057980508233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1058260637/2015488000:ℚ) (2470932966863,2486902961287), powerIntervalFromScaled (22218584431/41115955200:ℚ) (2630098564538,2646335874285)⟩,⟨powerIntervalFromScaled (350961905869349379/500000000000000000:ℚ) (5958376293835,5962877162092), powerIntervalFromScaled (14678752140599881/20000000000000000:ℚ) (6360105207110,6364303937000)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2062660653173,2077720396322), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2207269459186,2222690853064)⟩,⟨powerIntervalFromScaled (757376712409891451/1000000000000000000:ℚ) (6659442125950,6663391543767), powerIntervalFromScaled (157439529324051719/200000000000000000:ℚ) (7046515786645,7050113866521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2872036305711,2888595605359), powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888)⟩,⟨powerIntervalFromScaled (674549613327491451/1000000000000000000:ℚ) (5621518770278,5626242652828), powerIntervalFromScaled (141252016273291719/200000000000000000:ℚ) (6012303445757,6016765992699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22218584431/41115955200:ℚ) (2630098564538,2646335874285), powerIntervalFromScaled (14280407417/25697472000:ℚ) (2794633921398,2811100835762)⟩,⟨powerIntervalFromScaled (698535714140091451/1000000000000000000:ℚ) (5916348049110,5920878290319), powerIntervalFromScaled (146090771096751719/200000000000000000:ℚ) (6315988020627,6320221781840)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2207269459186,2222690853064), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2512403984574,2528448068552)⟩,⟨powerIntervalFromScaled (739295896763582913/1000000000000000000:ℚ) (6428150339001,6432294164339), powerIntervalFromScaled (795831751931279593/1000000000000000000:ℚ) (7159870715380,7163359962765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408)⟩,⟨powerIntervalFromScaled (653136048177982913/1000000000000000000:ℚ) (5362375199387,5367250707783), powerIntervalFromScaled (713134711684479593/1000000000000000000:ℚ) (6098112807432,6102512926525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/25697472000:ℚ) (2794633921398,2811100835762), powerIntervalFromScaled (60271966849/102789888000:ℚ) (3139915692833,3156722004874)⟩,⟨powerIntervalFromScaled (676468503131382913/1000000000000000000:ℚ) (5644929172489,5649638487784), powerIntervalFromScaled (737095305710079593/1000000000000000000:ℚ) (6400177219557,6404343743651)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2512403984574,2528448068552), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2838940006569,2855460996577)⟩,⟨powerIntervalFromScaled (364909767160690517/500000000000000000:ℚ) (6307965631546,6312205714791), powerIntervalFromScaled (98260210450927113/125000000000000000:ℚ) (7031906426417,7035518340424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766)⟩,⟨powerIntervalFromScaled (320263228251240517/500000000000000000:ℚ) (5211597926627,5216553309911), powerIntervalFromScaled (87501367360452113/125000000000000000:ℚ) (5934636157920,5939153671115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/102789888000:ℚ) (3139915692833,3156722004874), powerIntervalFromScaled (2114076801/3426329600:ℚ) (3506976215523,3523951351176)⟩,⟨powerIntervalFromScaled (331485249430740517/500000000000000000:ℚ) (5480909497509,5485717864317), powerIntervalFromScaled (90416314097689613/125000000000000000:ℚ) (6226083303610,6230387060466)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2838940006569,2855460996577), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3557031141540,3574015139528)⟩,⟨powerIntervalFromScaled (339431658072421109/500000000000000000:ℚ) (5674188974570,5678879883912), powerIntervalFromScaled (788113393907330903/1000000000000000000:ℚ) (7058511236020,7062097923974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766), powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988)⟩,⟨powerIntervalFromScaled (291960709999421109/500000000000000000:ℚ) (4551820743483,4557048245518), powerIntervalFromScaled (698867197726830903/1000000000000000000:ℚ) (5920455838416,5924983227883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2114076801/3426329600:ℚ) (3506976215523,3523951351176), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4307183925109,4323935052196)⟩,⟨powerIntervalFromScaled (301935662439021109/500000000000000000:ℚ) (4781121509857,4786269290421), powerIntervalFromScaled (721309773011930903/1000000000000000000:ℚ) (6200653630332,6204976843508)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3557031141540,3574015139528), powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905)⟩,⟨powerIntervalFromScaled (67580847613628469/200000000000000000:ℚ) (2044760964626,2049499658391), powerIntervalFromScaled (385993442923112769/500000000000000000:ℚ) (6848216467799,6851998520264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (338502443135612769/500000000000000000:ℚ) (5651478535469,5656183750031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4307183925109,4323935052196), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (348485803744662769/500000000000000000:ℚ) (5896977606532,5901521239181)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12563227230475,12576506419480)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90375262535631531/200000000000000000:ℚ) (3128285755197,3133591802618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14003017742942,14024861822248)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12563227230475,12576506419480), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19324308078704,19383335280247)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (754960922588930903/1000000000000000000:ℚ) (6628389565494,6632365773234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745), powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (844815839059830903/1000000000000000000:ℚ) (7813679406160,7816491126442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14003017742942,14024861822248), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21129122142500,21202424943242)⟩,⟨powerIntervalFromScaled (20284068735388151/1000000000000000000:ℚ) (33375714407,33654427277), powerIntervalFromScaled (936869888888430903/1000000000000000000:ℚ) (9090082752153,9091347501691)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19324308078704,19383335280247), powerIntervalFromScaled (24291105191/17131648000:ℚ) (21259838720034,21334204165064)⟩,⟨powerIntervalFromScaled (239656602514978563/500000000000000000:ℚ) (3410028449062,3415382832712), powerIntervalFromScaled (151029133145075673/200000000000000000:ℚ) (6630762631373,6634736799270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956), powerIntervalFromScaled (296642737/205579776:ℚ) (22079396318855,22160508843426)⟩,⟨powerIntervalFromScaled (284236146769578563/500000000000000000:ℚ) (4376720313514,4381997394544), powerIntervalFromScaled (167555226712315673/200000000000000000:ℚ) (7718609823056,7721525178868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21129122142500,21202424943242), powerIntervalFromScaled (75815872549/51394944000:ℚ) (23157615519587,23247820117647)⟩,⟨powerIntervalFromScaled (329897305704778563/500000000000000000:ℚ) (5442541017244,5447371530093), powerIntervalFromScaled (189301452196735673/200000000000000000:ℚ) (9227206139933,9228288471633)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (24291105191/17131648000:ℚ) (21259838720034,21334204165064), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23294918987081,23386298452952)⟩,⟨powerIntervalFromScaled (58970120629184209/100000000000000000:ℚ) (4617885227166,4623091450971), powerIntervalFromScaled (887379259974259183/1000000000000000000:ℚ) (8396258284981,8398398873025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22079396318855,22160508843426), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272)⟩,⟨powerIntervalFromScaled (67165696617394209/100000000000000000:ℚ) (5586286801669,5591032339499), powerIntervalFromScaled (961664700006259183/1000000000000000000:ℚ) (9444180192581,9444967833499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75815872549/51394944000:ℚ) (23157615519587,23247820117647), powerIntervalFromScaled (2632206991/1713164800:ℚ) (25286291192784,25395124356588)⟩,⟨powerIntervalFromScaled (77947888624714209/100000000000000000:ℚ) (6945664155535,6949356831347), powerIntervalFromScaled (1088261850337859183/1000000000000000000:ℚ) (11315174121138,11317216159132)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23294918987081,23386298452952), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25430225439717,25540349242231)⟩,⟨powerIntervalFromScaled (699807620919582113/1000000000000000000:ℚ) (5932114598809,5936633871826), powerIntervalFromScaled (20393363059119139/20000000000000000:ℚ) (10288615688847,10289043231818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261)⟩,⟨powerIntervalFromScaled (773456472605682113/1000000000000000000:ℚ) (6867296863924,6871061574481), powerIntervalFromScaled (21689502207179139/20000000000000000:ℚ) (11257703711414,11259651643778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2632206991/1713164800:ℚ) (25286291192784,25395124356588), powerIntervalFromScaled (82116546911/51394944000:ℚ) (27515804030064,27645045592554)⟩,⟨powerIntervalFromScaled (898944841489882113/1000000000000000000:ℚ) (8556835003934,8558780075743), powerIntervalFromScaled (24602755759765139/20000000000000000:ℚ) (13533405820180,13539387519634)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25430225439717,25540349242231), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26535668529108,26655829978198)⟩,⟨powerIntervalFromScaled (431374528960112461/500000000000000000:ℚ) (8057519940854,8060058194771), powerIntervalFromScaled (1037776140225237637/1000000000000000000:ℚ) (10556616209720,10557451368957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609)⟩,⟨powerIntervalFromScaled (463487748879212461/500000000000000000:ℚ) (8949980240685,8951428259341), powerIntervalFromScaled (1097414947166337637/1000000000000000000:ℚ) (11454468947667,11456740843161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82116546911/51394944000:ℚ) (27515804030064,27645045592554), powerIntervalFromScaled (55794477001/34263296000:ℚ) (28668573082920,28808702458308)⟩,⟨powerIntervalFromScaled (535653458477462461/500000000000000000:ℚ) (11058573797494,11060198995958), powerIntervalFromScaled (1253063388236237637/1000000000000000000:ℚ) (13903428502097,13910121723880)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26535668529108,26655829978198), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27666411471550,27797062890515)⟩,⟨powerIntervalFromScaled (184017382245092221/200000000000000000:ℚ) (8852846848060,8854420055625), powerIntervalFromScaled (8810037232914621/8000000000000000:ℚ) (11513062720000,11515432046231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309)⟩,⟨powerIntervalFromScaled (195836050988252221/200000000000000000:ℚ) (9696888269221,9697323545229), powerIntervalFromScaled (9243499027949821/8000000000000000:ℚ) (12349853634481,12353660958627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55794477001/34263296000:ℚ) (28668573082920,28808702458308), powerIntervalFromScaled (21316721023/12848736000:ℚ) (29846787298990,29998268680817)⟩,⟨powerIntervalFromScaled (226675473321332221/200000000000000000:ℚ) (12006928522092,12010136177410), powerIntervalFromScaled (10571001865156221/8000000000000000:ℚ) (15024450166435,15033385466950)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27666411471550,27797062890515), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28822532595453,28964132699169)⟩,⟨powerIntervalFromScaled (244329903711176307/250000000000000000:ℚ) (9669943509520,9670416817336), powerIntervalFromScaled (232934714580919511/200000000000000000:ℚ) (12494333065485,12498397232888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828)⟩,⟨powerIntervalFromScaled (257749189632201307/250000000000000000:ℚ) (10456026003289,10456706989129), powerIntervalFromScaled (242622165594099511/200000000000000000:ℚ) (13260634182225,13266100821815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21316721023/12848736000:ℚ) (29846787298990,29998268680817), powerIntervalFromScaled (34736821073/20557977600:ℚ) (31050522708052,31213826523034)⟩,⟨powerIntervalFromScaled (298839299397176307/250000000000000000:ℚ) (12978094349754,12983036143572), powerIntervalFromScaled (277928591058219511/200000000000000000:ℚ) (16171758724897,16183115471910)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28822532595453,28964132699169), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30004108980120,30157122789074)⟩,⟨powerIntervalFromScaled (1034437729807501519/1000000000000000000:ℚ) (10507044021076,10507803025572), powerIntervalFromScaled (61401101819181549/50000000000000000:ℚ) (13499416274817,13505333351559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053)⟩,⟨powerIntervalFromScaled (1082414224022401519/1000000000000000000:ℚ) (11226464970394,11228361930402), powerIntervalFromScaled (63521150549076549/50000000000000000:ℚ) (14185701517333,14192947236838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34736821073/20557977600:ℚ) (31050522708052,31213826523034), powerIntervalFromScaled (29472407091/17131648000:ℚ) (32279854168968,32455456995975)⟩,⟨powerIntervalFromScaled (1257236741067401519/1000000000000000000:ℚ) (13971125038545,13977950005825), powerIntervalFromScaled (72892772853686549/50000000000000000:ℚ) (17344385656702,17358340431593)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30004108980120,30157122789074), powerIntervalFromScaled (345048994369/205579776000:ℚ) (30604466651557,30763363643477)⟩,⟨powerIntervalFromScaled (1122348476869243977/1000000000000000000:ℚ) (11836629502977,11839544658285), powerIntervalFromScaled (38437954605663071/31250000000000000:ℚ) (13531425220625,13537403151029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30993359685058,31156097073623)⟩,⟨powerIntervalFromScaled (1164338554960043977/1000000000000000000:ℚ) (12489083206128,12493137997810), powerIntervalFromScaled (39665246574869321/31250000000000000:ℚ) (14167189465387,14174398697305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29472407091/17131648000:ℚ) (32279854168968,32455456995975), powerIntervalFromScaled (356819222273/205579776000:ℚ) (32904141501684,33086074452777)⟩,⟨powerIntervalFromScaled (1349922995754043977/1000000000000000000:ℚ) (15500982426934,15510908439884), powerIntervalFromScaled (45696425884725571/31250000000000000:ℚ) (17421434888500,17435564522202)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (345048994369/205579776000:ℚ) (30604466651557,30763363643477), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31211216498580,31376115255604)⟩,⟨powerIntervalFromScaled (575734015278396059/500000000000000000:ℚ) (12287925217774,12291623206315), powerIntervalFromScaled (3940509084288809/3125000000000000:ℚ) (14031655272284,14038598445120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30993359685058,31156097073623), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216)⟩,⟨powerIntervalFromScaled (595178666953446059/500000000000000000:ℚ) (12898871247697,12903667483973), powerIntervalFromScaled (4053235607917559/3125000000000000:ℚ) (14621884905558,14630000481062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (356819222273/205579776000:ℚ) (32904141501684,33086074452777), powerIntervalFromScaled (179984779727/102789888000:ℚ) (33534855408486,33723239899970)⟩,⟨powerIntervalFromScaled (690717757784746059/500000000000000000:ℚ) (16032420842703,16043476980620), powerIntervalFromScaled (73031023994581/48828125000000:ℚ) (18005597857630,18021069287921)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31211216498580,31376115255604), powerIntervalFromScaled (351349668731/205579776000:ℚ) (31824367823496,31995387692966)⟩,⟨powerIntervalFromScaled (59027773744415249/50000000000000000:ℚ) (12744005158829,12748518917928), powerIntervalFromScaled (645943204789813263/500000000000000000:ℚ) (14537167047230,14545112166730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428)⟩,⟨powerIntervalFromScaled (60813604005300249/50000000000000000:ℚ) (13311144842607,13316706244333), powerIntervalFromScaled (662342323862913263/500000000000000000:ℚ) (15079451543985,15088500076511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179984779727/102789888000:ℚ) (33534855408486,33723239899970), powerIntervalFromScaled (24207993109/13705318400:ℚ) (34172004934368,34366963129854)⟩,⟨powerIntervalFromScaled (70645968293945249/50000000000000000:ℚ) (16568984543915,16581207864757), powerIntervalFromScaled (764521976634213263/500000000000000000:ℚ) (18595425947228,18612280336599)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (31824367823496,31995387692966), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32443929858181,32621190947755)⟩,⟨powerIntervalFromScaled (120960976618173411/100000000000000000:ℚ) (13204764773492,13210126925437), powerIntervalFromScaled (661391949905533191/500000000000000000:ℚ) (15047853991127,15056837437430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428), powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210)⟩,⟨powerIntervalFromScaled (124208159266883411/100000000000000000:ℚ) (13725787798766,13732137610157), powerIntervalFromScaled (676117163078283191/500000000000000000:ℚ) (15539769145394,15549776748651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24207993109/13705318400:ℚ) (34172004934368,34366963129854), powerIntervalFromScaled (45783779227/25697472000:ℚ) (34815599058072,35017253863856)⟩,⟨powerIntervalFromScaled (144437347726893411/100000000000000000:ℚ) (17110572087231,17123999311985), powerIntervalFromScaled (781195095710583191/500000000000000000:ℚ) (19190815167066,19209093332997)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32443929858181,32621190947755), powerIntervalFromScaled (119216781031/68526592000:ℚ) (33069911765237,33253534938071)⟩,⟨powerIntervalFromScaled (154828735454440439/125000000000000000:ℚ) (13670102244303,13676345096358), powerIntervalFromScaled (67682712386783587/50000000000000000:ℚ) (15563612180521,15573670009446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766)⟩,⟨powerIntervalFromScaled (158473086893377939/125000000000000000:ℚ) (14142686427132,14149847417562), powerIntervalFromScaled (68984156655258587/50000000000000000:ℚ) (16002719920904,16013712210367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45783779227/25697472000:ℚ) (34815599058072,35017253863856), powerIntervalFromScaled (369420570997/205579776000:ℚ) (35465646693141,35674121753646)⟩,⟨powerIntervalFromScaled (184474600453077939/125000000000000000:ℚ) (17657084355540,17671751868525), powerIntervalFromScaled (79785646464658587/50000000000000000:ℚ) (19791663795784,19811406210723)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (33069911765237,33253534938071), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33702322639121,33892429509125)⟩,⟨powerIntervalFromScaled (253522965693591129/200000000000000000:ℚ) (14139918333833,14147073878355), powerIntervalFromScaled (1384496347917756849/1000000000000000000:ℚ) (16084340179064,16095508121985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428)⟩,⟨powerIntervalFromScaled (258676046928111129/200000000000000000:ℚ) (14561729424128,14569723890012), powerIntervalFromScaled (1407029797948056849/1000000000000000000:ℚ) (16468188416829,16480190511309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (369420570997/205579776000:ℚ) (35465646693141,35674121753646), powerIntervalFromScaled (62095151363/34263296000:ℚ) (36122156688948,36337576382237)⟩,⟨powerIntervalFromScaled (301437664251671129/200000000000000000:ℚ) (18208424440436,18224368289668), powerIntervalFromScaled (1629011035228956849/1000000000000000000:ℚ) (20397872269694,20419119061118)⟩⟩])

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33702322639121,33892429509125), powerIntervalFromScaled (241583899243/137053184000:ℚ) (34020941762279,34214336319416)⟩,⟨powerIntervalFromScaled (1313794767208240689/1000000000000000000:ℚ) (14898704562527,14907382097681), powerIntervalFromScaled (1382954307003557179/1000000000000000000:ℚ) (16058176707494,16069288278326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34226394090057,34421916027253)⟩,⟨powerIntervalFromScaled (1336098225057940689/1000000000000000000:ℚ) (15269626956061,15279069260898), powerIntervalFromScaled (1403712277787257179/1000000000000000000:ℚ) (16411496710941,16423374775422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62095151363/34263296000:ℚ) (36122156688948,36337576382237), powerIntervalFromScaled (748292153537/411159552000:ℚ) (36452837820257,36671776699763)⟩,⟨powerIntervalFromScaled (1555778172190940689/1000000000000000000:ℚ) (19072289191256,19090281738600), powerIntervalFromScaled (1628698345038257179/1000000000000000000:ℚ) (20392152804544,20413385277945)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (241583899243/137053184000:ℚ) (34020941762279,34214336319416), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34341171507245,34537884434411)⟩,⟨powerIntervalFromScaled (1328425535417988091/1000000000000000000:ℚ) (15141700145121,15150877183719), powerIntervalFromScaled (699092555157235337/500000000000000000:ℚ) (16317182363413,16328854722725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34226394090057,34421916027253), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520)⟩,⟨powerIntervalFromScaled (1348970768195788091/1000000000000000000:ℚ) (15485011875898,15494904335051), powerIntervalFromScaled (708574533512685337/500000000000000000:ℚ) (16641492727286,16653875743728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748292153537/411159552000:ℚ) (36452837820257,36671776699763), powerIntervalFromScaled (22101249727/12092928000:ℚ) (36785137831697,37007627265048)⟩,⟨powerIntervalFromScaled (1571615141215788091/1000000000000000000:ℚ) (19356566592176,19375245974270), powerIntervalFromScaled (822579696689085337/500000000000000000:ℚ) (20693930968506,20715922100187)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34341171507245,34537884434411), powerIntervalFromScaled (731052372091/411159552000:ℚ) (34663012992144,34863075064777)⟩,⟨powerIntervalFromScaled (1343047138705930963/1000000000000000000:ℚ) (15385778805630,15395463319353), powerIntervalFromScaled (353352016286269357/250000000000000000:ℚ) (16577357028145,16589598765280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34832754862346,35034588940781)⟩,⟨powerIntervalFromScaled (1361815954096930963/1000000000000000000:ℚ) (15700885274392,15711233308273), powerIntervalFromScaled (357639863186369357/250000000000000000:ℚ) (16872040985554,16884934835823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22101249727/12092928000:ℚ) (36785137831697,37007627265048), powerIntervalFromScaled (251530942633/137053184000:ℚ) (37119057811833,37345129257129)⟩,⟨powerIntervalFromScaled (1587443771151130963/1000000000000000000:ℚ) (19642016452859,19661391652591), powerIntervalFromScaled (415403371095069357/250000000000000000:ℚ) (20996975414388,21019734871835)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (731052372091/411159552000:ℚ) (34663012992144,34863075064777), powerIntervalFromScaled (30591779553/17131648000:ℚ) (34986467331046,35189909416843)⟩,⟨powerIntervalFromScaled (678829729441642527/500000000000000000:ℚ) (15630928973657,15641128894555), powerIntervalFromScaled (17857788036854617/12500000000000000:ℚ) (16838688899423,16851508563531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34832754862346,35034588940781), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190)⟩,⟨powerIntervalFromScaled (687316822951742527/500000000000000000:ℚ) (15917233994933,15928042965016), powerIntervalFromScaled (18049291078538367/12500000000000000:ℚ) (17103127921164,17116538426237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (251530942633/137053184000:ℚ) (37119057811833,37345129257129), powerIntervalFromScaled (18943579127/10278988800:ℚ) (37454598845406,37684283850948)⟩,⟨powerIntervalFromScaled (801631970426092527/500000000000000000:ℚ) (19928627367247,19948707325292), powerIntervalFromScaled (20975756079485867/12500000000000000:ℚ) (21301274479749,21324811887729)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (34986467331046,35189909416843), powerIntervalFromScaled (737353046453/411159552000:ℚ) (35311535633995,35518388692626)⟩,⟨powerIntervalFromScaled (686131189486718709/500000000000000000:ℚ) (15877139209151,15887862429669), powerIntervalFromScaled (360957479123147973/250000000000000000:ℚ) (17101166303228,17114572403275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35444837864897,35653093731527)⟩,⟨powerIntervalFromScaled (693711854028968709/500000000000000000:ℚ) (16134045006338,16145320215286), powerIntervalFromScaled (364325105095672973/250000000000000000:ℚ) (17334740093873,17348673013954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18943579127/10278988800:ℚ) (37454598845406,37684283850948), powerIntervalFromScaled (760893502261/411159552000:ℚ) (37791762013358,38025092217382)⟩,⟨powerIntervalFromScaled (809537765204718709/500000000000000000:ℚ) (20216388043733,20237181658586), powerIntervalFromScaled (423625067242047973/250000000000000000:ℚ) (21606816615353,21631141555930)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (737353046453/411159552000:ℚ) (35311535633995,35518388692626), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35638219007041,35848514089873)⟩,⟨powerIntervalFromScaled (138685578319048831/100000000000000000:ℚ) (16124398199114,16135652572119), powerIntervalFromScaled (729514279919471617/500000000000000000:ℚ) (17364777690620,17378778695401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35444837864897,35653093731527), powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228)⟩,⟨powerIntervalFromScaled (140018600628068831/100000000000000000:ℚ) (16351305400238,16363052092036), powerIntervalFromScaled (735315354587221617/500000000000000000:ℚ) (17566864185250,17581325219880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (760893502261/411159552000:ℚ) (37791762013358,38025092217382), powerIntervalFromScaled (127340639907/68526592000:ℚ) (38130548392863,38367555523275)⟩,⟨powerIntervalFromScaled (163487842112678831/100000000000000000:ℚ) (20505287302558,20526803430570), powerIntervalFromScaled (855466351589571617/500000000000000000:ℚ) (21913590382639,21938712395192)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35638219007041,35848514089873), powerIntervalFromScaled (49576914721/27410636800:ℚ) (35966518552270,36180286802092)⟩,⟨powerIntervalFromScaled (700719778459046541/500000000000000000:ℚ) (16372694754431,16384488093240), powerIntervalFromScaled (294843769663724949/200000000000000000:ℚ) (17629511634668,17644115972819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36062650486103,36277438400405)⟩,⟨powerIntervalFromScaled (706460203774096541/500000000000000000:ℚ) (16569002388562,16581225748649), powerIntervalFromScaled (296786801629984949/200000000000000000:ℚ) (17799486996215,17814481784392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127340639907/68526592000:ℚ) (38130548392863,38367555523275), powerIntervalFromScaled (767194176623/411159552000:ℚ) (38470959057354,38711674931467)⟩,⟨powerIntervalFromScaled (825336247750146541/500000000000000000:ℚ) (20795314073294,20817561528711), powerIntervalFromScaled (345471532251224949/200000000000000000:ℚ) (22221584451266,22247513032508)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (49576914721/27410636800:ℚ) (35966518552270,36180286802092), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36296435367840,36513708018580)⟩,⟨powerIntervalFromScaled (1416013586689006231/1000000000000000000:ℚ) (16622017806815,16634357885227), powerIntervalFromScaled (59576026340379141/40000000000000000:ℚ) (17895356827476,17910572887489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36062650486103,36277438400405), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870)⟩,⟨powerIntervalFromScaled (1425626780072306231/1000000000000000000:ℚ) (16787123301117,16799828456522), powerIntervalFromScaled (59888406965539141/40000000000000000:ℚ) (18032595444651,18048129564944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (767194176623/411159552000:ℚ) (38470959057354,38711674931467), powerIntervalFromScaled (192586128451/102789888000:ℚ) (38812995076554,39057451600826)⟩,⟨powerIntervalFromScaled (1666457637197406231/1000000000000000000:ℚ) (21086457392418,21109444947419), powerIntervalFromScaled (69751000669363141/40000000000000000:ℚ) (22530787596734,22557532200735)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36296435367840,36513708018580), powerIntervalFromScaled (749954395177/411159552000:ℚ) (36627970548004,36848778924463)⟩,⟨powerIntervalFromScaled (286115552033090197/200000000000000000:ℚ) (16872356405871,16885250958201), powerIntervalFromScaled (752286934107983809/500000000000000000:ℚ) (18162302077362,18178138207603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36686200064679,36907630895164)⟩,⟨powerIntervalFromScaled (287660998655710197/200000000000000000:ℚ) (17005655583217,17018847602694), powerIntervalFromScaled (755229532643033809/500000000000000000:ℚ) (18266176563135,18282255533807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192586128451/102789888000:ℚ) (38812995076554,39057451600826), powerIntervalFromScaled (51566323399/27410636800:ℚ) (39156657516503,39404886686278)⟩,⟨powerIntervalFromScaled (336446746207370197/200000000000000000:ℚ) (21378706400967,21402442785700), powerIntervalFromScaled (880092322198733809/500000000000000000:ℚ) (22841188698111,22868758736317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (36627970548004,36848778924463), powerIntervalFromScaled (7383379729/4030976000:ℚ) (36961125183148,37185500700725)⟩,⟨powerIntervalFromScaled (45160373941218071/31250000000000000:ℚ) (17123699716257,17137156437364), powerIntervalFromScaled (379934589111703939/250000000000000000:ℚ) (18430336306093,18446800814816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36686200064679,36907630895164), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575)⟩,⟨powerIntervalFromScaled (22671170590413723/15625000000000000:ℚ) (17224586793421,17238270687586), powerIntervalFromScaled (380920135257953939/250000000000000000:ℚ) (18500217496693,18516846775819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51566323399/27410636800:ℚ) (39156657516503,39404886686278), powerIntervalFromScaled (388322594083/205579776000:ℚ) (39501947439584,39753981338833)⟩,⟨powerIntervalFromScaled (26531260358888723/15625000000000000:ℚ) (21672050342264,21696544244891), powerIntervalFromScaled (444146605064403939/250000000000000000:ℚ) (23152776735792,23181181577050)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (36961125183148,37185500700725), powerIntervalFromScaled (756255069539/411159552000:ℚ) (37295900359816,37523874524235)⟩,⟨powerIntervalFromScaled (1459676094412727841/1000000000000000000:ℚ) (17376037014970,17390063560296), powerIntervalFromScaled (1534894003394702483/1000000000000000000:ℚ) (18699448546239,18716549701610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575), powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164)⟩,⟨powerIntervalFromScaled (1463576425390127841/1000000000000000000:ℚ) (17443904601339,17458085322806), powerIntervalFromScaled (1536874462087602483/1000000000000000000:ℚ) (18734705500667,18751890486254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (388322594083/205579776000:ℚ) (39501947439584,39753981338833), powerIntervalFromScaled (779795525347/411159552000:ℚ) (39848865904551,40104736705619)⟩,⟨powerIntervalFromScaled (1713758320056327841/1000000000000000000:ℚ) (21966478559732,21991738626467), powerIntervalFromScaled (1792980221533102483/1000000000000000000:ℚ) (23465540789376,23494789759958)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (37295900359816,37523874524235), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (737105017990687231/500000000000000000:ℚ) (17629357688685,17643961674291), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (738084694518887231/500000000000000000:ℚ) (17663596785485,17678279229005), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (779795525347/411159552000:ℚ) (39848865904551,40104736705619), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40197413966557,40457153929907)⟩,⟨powerIntervalFromScaled (864753295227437231/500000000000000000:ℚ) (22261980494750,22288015329903), powerIntervalFromScaled (1809365926628356127/1000000000000000000:ℚ) (23779470035572,23809572419199)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T4Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T4Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (4253796047/12848736000:ℚ) (908276920283,918373019198)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20157456407,20742336930), powerIntervalFromScaled (1851033307/6424368000:ℚ) (671888018177,680300919767)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104324911469399511/200000000000000000:ℚ) (3859270901186,3864633133933)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (908276920283,918373019198), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1678389816373,1692250917341)⟩,⟨powerIntervalFromScaled (70534993316112221/200000000000000000:ℚ) (2176836712510,2181682338244), powerIntervalFromScaled (12603710734091139/20000000000000000:ℚ) (5088968262766,5093983928998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (415451269782,421586171943), powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770)⟩,⟨powerIntervalFromScaled (84137077027532221/200000000000000000:ℚ) (2817498151157,2822707747351), powerIntervalFromScaled (13589362035093139/20000000000000000:ℚ) (5681585806869,5686272028348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (671888018177,680300919767), powerIntervalFromScaled (5185280299/12848736000:ℚ) (1395817617307,1408541208037)⟩,⟨powerIntervalFromScaled (76209187502192221/200000000000000000:ℚ) (2437728650640,2442751754318), powerIntervalFromScaled (13076488538303139/20000000000000000:ℚ) (5370645479992,5375516426803)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1678389816373,1692250917341), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2159774005325,2175081590336)⟩,⟨powerIntervalFromScaled (50158917525484209/100000000000000000:ℚ) (3644353105738,3649721684108), powerIntervalFromScaled (636290433041759183/1000000000000000000:ℚ) (5161252575839,5166233222777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1001470412121,1012146731770), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1399305871152,1412045017505)⟩,⟨powerIntervalFromScaled (57789283253794209/100000000000000000:ℚ) (4483234257305,4488482370596), powerIntervalFromScaled (703982373466959183/1000000000000000000:ℚ) (5983958014638,5988440792484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/12848736000:ℚ) (1395817617307,1408541208037), powerIntervalFromScaled (11853774283/25697472000:ℚ) (1865549453776,1880040061621)⟩,⟨powerIntervalFromScaled (53109332812634209/100000000000000000:ℚ) (3962188434903,3967541386722), powerIntervalFromScaled (664547652948359183/1000000000000000000:ℚ) (5499995055986,5504792260765)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2159774005325,2175081590336), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2707147856455,2723498425204)⟩,⟨powerIntervalFromScaled (264956277319578563/500000000000000000:ℚ) (3949307702774,3954662031669), powerIntervalFromScaled (132225569737295673/200000000000000000:ℚ) (5458637713415,5463458983197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1399305871152,1412045017505), powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000)⟩,⟨powerIntervalFromScaled (306924637079778563/500000000000000000:ℚ) (4897136223189,4902237511170), powerIntervalFromScaled (147434932420755673/200000000000000000:ℚ) (6401185298242,6405351007422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11853774283/25697472000:ℚ) (1865549453776,1880040061621), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (279867308155078563/500000000000000000:ℚ) (4278654741833,4283955153306), powerIntervalFromScaled (138110060768275673/200000000000000000:ℚ) (5817665004728,5822262498434)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2707147856455,2723498425204), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3005953493735,3022650047397)⟩,⟨powerIntervalFromScaled (573097289701488151/1000000000000000000:ℚ) (4428911858155,4434175211653), powerIntervalFromScaled (319568941379995103/500000000000000000:ℚ) (5195077622698,5200041374466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000), powerIntervalFromScaled (296642737/604646400:ℚ) (2132499697830,2147739753764)⟩,⟨powerIntervalFromScaled (660588319064788151/1000000000000000000:ℚ) (5452121948834,5456946968453), powerIntervalFromScaled (361444938993795103/500000000000000000:ℚ) (6220535398704,6224843413209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (28157189621/51394944000:ℚ) (2709639602911,2725993663907)⟩,⟨powerIntervalFromScaled (602762928050488151/1000000000000000000:ℚ) (4768288475528,4773441148612), powerIntervalFromScaled (334455152359545103/500000000000000000:ℚ) (5552897866941,5557663628386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3005953493735,3022650047397), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3321691351048,3338604645245)⟩,⟨powerIntervalFromScaled (143583853214525783/250000000000000000:ℚ) (4442916851616,4448176368459), powerIntervalFromScaled (79943348790596823/125000000000000000:ℚ) (5199940801793,5204902098023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2132499697830,2147739753764), powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178)⟩,⟨powerIntervalFromScaled (166299763441200783/250000000000000000:ℚ) (5507883953506,5512676516316), powerIntervalFromScaled (90861521239409323/125000000000000000:ℚ) (6270984496352,6275253529998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28157189621/51394944000:ℚ) (2709639602911,2725993663907), powerIntervalFromScaled (14820201653/25697472000:ℚ) (3028944068274,3045661382636)⟩,⟨powerIntervalFromScaled (150907434779750783/250000000000000000:ℚ) (4778323496317,4783472347892), powerIntervalFromScaled (83647272425896823/125000000000000000:ℚ) (5556151413781,5560915217398)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3321691351048,3338604645245), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3485951634887,3502922068725)⟩,⟨powerIntervalFromScaled (588293088667509201/1000000000000000000:ℚ) (4601762327104,4606973871677), powerIntervalFromScaled (622204906140408349/1000000000000000000:ℚ) (4994962614014,5000021580736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2414104996904,2429968236178), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2561990231708,2578118759503)⟩,⟨powerIntervalFromScaled (680773419589709201/1000000000000000000:ℚ) (5697560889755,5702236938904), powerIntervalFromScaled (712963541554808349/1000000000000000000:ℚ) (6095971588585,6100373286963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14820201653/25697472000:ℚ) (3028944068274,3045661382636), powerIntervalFromScaled (60764020297/102789888000:ℚ) (3195807067087,3212651313174)⟩,⟨powerIntervalFromScaled (617320164222609201/1000000000000000000:ℚ) (4937698480550,4942782563129), powerIntervalFromScaled (651479634417808349/1000000000000000000:ℚ) (5342491345753,5347377745225)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3485951634887,3502922068725), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3654494475861,3671486455876)⟩,⟨powerIntervalFromScaled (585723125513008079/1000000000000000000:ℚ) (4572382385460,4577603413831), powerIntervalFromScaled (619407178770364319/1000000000000000000:ℚ) (4962139113288,4967212594053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2561990231708,2578118759503), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010)⟩,⟨powerIntervalFromScaled (679772988799608079/1000000000000000000:ℚ) (5685315884780,5689999736937), powerIntervalFromScaled (711803319088264319/1000000000000000000:ℚ) (6081464290348,6085876659890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60764020297/102789888000:ℚ) (3195807067087,3212651313174), powerIntervalFromScaled (10374538997/17131648000:ℚ) (3367504409928,3384437328820)⟩,⟨powerIntervalFromScaled (614428038218608079/1000000000000000000:ℚ) (4903892541189,4908990997210), powerIntervalFromScaled (648421635550364319/1000000000000000000:ℚ) (5305844120729,5310750310257)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3654494475861,3671486455876), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3827335745543,3844312618894)⟩,⟨powerIntervalFromScaled (291063068638899379/500000000000000000:ℚ) (4531361594726,4536595403759), powerIntervalFromScaled (12311629122603881/20000000000000000:ℚ) (4917365983185,4922458751220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2714626804076,2730987823010), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2872036305711,2888595605359)⟩,⟨powerIntervalFromScaled (338848919315649379/500000000000000000:ℚ) (5659943202070,5664643100290), powerIntervalFromScaled (14191364466173881/20000000000000000:ℚ) (6053547746062,6057980508233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10374538997/17131648000:ℚ) (3367504409928,3384437328820), powerIntervalFromScaled (63730447667/102789888000:ℚ) (3544055958751,3561037973017)⟩,⟨powerIntervalFromScaled (305226800932749379/500000000000000000:ℚ) (4857555610099,4862673215008), powerIntervalFromScaled (12885609254469881/20000000000000000:ℚ) (5256343525844,5261275860242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3827335745543,3844312618894), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4004491034411,4021415104513)⟩,⟨powerIntervalFromScaled (577504287264991451/1000000000000000000:ℚ) (4478825141762,4484074527975), powerIntervalFromScaled (122146027476651719/200000000000000000:ℚ) (4860775158111,4865891453290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2872036305711,2888595605359), powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888)⟩,⟨powerIntervalFromScaled (674549613327491451/1000000000000000000:ℚ) (5621518770278,5626242652828), powerIntervalFromScaled (141252016273291719/200000000000000000:ℚ) (6012303445757,6016765992699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63730447667/102789888000:ℚ) (3544055958751,3561037973017), powerIntervalFromScaled (8151707669/12848736000:ℚ) (3725481186438,3742471421632)⟩,⟨powerIntervalFromScaled (605398655553091451/1000000000000000000:ℚ) (4798822838152,4803963787814), powerIntervalFromScaled (127811623212491719/200000000000000000:ℚ) (5194129117145,5199093347064)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4004491034411,4021415104513), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4371804690016,4388505963794)⟩,⟨powerIntervalFromScaled (553290107239382913/1000000000000000000:ℚ) (4206778256258,4212093690554), powerIntervalFromScaled (616109594408779593/1000000000000000000:ℚ) (4923539238087,4928629382018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3034239861654,3050961843888), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408)⟩,⟨powerIntervalFromScaled (653136048177982913/1000000000000000000:ℚ) (5362375199387,5367250707783), powerIntervalFromScaled (713134711684479593/1000000000000000000:ℚ) (6098112807432,6102512926525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/12848736000:ℚ) (3725481186438,3742471421632), powerIntervalFromScaled (34090044361/51394944000:ℚ) (4103028722055,4119907690276)⟩,⟨powerIntervalFromScaled (580149934591182913/1000000000000000000:ℚ) (4508874424281,4514115010117), powerIntervalFromScaled (644010579206079593/1000000000000000000:ℚ) (5253122632418,5258056644529)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4371804690016,4388505963794), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4756554937865,4772870471605)⟩,⟨powerIntervalFromScaled (269039293409290517/500000000000000000:ℚ) (4038659520433,4044003046111), powerIntervalFromScaled (75017701632902113/125000000000000000:ℚ) (4737982325039,4743146352076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3373111431812,3390046554408), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766)⟩,⟨powerIntervalFromScaled (320263228251240517/500000000000000000:ℚ) (5211597926627,5216553309911), powerIntervalFromScaled (87501367360452113/125000000000000000:ℚ) (5934636157920,5939153671115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34090044361/51394944000:ℚ) (4103028722055,4119907690276), powerIntervalFromScaled (5928876341/8565824000:ℚ) (4500295616856,4516884758477)⟩,⟨powerIntervalFromScaled (281838579065690517/500000000000000000:ℚ) (4322815991239,4328106297606), powerIntervalFromScaled (78377401232414613/125000000000000000:ℚ) (5051605023289,5056638205352)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4756554937865,4772870471605), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5578824105430,5593848176017)⟩,⟨powerIntervalFromScaled (238440006247971109/500000000000000000:ℚ) (3384733295983,3390084770710), powerIntervalFromScaled (596351900777730903/1000000000000000000:ℚ) (4694276104012,4699456007113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3731401968374,3748391774766), powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988)⟩,⟨powerIntervalFromScaled (291960709999421109/500000000000000000:ℚ) (4551820743483,4557048245518), powerIntervalFromScaled (698867197726830903/1000000000000000000:ℚ) (5920455838416,5924983227883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/8565824000:ℚ) (4500295616856,4516884758477), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925)⟩,⟨powerIntervalFromScaled (249632851802571109/500000000000000000:ℚ) (3619682677743,3625050821906), powerIntervalFromScaled (621977832878630903/1000000000000000000:ℚ) (4992295992075,4997356149697)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5578824105430,5593848176017), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (284903794728612769/500000000000000000:ℚ) (4391768574721,4397041790347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4506851137290,4523434100988), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (338502443135612769/500000000000000000:ℚ) (5651478535469,5656183750031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5354555901284,5369991264925), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (296117204935912769/500000000000000000:ℚ) (4646935208192,4652131638180)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14754448996483,14781041840807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3504141840807/10000000000000:ℚ) (2156452324882,2161282228517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15138084632855,15167171260347)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3890271260347/10000000000000:ℚ) (2512787467813,2517853880714)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14754448996483,14781041840807), powerIntervalFromScaled (15788353/12092928:ℚ) (17788510285954,17836006947757)⟩,⟨powerIntervalFromScaled (212205603267082913/1000000000000000000:ℚ) (1035309507855,1038739259882), powerIntervalFromScaled (600228089339930903/1000000000000000000:ℚ) (4738981138747,4744144796081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13635201707691,13654789203745), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16752119673600,16792181777225)⟩,⟨powerIntervalFromScaled (100280874387882913/1000000000000000000:ℚ) (345795303018,347496120941), powerIntervalFromScaled (495845572286730903/1000000000000000000:ℚ) (3583464648659,3588831710651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15138084632855,15167171260347), powerIntervalFromScaled (17050989779/12848736000:ℚ) (18426406446539,18478620162392)⟩,⟨powerIntervalFromScaled (250569166904282913/1000000000000000000:ℚ) (1320241509535,1324145634366), powerIntervalFromScaled (664489410803430903/1000000000000000000:ℚ) (5499289879127,5504087498043)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17788510285954,17836006947757), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21129122142500,21202424943242)⟩,⟨powerIntervalFromScaled (398833323036588151/1000000000000000000:ℚ) (2605989477973,2611105125687), powerIntervalFromScaled (171665241252351719/200000000000000000:ℚ) (7997161717125,7999768676463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16752119673600,16792181777225), powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956)⟩,⟨powerIntervalFromScaled (295194261801188151/1000000000000000000:ℚ) (1677982779737,1682356414535), powerIntervalFromScaled (153254431286631719/200000000000000000:ℚ) (6774179139781,6778027748384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17050989779/12848736000:ℚ) (18426406446539,18478620162392), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420)⟩,⟨powerIntervalFromScaled (462622939095088151/1000000000000000000:ℚ) (3237723362708,3243052406855), powerIntervalFromScaled (190517410075911719/200000000000000000:ℚ) (9314044711704,9315009982755)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21129122142500,21202424943242), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22915624696488,23003767913186)⟩,⟨powerIntervalFromScaled (329897305704778563/500000000000000000:ℚ) (5442541017244,5447371530093), powerIntervalFromScaled (184420408107515673/200000000000000000:ℚ) (8881226717070,8882763507419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20215898963796,20281884444956), powerIntervalFromScaled (296642737/205579776:ℚ) (22079396318855,22160508843426)⟩,⟨powerIntervalFromScaled (284236146769578563/500000000000000000:ℚ) (4376720313514,4381997394544), powerIntervalFromScaled (167555226712315673/200000000000000000:ℚ) (7718609823056,7721525178868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420), powerIntervalFromScaled (2267742389/1511616000:ℚ) (24015345212025,24112950589736)⟩,⟨powerIntervalFromScaled (376643625245328563/500000000000000000:ℚ) (6606903136297,6610897756971), powerIntervalFromScaled (206604061638515673/200000000000000000:ℚ) (10486018943489,10486745751658)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22915624696488,23003767913186), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23838132456395,23934196886726)⟩,⟨powerIntervalFromScaled (199532887169595279/250000000000000000:ℚ) (7190160554920,7193620276514), powerIntervalFromScaled (942169103351659183/1000000000000000000:ℚ) (9165401149744,9166566071821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22079396318855,22160508843426), powerIntervalFromScaled (296642737/201548800:ℚ) (23044302419761,23133540290888)⟩,⟨powerIntervalFromScaled (178627177728770279/250000000000000000:ℚ) (6115309197298,6119696593265), powerIntervalFromScaled (862103443767859183/1000000000000000000:ℚ) (8048700358449,8051248692852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267742389/1511616000:ℚ) (24015345212025,24112950589736), powerIntervalFromScaled (78586454911/51394944000:ℚ) (25024359443668,25130853735765)⟩,⟨powerIntervalFromScaled (227025900058020279/250000000000000000:ℚ) (8684676324213,8686462595729), powerIntervalFromScaled (1061834788255559183/1000000000000000000:ℚ) (10916031009680,10917428401953)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23838132456395,23934196886726), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24780221054476,24884546885456)⟩,⟨powerIntervalFromScaled (84753057992794209/100000000000000000:ℚ) (7850439617140,7853210812181), powerIntervalFromScaled (249231350713857789/250000000000000000:ℚ) (9955051813128,9955117214702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (23044302419761,23133540290888), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272)⟩,⟨powerIntervalFromScaled (76814757626454209/100000000000000000:ℚ) (6798448109294,6802275030481), powerIntervalFromScaled (230346499909257789/250000000000000000:ℚ) (8871139135680,8872688885625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78586454911/51394944000:ℚ) (25024359443668,25130853735765), powerIntervalFromScaled (6672472383/4282912000:ℚ) (26055708627601,26171484978622)⟩,⟨powerIntervalFromScaled (96615327865524209/100000000000000000:ℚ) (9508738382713,9509436932723), powerIntervalFromScaled (281404803043007789/250000000000000000:ℚ) (11887053425371,11890054815916)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24780221054476,24884546885456), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25741946791793,25854878773962)⟩,⟨powerIntervalFromScaled (448164171116084777/500000000000000000:ℚ) (8520423283473,8522413077513), powerIntervalFromScaled (21022422122581139/20000000000000000:ℚ) (10755509433520,10756653548004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24031407503942,24129152853272), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25040780652184,25147421199592)⟩,⟨powerIntervalFromScaled (410723493589384777/500000000000000000:ℚ) (7499512482769,7502660146000), powerIntervalFromScaled (19607506973841139/20000000000000000:ℚ) (9714207464364,9714618237208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6672472383/4282912000:ℚ) (26055708627601,26171484978622), powerIntervalFromScaled (81552882281/51394944000:ℚ) (27109459685316,27234916680709)⟩,⟨powerIntervalFromScaled (511938549772334777/500000000000000000:ℚ) (10350714543081,10351235636226), powerIntervalFromScaled (23782497936075139/20000000000000000:ℚ) (12879366739161,12884127248617)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25741946791793,25854878773962), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26723365134453,26845252524866)⟩,⟨powerIntervalFromScaled (944510401390782113/1000000000000000000:ℚ) (9198740896015,9199861341129), powerIntervalFromScaled (552369896208873427/500000000000000000:ℚ) (11566327366450,11568785640641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25040780652184,25147421199592), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261)⟩,⟨powerIntervalFromScaled (874393787429882113/1000000000000000000:ℚ) (8217119305276,8219472727859), powerIntervalFromScaled (519528210778623427/500000000000000000:ℚ) (10575646674684,10576511159802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81552882281/51394944000:ℚ) (27109459685316,27234916680709), powerIntervalFromScaled (41518047983/25697472000:ℚ) (28185678504864,28321220100167)⟩,⟨powerIntervalFromScaled (1081261690743082113/1000000000000000000:ℚ) (11209006911511,11210875440513), powerIntervalFromScaled (626168274973923427/500000000000000000:ℚ) (13891648967338,13898319313948)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26723365134453,26845252524866), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27221476144225,27347973603265)⟩,⟨powerIntervalFromScaled (25442091102095847/25000000000000000:ℚ) (10259377141203,10259760826752), powerIntervalFromScaled (1106990502731937637/1000000000000000000:ℚ) (11600766987191,11603282964083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26072489838099,26188418816261), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26596741393622,26717463752128)⟩,⟨powerIntervalFromScaled (23814902861210847/25000000000000000:ℚ) (9314174367260,9315139462647), powerIntervalFromScaled (1043939517618237637/1000000000000000000:ℚ) (10648329570435,10649306519851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41518047983/25697472000:ℚ) (28185678504864,28321220100167), powerIntervalFromScaled (167555405617/102789888000:ℚ) (28732233641244,28872970679148)⟩,⟨powerIntervalFromScaled (29097874528123347/25000000000000000:ℚ) (12482446638467,12486489582527), powerIntervalFromScaled (1259490210320237637/1000000000000000000:ℚ) (14007721976284,14014618365580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27221476144225,27347973603265), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27724530740268,27855727247152)⟩,⟨powerIntervalFromScaled (520937064185512461/500000000000000000:ℚ) (10617567930038,10618497192240), powerIntervalFromScaled (283193165550358163/250000000000000000:ℚ) (11997571306159,12000762797623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26596741393622,26717463752128), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609)⟩,⟨powerIntervalFromScaled (489700326655362461/500000000000000000:ℚ) (9700081527739,9700512289316), powerIntervalFromScaled (268105435561783163/250000000000000000:ℚ) (11075388750340,11077040999690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167555405617/102789888000:ℚ) (28732233641244,28872970679148), powerIntervalFromScaled (28173103217/17131648000:ℚ) (29284429975184,29430465427358)⟩,⟨powerIntervalFromScaled (596474939036462461/500000000000000000:ℚ) (12939931144280,12944802731793), powerIntervalFromScaled (322561620055508163/250000000000000000:ℚ) (14510217402402,14518108449319)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27724530740268,27855727247152), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28232535632672,28368520714629)⟩,⟨powerIntervalFromScaled (1065904649048163117/1000000000000000000:ℚ) (10977205450308,10978700277677), powerIntervalFromScaled (9267203492205821/8000000000000000:ℚ) (12396146227527,12400035578855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27126601966266,27252218047609), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27662079757999,27792690573601)⟩,⟨powerIntervalFromScaled (1006111771647963117/1000000000000000000:ℚ) (10089408156482,10089539315565), powerIntervalFromScaled (8806539379383421/8000000000000000:ℚ) (11506385825096,11508744026806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28173103217/17131648000:ℚ) (29284429975184,29430465427358), powerIntervalFromScaled (170521832987/102789888000:ℚ) (29842275467037,29993712957436)⟩,⟨powerIntervalFromScaled (1221894572539763117/1000000000000000000:ℚ) (13401130861104,13406861778152), powerIntervalFromScaled (10567357286451421/8000000000000000:ℚ) (15016883670629,15025803416938)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28232535632672,28368520714629), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28745497484113,28886361213118)⟩,⟨powerIntervalFromScaled (217954724316372221/200000000000000000:ℚ) (11338143666457,11340223435771), powerIntervalFromScaled (1183872081747121829/1000000000000000000:ℚ) (12796340367002,12800949279634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27662079757999,27792690573601), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309)⟩,⟨powerIntervalFromScaled (206545606822912221/200000000000000000:ℚ) (10481685199110,10482405378549), powerIntervalFromScaled (1129124973866221829/1000000000000000000:ℚ) (11941175696748,11944269995616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170521832987/102789888000:ℚ) (29842275467037,29993712957436), powerIntervalFromScaled (10750315417/6424368000:ℚ) (30405778018700,30562721819524)⟩,⟨powerIntervalFromScaled (250149521003672221/200000000000000000:ℚ) (13865908637577,13872529048841), powerIntervalFromScaled (1351508142387721829/1000000000000000000:ℚ) (15527579672524,15537561619173)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28745497484113,28886361213118), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29263422910582,29409255900138)⟩,⟨powerIntervalFromScaled (1113479496660296977/1000000000000000000:ℚ) (11700240000578,11702923480285), powerIntervalFromScaled (241837178600299511/200000000000000000:ℚ) (13198005721584,13203355256092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28203182908391,28338890134309), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28749919495645,28890825468353)⟩,⟨powerIntervalFromScaled (1059248039088096977/1000000000000000000:ℚ) (10877205451744,10878541264881), powerIntervalFromScaled (231468569964599511/200000000000000000:ℚ) (12379617017255,12383477050917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/6424368000:ℚ) (30405778018700,30562721819524), powerIntervalFromScaled (57829420119/34263296000:ℚ) (30974945474541,31137500502258)⟩,⟨powerIntervalFromScaled (1279507550118996977/1000000000000000000:ℚ) (14334130583583,14341670133610), powerIntervalFromScaled (276402070642699511/200000000000000000:ℚ) (16042167481035,16053244588983)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29263422910582,29409255900138), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29786318482092,29937211884056)⟩,⟨powerIntervalFromScaled (284255189686976307/250000000000000000:ℚ) (12063355164915,12066660518664), powerIntervalFromScaled (617170101445867951/500000000000000000:ℚ) (13600997511092,13607108090298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28749919495645,28890825468353), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828)⟩,⟨powerIntervalFromScaled (271417604313551307/250000000000000000:ℚ) (11275834614534,11277812189331), powerIntervalFromScaled (592734769734467951/500000000000000000:ℚ) (12821571972072,12826226871647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57829420119/34263296000:ℚ) (30974945474541,31137500502258), powerIntervalFromScaled (87485737021/51394944000:ℚ) (31549785622313,31718057433732)⟩,⟨powerIntervalFromScaled (327043253785951307/250000000000000000:ℚ) (14805665898976,14814153713573), powerIntervalFromScaled (706212378929667951/500000000000000000:ℚ) (16560512188547,16572716879721)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29786318482092,29937211884056), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30049632112965,30203090070460)⟩,⟨powerIntervalFromScaled (1174936141487536767/1000000000000000000:ℚ) (12655488118634,12659841656391), powerIntervalFromScaled (61630938226111549/50000000000000000:ℚ) (13573297032048,13579354734076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29302297537602,29448505249828), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29580604593406,29729502001620)⟩,⟨powerIntervalFromScaled (1126534047038536767/1000000000000000000:ℚ) (11901169250310,11904194837926), powerIntervalFromScaled (59262997881911549/50000000000000000:ℚ) (12818260764999,12822909625447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87485737021/51394944000:ℚ) (31549785622313,31718057433732), powerIntervalFromScaled (117142053923/68526592000:ℚ) (31839335374083,32010505360205)⟩,⟨powerIntervalFromScaled (1351282855509636767/1000000000000000000:ℚ) (15523798697195,15533772688429), powerIntervalFromScaled (70668014674836549/50000000000000000:ℚ) (16576538536786,16588778473277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30049632112965,30203090070460), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30314190723372,30470236224829)⟩,⟨powerIntervalFromScaled (23734545756217443/20000000000000000:ℚ) (12841448947139,12846140125510), powerIntervalFromScaled (622463771793162449/500000000000000000:ℚ) (13771754487195,13778192839306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29580604593406,29729502001620), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29860324992720,30011938089345)⟩,⟨powerIntervalFromScaled (22796490717099443/20000000000000000:ℚ) (12106835142569,12110216042086), powerIntervalFromScaled (599548865018962449/500000000000000000:ℚ) (13037463253084,13042514590143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117142053923/68526592000:ℚ) (31839335374083,32010505360205), powerIntervalFromScaled (176454687727/102789888000:ℚ) (32130306194038,32304400982445)⟩,⟨powerIntervalFromScaled (27313952278453443/20000000000000000:ℚ) (15766304848594,15776791803009), powerIntervalFromScaled (714172009673962449/500000000000000000:ℚ) (16833884804898,16846693791060)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30314190723372,30470236224829), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30579995121940,30738651222214)⟩,⟨powerIntervalFromScaled (119847662778130759/100000000000000000:ℚ) (13027599338304,13032632447726), powerIntervalFromScaled (628597677997093731/500000000000000000:ℚ) (13970453216459,13977276873931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29860324992720,30011938089345), powerIntervalFromScaled (22841490749/13705318400:ℚ) (30141459721230,30295814579579)⟩,⟨powerIntervalFromScaled (115309005471610759/100000000000000000:ℚ) (12313219620254,12316962211432), powerIntervalFromScaled (606455845865343731/500000000000000000:ℚ) (13257454401162,13262915084629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176454687727/102789888000:ℚ) (32130306194038,32304400982445), powerIntervalFromScaled (354392589139/205579776000:ℚ) (32422699040115,32599745337353)⟩,⟨powerIntervalFromScaled (138008817484790759/100000000000000000:ℚ) (16009583381356,16020590418126), powerIntervalFromScaled (721652383754043731/500000000000000000:ℚ) (17092080666844,17105466368401)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30579995121940,30738651222214), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30847046114550,31008335934725)⟩,⟨powerIntervalFromScaled (1210183982456201519/1000000000000000000:ℚ) (13213922926747,13219302182719), powerIntervalFromScaled (1269422007585646313/1000000000000000000:ℚ) (14169376310940,14176589851327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (30141459721230,30295814579579), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053)⟩,⟨powerIntervalFromScaled (1166330442385201519/1000000000000000000:ℚ) (12520307074185,12524417676015), powerIntervalFromScaled (1226701667618446313/1000000000000000000:ℚ) (13478218221852,13484095059123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354392589139/205579776000:ℚ) (32422699040115,32599745337353), powerIntervalFromScaled (14828158451/8565824000:ℚ) (32716514866877,32896539458220)⟩,⟨powerIntervalFromScaled (1394454374273701519/1000000000000000000:ℚ) (16253618933048,16265153106555), powerIntervalFromScaled (1458242359935146313/1000000000000000000:ℚ) (17351110349972,17365080366246)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30847046114550,31008335934725), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31115344504358,31279291231561)⟩,⟨powerIntervalFromScaled (1221849174728896973/1000000000000000000:ℚ) (13400403519493,13406133062826), powerIntervalFromScaled (40050228318425571/31250000000000000:ℚ) (14368507032813,14376114956166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30424009761028,30581132535053), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30707976090640,30867893014688)⟩,⟨powerIntervalFromScaled (1179545539376696973/1000000000000000000:ℚ) (12728082078594,12732566949394), powerIntervalFromScaled (19382304445348723/15625000000000000:ℚ) (13699738908395,13706038644537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14828158451/8565824000:ℚ) (32716514866877,32896539458220), powerIntervalFromScaled (357359016509/205579776000:ℚ) (33011754625533,33194784374754)⟩,⟨powerIntervalFromScaled (1408796049961596973/1000000000000000000:ℚ) (16498396300474,16510464600417), powerIntervalFromScaled (2877259024431481/1953125000000000:ℚ) (17610958239265,17625520103255)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31115344504358,31279291231561), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31384891091812,31551517979024)⟩,⟨powerIntervalFromScaled (1233472029293043977/1000000000000000000:ℚ) (13587025092352,13593108989414), powerIntervalFromScaled (646875530792794557/500000000000000000:ℚ) (14567828811793,14575835540889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30707976090640,30867893014688), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30993359685058,31156097073623)⟩,⟨powerIntervalFromScaled (1192735187921243977/1000000000000000000:ℚ) (12936529386320,12941394723832), powerIntervalFromScaled (627104485522744557/500000000000000000:ℚ) (13922000830016,13928730147842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357359016509/205579776000:ℚ) (33011754625533,33194784374754), powerIntervalFromScaled (10554183241/6046464000:ℚ) (33308419263972,33494481113106)⟩,⟨powerIntervalFromScaled (1423113041410543977/1000000000000000000:ℚ) (16743900435971,16756509787476), powerIntervalFromScaled (744023687496894557/500000000000000000:ℚ) (17871608873745,17886770052218)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31384891091812,31551517979024), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31655686674676,31825017040547)⟩,⟨powerIntervalFromScaled (311263093152137943/250000000000000000:ℚ) (13773771786443,13780214029411), powerIntervalFromScaled (8161581784166993/6250000000000000:ℚ) (14767325241752,14775735122320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30993359685058,31156097073623), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31280161515764,31445745763244)⟩,⟨powerIntervalFromScaled (301474807983287943/250000000000000000:ℚ) (13145633924223,13150885865717), powerIntervalFromScaled (3962268617926309/3125000000000000:ℚ) (14144988527469,14152154047623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10554183241/6046464000:ℚ) (33308419263972,33494481113106), powerIntervalFromScaled (120108481293/68526592000:ℚ) (33606509726780,33795630695899)⟩,⟨powerIntervalFromScaled (359351297456137943/250000000000000000:ℚ) (16990116443872,17003273707609), powerIntervalFromScaled (9393215318761993/6250000000000000:ℚ) (18133046943000,18148814836580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31655686674676,31825017040547), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31927732048048,32099789276710)⟩,⟨powerIntervalFromScaled (628295016434346059/500000000000000000:ℚ) (13960627904842,13967432411951), powerIntervalFromScaled (658956595701832131/500000000000000000:ℚ) (14966980077438,14975797378391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31280161515764,31445745763244), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216)⟩,⟨powerIntervalFromScaled (609518758488746059/500000000000000000:ℚ) (13355380788764,13361025411141), powerIntervalFromScaled (640809138427132131/500000000000000000:ℚ) (14368686708781,14376294989819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120108481293/68526592000:ℚ) (33606509726780,33795630695899), powerIntervalFromScaled (90452164391/51394944000:ℚ) (33906026955273,34098234142254)⟩,⟨powerIntervalFromScaled (725836169039546059/500000000000000000:ℚ) (17237029577064,17250741549359), powerIntervalFromScaled (758878838979032131/500000000000000000:ℚ) (18395257283847,18411639227109)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31927732048048,32099789276710), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32201028004378,32375835545262)⟩,⟨powerIntervalFromScaled (1268084839967504749/1000000000000000000:ℚ) (14147577909343,14154748525145), powerIntervalFromScaled (664965597404613263/500000000000000000:ℚ) (15166777231314,15176006144986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31568382550757,31736840131216), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31858023754585,32029381221509)⟩,⟨powerIntervalFromScaled (1232149890238404749/1000000000000000000:ℚ) (13565755241768,13571798561664), powerIntervalFromScaled (647642881216963263/500000000000000000:ℚ) (14593080245132,14601137783607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90452164391/51394944000:ℚ) (33906026955273,34098234142254), powerIntervalFromScaled (363291871249/205579776000:ℚ) (34206971887515,34402292467815)⟩,⟨powerIntervalFromScaled (1465914330690004749/1000000000000000000:ℚ) (17484625233698,17498898646651), powerIntervalFromScaled (766288443532263263/500000000000000000:ℚ) (18658224877100,18675228138663)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32201028004378,32375835545262), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32475575333489,32653156701142)⟩,⟨powerIntervalFromScaled (63976831273405249/50000000000000000:ℚ) (14334606417335,14342146912953), powerIntervalFromScaled (134190691290459097/100000000000000000:ℚ) (15366700770519,15376345412897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31858023754585,32029381221509), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428)⟩,⟨powerIntervalFromScaled (62261810024440249/50000000000000000:ℚ) (13776742706355,13783190680257), powerIntervalFromScaled (130892825023319097/100000000000000000:ℚ) (14818154166918,14826667397473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363291871249/205579776000:ℚ) (34206971887515,34402292467815), powerIntervalFromScaled (60795847489/34263296000:ℚ) (34509345458346,34707806684777)⟩,⟨powerIntervalFromScaled (74006550689090249/50000000000000000:ℚ) (17732888953986,17747730475591), powerIntervalFromScaled (154737191126809097/100000000000000000:ℚ) (18921934844467,18939566627090)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32475575333489,32653156701142), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32751374822596,32931753596501)⟩,⟨powerIntervalFromScaled (322736305643104751/250000000000000000:ℚ) (14521698198795,14529612272182), powerIntervalFromScaled (676920082342833191/500000000000000000:ℚ) (15566734913915,15576799324880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32149086088367,32323370074428), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32441570509822,32618807726642)⟩,⟨powerIntervalFromScaled (314574074515054751/250000000000000000:ℚ) (13988328763024,13995187287376), powerIntervalFromScaled (661272788849883191/500000000000000000:ℚ) (15043893659953,15052868955410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60795847489/34263296000:ℚ) (34509345458346,34707806684777), powerIntervalFromScaled (366258298619/205579776000:ℚ) (34813148599406,35014777801909)⟩,⟨powerIntervalFromScaled (373580558764529751/250000000000000000:ℚ) (17981806417137,17997222651404), powerIntervalFromScaled (781071292613233191/500000000000000000:ℚ) (19186372445525,19204639886211)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32751374822596,32931753596501), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33028427256323,33211627080716)⟩,⟨powerIntervalFromScaled (130231046609173411/100000000000000000:ℚ) (14708838173387,14717129449586), powerIntervalFromScaled (1365730770890992647/1000000000000000000:ℚ) (15766864029252,15777352172820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32441570509822,32618807726642), powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210)⟩,⟨powerIntervalFromScaled (127133003481433411/100000000000000000:ℚ) (14200499145900,14207774057222), powerIntervalFromScaled (1336137583940392647/1000000000000000000:ℚ) (15270284061822,15279727733280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366258298619/205579776000:ℚ) (34813148599406,35014777801909), powerIntervalFromScaled (22983844519/12848736000:ℚ) (35118382239157,35323206824584)⟩,⟨powerIntervalFromScaled (150848784377273411/100000000000000000:ℚ) (18231363438393,18247360925468), powerIntervalFromScaled (1576888745277792647/1000000000000000000:ℚ) (19451523074848,19470433244939)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33028427256323,33211627080716), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33306733416723,33492778000416)⟩,⟨powerIntervalFromScaled (52545287696663913/40000000000000000:ℚ) (14896011407636,14904683439045), powerIntervalFromScaled (68878927698508587/50000000000000000:ℚ) (15967072630420,15977988394983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32735477973296,32915695211210), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33030809429785,33214033557610)⟩,⟨powerIntervalFromScaled (51373490564555913/40000000000000000:ℚ) (14413239739102,14420936814104), powerIntervalFromScaled (67485205484478587/50000000000000000:ℚ) (15497310858367,15507229155295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/12848736000:ℚ) (35118382239157,35323206824584), powerIntervalFromScaled (123074908663/68526592000:ℚ) (35425047302910,35633094754800)⟩,⟨powerIntervalFromScaled (60905107627999913/40000000000000000:ℚ) (18481545966143,18498131182433), powerIntervalFromScaled (79580511470428587/50000000000000000:ℚ) (19717372259183,19736932164465)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (227/256:ℚ) (7703629461241,7712896906620)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33306733416723,33492778000416), powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33446356888120,33633832762398)⟩,⟨powerIntervalFromScaled (66660383520483461/50000000000000000:ℚ) (15221392862115,15230734964872), powerIntervalFromScaled (1375245894343103023/1000000000000000000:ℚ) (15927591434545,15938422579826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33030809429785,33214033557610), powerIntervalFromScaled (47759480657/27410636800:ℚ) (33179009451687,33363747124736)⟩,⟨powerIntervalFromScaled (65280763585793461/50000000000000000:ℚ) (14763396750531,14771798653981), powerIntervalFromScaled (1348237330576903023/1000000000000000000:ℚ) (15472714362673,15482581001431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123074908663/68526592000:ℚ) (35425047302910,35633094754800), powerIntervalFromScaled (739932665663/411159552000:ℚ) (35578916907090,35788586122444)⟩,⟨powerIntervalFromScaled (77251952951418461/50000000000000000:ℚ) (18880276053428,18897808187546), powerIntervalFromScaled (1590721230347703023/1000000000000000000:ℚ) (19701285919235,19720806359639)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7703629461241,7712896906620), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33446356888120,33633832762398), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33586294083299,33775207199500)⟩,⟨powerIntervalFromScaled (167359073328677939/125000000000000000:ℚ) (15315967410572,15325506193651), powerIntervalFromScaled (1381100129235313671/1000000000000000000:ℚ) (16026735075398,16037778984310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47759480657/27410636800:ℚ) (33179009451687,33363747124736), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766)⟩,⟨powerIntervalFromScaled (164017230373265439/125000000000000000:ℚ) (14871263753855,14879885244213), powerIntervalFromScaled (1354961788461913671/1000000000000000000:ℚ) (15585578335054,15595682483286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739932665663/411159552000:ℚ) (35578916907090,35788586122444), powerIntervalFromScaled (185353969837/102789888000:ℚ) (35733144712845,35944442591206)⟩,⟨powerIntervalFromScaled (194016073565802939/125000000000000000:ℚ) (19006966646149,19024802242639), powerIntervalFromScaled (1598023668405913671/1000000000000000000:ℚ) (19833545353912,19853390838001)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (229/256:ℚ) (7851674225486,7860430222228)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33586294083299,33775207199500), powerIntervalFromScaled (1443682839347/822319104000:ℚ) (33726545099302,33916901416788)⟩,⟨powerIntervalFromScaled (336131638149867667/250000000000000000:ℚ) (15410543196058,15420279516717), powerIntervalFromScaled (1386943538684056849/1000000000000000000:ℚ) (16125888700507,16137146292264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33327565826963,33513823791766), powerIntervalFromScaled (28774345489/16446382080:ℚ) (33476478673556,33664263686387)⟩,⟨powerIntervalFromScaled (329663431741467667/250000000000000000:ℚ) (14979267167510,14988109669639), powerIntervalFromScaled (1361679765643956849/1000000000000000000:ℚ) (15698591580121,15708934750499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185353969837/102789888000:ℚ) (35733144712845,35944442591206), powerIntervalFromScaled (14566648883/8061952000:ℚ) (35887730834962,36100664285398)⟩,⟨powerIntervalFromScaled (389802903888517667/250000000000000000:ℚ) (19133807623808,19151948281340), powerIntervalFromScaled (1605319825545056849/1000000000000000000:ℚ) (19965969482308,19986141708499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7851674225486,7860430222228), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (1443682839347/822319104000:ℚ) (33726545099302,33916901416788), powerIntervalFromScaled (723232678453/411159552000:ℚ) (33867110033015,34058915519155)⟩,⟨powerIntervalFromScaled (168771193547299227/125000000000000000:ℚ) (15505118399619,15515053106089), powerIntervalFromScaled (696388050590834633/500000000000000000:ℚ) (16225050432496,16236522616996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28774345489/16446382080:ℚ) (33476478673556,33664263686387), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33625748109206,33815066936073)⟩,⟨powerIntervalFromScaled (165645363225474227/125000000000000000:ℚ) (15087405277015,15096470208312), powerIntervalFromScaled (684195621436734633/500000000000000000:ℚ) (15811752340633,15822336038197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14566648883/8061952000:ℚ) (35887730834962,36100664285398), powerIntervalFromScaled (372191153359/205579776000:ℚ) (36042675388036,36257251329126)⟩,⟨powerIntervalFromScaled (195786015243049227/125000000000000000:ℚ) (19260797273756,19279244583044), powerIntervalFromScaled (806304841089384633/500000000000000000:ℚ) (20098556547111,20119057205700)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (231/256:ℚ) (8001239525022,8009465803401)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (33867110033015,34058915519155), powerIntervalFromScaled (289849574893/164463820800:ℚ) (34007988981164,34201249611331)⟩,⟨powerIntervalFromScaled (1355801554117772631/1000000000000000000:ℚ) (15599691210865,15609825142366), powerIntervalFromScaled (1398597795320339701/1000000000000000000:ℚ) (16324218402540,16335906080385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33625748109206,33815066936073), powerIntervalFromScaled (144465012919/82231910400:ℚ) (33775374251449,33966233668074)⟩,⟨powerIntervalFromScaled (1331665361736872631/1000000000000000000:ℚ) (15195676376473,15204965146876), powerIntervalFromScaled (1375096200994639701/1000000000000000000:ℚ) (15925058867865,15935884590030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372191153359/205579776000:ℚ) (36042675388036,36257251329126), powerIntervalFromScaled (745865520403/411159552000:ℚ) (36197978486469,36414203846290)⟩,⟨powerIntervalFromScaled (1573358089619872631/1000000000000000000:ℚ) (19387933891040,19406689434854), powerIntervalFromScaled (1619893218816239701/1000000000000000000:ℚ) (20231304798665,20252135571834)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8001239525022,8009465803401), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (289849574893/164463820800:ℚ) (34007988981164,34201249611331), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34149182040322,34343903797875)⟩,⟨powerIntervalFromScaled (272284510012131129/200000000000000000:ℚ) (15694259827883,15704593814639), powerIntervalFromScaled (702204299895147041/500000000000000000:ℚ) (16423390750282,16435294812792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (33775374251449,33966233668074), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428)⟩,⟨powerIntervalFromScaled (267632215417831129/200000000000000000:ℚ) (15304078768465,15313592780461), powerIntervalFromScaled (690897310472797041/500000000000000000:ℚ) (16038509421532,16049578658096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745865520403/411159552000:ℚ) (36197978486469,36414203846290), powerIntervalFromScaled (31139530587/17131648000:ℚ) (36353640244472,36571521960587)⟩,⟨powerIntervalFromScaled (316084300118231129/200000000000000000:ℚ) (19515215778318,19534281131490), powerIntervalFromScaled (813585208030747041/500000000000000000:ℚ) (20364212494901,20385375056725)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (233/256:ℚ) (8152327609298,8160005741739)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34149182040322,34343903797875), powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34290689306904,34486878183183)⟩,⟨powerIntervalFromScaled (1367032516542034709/1000000000000000000:ℚ) (15788822457185,15799357320443), powerIntervalFromScaled (1410208493380257179/1000000000000000000:ℚ) (16522565623777,16534686953004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33925357217618,34117764009428), powerIntervalFromScaled (48352766131/27410636800:ℚ) (34075697124844,34269658086953)⟩,⟨powerIntervalFromScaled (1344650034271634709/1000000000000000000:ℚ) (15412610763973,15422351412606), powerIntervalFromScaled (1388486483757257179/1000000000000000000:ℚ) (16152102269691,16163416502843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31139530587/17131648000:ℚ) (36353640244472,36571521960587), powerIntervalFromScaled (748831947773/411159552000:ℚ) (36509660776066,36729205795506)⟩,⟨powerIntervalFromScaled (1587478336957034709/1000000000000000000:ℚ) (19642641245799,19662017975231), powerIntervalFromScaled (1634441254612557179/1000000000000000000:ℚ) (20497277901258,20518773917711)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8152327609298,8160005741739), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34290689306904,34486878183183), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34432510877170,34630172871482)⟩,⟨powerIntervalFromScaled (1372631433986540689/1000000000000000000:ℚ) (15883377313610,15894113865657), powerIntervalFromScaled (707998727487636919/500000000000000000:ℚ) (16621741179400,16634080648149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (34075697124844,34269658086953), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34226394090057,34421916027253)⟩,⟨powerIntervalFromScaled (1351132215780540689/1000000000000000000:ℚ) (15521270682266,15531239355146), powerIntervalFromScaled (697585885276186919/500000000000000000:ℚ) (16265835688652,16277396392976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748831947773/411159552000:ℚ) (36509660776066,36729205795506), powerIntervalFromScaled (375157580729/205579776000:ℚ) (36666040195083,36887255474336)⟩,⟨powerIntervalFromScaled (1594528580902740689/1000000000000000000:ℚ) (19770208611149,19789898275822), powerIntervalFromScaled (820852857630336919/500000000000000000:ℚ) (20630499290617,20652330419581)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (235/256:ℚ) (8304940711654,8312052113684)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34432510877170,34630172871482), powerIntervalFromScaled (1460377944701/822319104000:ℚ) (34574646847228,34773787966836)⟩,⟨powerIntervalFromScaled (344554820727242251/250000000000000000:ℚ) (15977922620272,15988861664452), powerIntervalFromScaled (710887731778485337/500000000000000000:ℚ) (16720915581795,16733474053635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34226394090057,34421916027253), powerIntervalFromScaled (145651583867/82231910400:ℚ) (34377448229984,34574537956717)⟩,⟨powerIntervalFromScaled (339401901049417251/250000000000000000:ℚ) (15630056850834,15640254928142), powerIntervalFromScaled (700925231272535337/500000000000000000:ℚ) (16379707962890,16391516605374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375157580729/205579776000:ℚ) (36666040195083,36887255474336), powerIntervalFromScaled (250599458381/137053184000:ℚ) (36822778615162,37045671120164)⟩,⟨powerIntervalFromScaled (400393053675067251/250000000000000000:ℚ) (19897916199442,19917920350425), powerIntervalFromScaled (824481889444885337/500000000000000000:ℚ) (20763874943228,20786042834498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8304940711654,8312052113684), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (1460377944701/822319104000:ℚ) (34574646847228,34773787966836), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34717097313029,34917723573142)⟩,⟨powerIntervalFromScaled (1383796043912888091/1000000000000000000:ℚ) (16072456608486,16083598939215), powerIntervalFromScaled (713771249100845037/500000000000000000:ℚ) (16820087003786,16832865333067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (34377448229984,34574537956717), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520)⟩,⟨powerIntervalFromScaled (1364076182188488091/1000000000000000000:ℚ) (15738967605276,15749396459776), powerIntervalFromScaled (704261270519745037/500000000000000000:ℚ) (16493717384955,16505775424995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250599458381/137053184000:ℚ) (36822778615162,37045671120164), powerIntervalFromScaled (188320397207/102789888000:ℚ) (36979876149758,37204452855873)⟩,⟨powerIntervalFromScaled (1608609220706288091/1000000000000000000:ℚ) (20025762343063,20046082523518), powerIntervalFromScaled (828107713237395037/500000000000000000:ℚ) (20897403146628,20919909441920)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (237/256:ℚ) (8459081049574,8465606980758)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34717097313029,34917723573142), powerIntervalFromScaled (1465942979819/822319104000:ℚ) (34859862370373,35061979794135)⟩,⟨powerIntervalFromScaled (694680848844900549/500000000000000000:ℚ) (16166977517689,16178323920473), powerIntervalFromScaled (358324634520219357/250000000000000000:ℚ) (16919253626332,16932252658202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34528859661155,34727524001520), powerIntervalFromScaled (8602639373/4837171200:ℚ) (34680628499898,34880874287625)⟩,⟨powerIntervalFromScaled (685268966251200549/500000000000000000:ℚ) (15848001289235,15858662286278), powerIntervalFromScaled (353796996857469357/250000000000000000:ℚ) (16607862255396,16620171144807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188320397207/102789888000:ℚ) (36979876149758,37204452855873), powerIntervalFromScaled (754764802513/411159552000:ℚ) (37137332912135,37363600804146)⟩,⟨powerIntervalFromScaled (807819790681350549/500000000000000000:ℚ) (20153745381656,20174383126851), powerIntervalFromScaled (415865159770494357/250000000000000000:ℚ) (21031082195589,21053928528545)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8459081049574,8465606980758), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (1465942979819/822319104000:ℚ) (34859862370373,35061979794135), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35002942114905,35206556733385)⟩,⟨powerIntervalFromScaled (1394916225018730963/1000000000000000000:ℚ) (16261483595383,16273034846837), powerIntervalFromScaled (719521781229544797/500000000000000000:ℚ) (17018413638434,17031634208856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (34680628499898,34880874287625), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34832754862346,35034588940781)⟩,⟨powerIntervalFromScaled (1376992837971230963/1000000000000000000:ℚ) (15957156254294,15968050751830), powerIntervalFromScaled (710923391599344797/500000000000000000:ℚ) (16722140882660,16734702065680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (754764802513/411159552000:ℚ) (37137332912135,37363600804146), powerIntervalFromScaled (126041336033/68526592000:ℚ) (37295149015371,37523115087465)⟩,⟨powerIntervalFromScaled (1622663279194930963/1000000000000000000:ℚ) (20281863662045,20302820499358), powerIntervalFromScaled (835349698933544797/500000000000000000:ℚ) (21164910392030,21188098388230)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (239/256:ℚ) (8614750824935,8620672389799)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35002942114905,35206556733385), powerIntervalFromScaled (1471508014937/822319104000:ℚ) (35146336642119,35351454494300)⟩,⟨powerIntervalFromScaled (1400459606765256569/1000000000000000000:ℚ) (16355973097064,16367729964925), powerIntervalFromScaled (18059719383675867/12500000000000000:ℚ) (17117565237090,17131008172856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34832754862346,35034588940781), powerIntervalFromScaled (9789210321/5482127360:ℚ) (34985238864432,35188668086527)⟩,⟨powerIntervalFromScaled (1383440881509356569/1000000000000000000:ℚ) (16066430859909,16077560208492), powerIntervalFromScaled (17856236373959617/12500000000000000:ℚ) (16836551583026,16849366496324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126041336033/68526592000:ℚ) (37295149015371,37523115087465), powerIntervalFromScaled (757731229883/411159552000:ℚ) (37453324572358,37682995828113)⟩,⟨powerIntervalFromScaled (1629680296811856569/1000000000000000000:ℚ) (20410115538172,20431392987102), powerIntervalFromScaled (20974146050942117/12500000000000000:ℚ) (21298886044965,21322417321931)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8614750824935,8620672389799), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (1471508014937/822319104000:ℚ) (35146336642119,35351454494300), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35290046047356,35496673180125)⟩,⟨powerIntervalFromScaled (702995911940392527/500000000000000000:ℚ) (16450444286154,16462407529303), powerIntervalFromScaled (290100096447080997/200000000000000000:ℚ) (17216706627219,17230372745967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (34985238864432,35188668086527), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190)⟩,⟨powerIntervalFromScaled (694941023056042527/500000000000000000:ℚ) (16175823473315,16187189016113), powerIntervalFromScaled (287028869848380997/200000000000000000:ℚ) (16951092680512,16964162753196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757731229883/411159552000:ℚ) (37453324572358,37682995828113), powerIntervalFromScaled (47450902723/25697472000:ℚ) (37611859695800,37843243148175)⟩,⟨powerIntervalFromScaled (818345308452342527/500000000000000000:ℚ) (20538499371023,20560098943197), powerIntervalFromScaled (337031495808080997/200000000000000000:ℚ) (21433007470432,21456883637633)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (241/256:ℚ) (8771952224242,8777250373185)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35290046047356,35496673180125), powerIntervalFromScaled (295414610011/164463820800:ℚ) (35434070425808,35642212893943)⟩,⟨powerIntervalFromScaled (282302571480380147/200000000000000000:ℚ) (16544895433937,16557065802414), powerIntervalFromScaled (364053084156072973/250000000000000000:ℚ) (17315836021602,17329726131833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35138080621891,35343111850190), powerIntervalFromScaled (147431440289/82231910400:ℚ) (35291280250264,35497920356887)⟩,⟨powerIntervalFromScaled (279263262971080147/200000000000000000:ℚ) (16285332469446,16296935542247), powerIntervalFromScaled (360445770729672973/250000000000000000:ℚ) (17065762506807,17079089160428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47450902723/25697472000:ℚ) (37611859695800,37843243148175), powerIntervalFromScaled (253565885751/137053184000:ℚ) (37770754498219,38003857169536)⟩,⟨powerIntervalFromScaled (328738844449260147/200000000000000000:ℚ) (20667013528565,20688936727749), powerIntervalFromScaled (423094191045897973/250000000000000000:ℚ) (21567272991426,21591495650291)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8771952224242,8777250373185), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (295414610011/164463820800:ℚ) (35434070425808,35642212893943), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35578409872513,35788073738675)⟩,⟨powerIntervalFromScaled (708511344224818709/500000000000000000:ℚ) (16639324819500,16651703054519), powerIntervalFromScaled (730956546745976951/500000000000000000:ℚ) (17414951640809,17429066541901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (35291280250264,35497920356887), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35444837864897,35653093731527)⟩,⟨powerIntervalFromScaled (701371835447618709/500000000000000000:ℚ) (16394956230859,16406798162082), powerIntervalFromScaled (724207546388576951/500000000000000000:ℚ) (17180559401179,17194144049741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253565885751/137053184000:ℚ) (37770754498219,38003857169536), powerIntervalFromScaled (381090435469/205579776000:ℚ) (37930009091951,38164838013885)⟩,⟨powerIntervalFromScaled (825345547845368709/500000000000000000:ℚ) (20795656385682,20817904707785), powerIntervalFromScaled (849794760506476951/500000000000000000:ℚ) (21701680937830,21726251681751)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (243/256:ℚ) (8930687418867,8935342949059)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35578409872513,35788073738675), powerIntervalFromScaled (1482638085173/822319104000:ℚ) (35723064482361,35934255817083)⟩,⟨powerIntervalFromScaled (1422521298228865629/1000000000000000000:ℚ) (16733730729665,16746317563634), powerIntervalFromScaled (733801366279971617/500000000000000000:ℚ) (17514051713154,17528392195383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35444837864897,35653093731527), powerIntervalFromScaled (148024725763/82231910400:ℚ) (35598753580937,35808632098810)⟩,⟨powerIntervalFromScaled (1409164097467265629/1000000000000000000:ℚ) (16504693147662,16516775258364), powerIntervalFromScaled (727520180366321617/500000000000000000:ℚ) (17295481710409,17309325760378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381090435469/205579776000:ℚ) (37930009091951,38164838013885), powerIntervalFromScaled (763664084623/411159552000:ℚ) (38089623589146,38326185802713)⟩,⟨powerIntervalFromScaled (1657681220172665629/1000000000000000000:ℚ) (20924426324114,20947001257201), powerIntervalFromScaled (853397865561471617/500000000000000000:ℚ) (21836229646364,21861150060703)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8930687418867,8935342949059), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (1482638085173/822319104000:ℚ) (35723064482361,35934255817083), powerIntervalFromScaled (371355150683/205579776000:ℚ) (35868034350092,36080759231767)⟩,⟨powerIntervalFromScaled (142800866802708831/100000000000000000:ℚ) (16828111458923,16840907615462), powerIntervalFromScaled (1473281233638487277/1000000000000000000:ℚ) (17613134474619,17627701319169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (35598753580937,35808632098810), powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228)⟩,⟨powerIntervalFromScaled (141557757788468831/100000000000000000:ℚ) (16614541617413,16626865221299), powerIntervalFromScaled (1461658868784587277/1000000000000000000:ℚ) (17410527788710,17424632639017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763664084623/411159552000:ℚ) (38089623589146,38326185802713), powerIntervalFromScaled (63762274859/34263296000:ℚ) (38249598101775,38487900657315)⟩,⟨powerIntervalFromScaled (166466457870558831/100000000000000000:ℚ) (21053321732376,21076224756672), powerIntervalFromScaled (1713995376193287277/1000000000000000000:ℚ) (21970917460509,21996189122608)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (245/256:ℚ) (9090958565276,9094952121544)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (35868034350092,36080759231767), powerIntervalFromScaled (1488203120291/822319104000:ℚ) (36013319570296,36227584085168)⟩,⟨powerIntervalFromScaled (179185597401850583/125000000000000000:ℚ) (16922465309388,16935471503344), powerIntervalFromScaled (295789715325244949/200000000000000000:ℚ) (17712198168800,17726992147784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35753027513342,35964535583228), powerIntervalFromScaled (49539337079/27410636800:ℚ) (35907659776875,36120804309067)⟩,⟨powerIntervalFromScaled (177748011942475583/125000000000000000:ℚ) (16724500045082,16737066448508), powerIntervalFromScaled (293654119803224949/200000000000000000:ℚ) (17525695997655,17540063039704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63762274859/34263296000:ℚ) (38249598101775,38487900657315), powerIntervalFromScaled (766630511993/411159552000:ℚ) (38409932741623,38649982698793)⟩,⟨powerIntervalFromScaled (208955144297888083/125000000000000000:ℚ) (21182341005727,21205573593631), powerIntervalFromScaled (344237687597744949/200000000000000000:ℚ) (22105742730458,22131367209647)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9090958565276,9094952121544), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (1488203120291/822319104000:ℚ) (36013319570296,36227584085168), powerIntervalFromScaled (29819712757/16446382080:ℚ) (36158920237414,36374730479567)⟩,⟨powerIntervalFromScaled (719474806621796541/500000000000000000:ℚ) (17016790590720,17030007528185), powerIntervalFromScaled (371151185377272689/250000000000000000:ℚ) (17811241046843,17826262923318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (35907659776875,36120804309067), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36062650486103,36277438400405)⟩,⟨powerIntervalFromScaled (714191816950746541/500000000000000000:ℚ) (16834566842942,16847377344931), powerIntervalFromScaled (368718883398222689/250000000000000000:ℚ) (17640984706095,17655615323774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (766630511993/411159552000:ℚ) (38409932741623,38649982698793), powerIntervalFromScaled (22591580167/12092928000:ℚ) (38570627620296,38812432048050)⟩,⟨powerIntervalFromScaled (839305465188146541/500000000000000000:ℚ) (21311482546076,21335046162164), powerIntervalFromScaled (432093724589347689/250000000000000000:ℚ) (22240703813038,22266682670640)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (247/256:ℚ) (9252767805254,9256079880952)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (36158920237414,36374730479567), powerIntervalFromScaled (1493768155409/822319104000:ℚ) (36304836445741,36522198517089)⟩,⟨powerIntervalFromScaled (180550393955790489/125000000000000000:ℚ) (17111085620075,17124513998405), powerIntervalFromScaled (59609988334415141/40000000000000000:ℚ) (17910261367397,17925511895382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36062650486103,36277438400405), powerIntervalFromScaled (149211296711/82231910400:ℚ) (36217999755407,36434437981116)⟩,⟨powerIntervalFromScaled (179347022064402989/125000000000000000:ℚ) (16944740430512,16957796322758), powerIntervalFromScaled (59258946190523141/40000000000000000:ℚ) (17756392290101,17771287859787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22591580167/12092928000:ℚ) (38570627620296,38812432048050), powerIntervalFromScaled (256532313121/137053184000:ℚ) (38731682849215,38975248825800)⟩,⟨powerIntervalFromScaled (210696736241815489/125000000000000000:ℚ) (21440744761948,21464640862986), powerIntervalFromScaled (69422189569259141/40000000000000000:ℚ) (22375799071676,22402133861015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9252767805254,9256079880952), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (1493768155409/822319104000:ℚ) (36304836445741,36522198517089), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36451068289421,36669988299698)⟩,⟨powerIntervalFromScaled (1449845376036106231/1000000000000000000:ℚ) (17205348722048,17218989229877), powerIntervalFromScaled (747941728669555837/500000000000000000:ℚ) (18009257396544,18024737321032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (36217999755407,36434437981116), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870)⟩,⟨powerIntervalFromScaled (1441161707002706231/1000000000000000000:ℚ) (17055019234487,17068321801362), powerIntervalFromScaled (744032472428155837/500000000000000000:ℚ) (17871917132888,17887079023452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (256532313121/137053184000:ℚ) (38731682849215,38975248825800), powerIntervalFromScaled (96385019131/51394944000:ℚ) (38893098539624,39138433152559)⟩,⟨powerIntervalFromScaled (1692530016383506231/1000000000000000000:ℚ) (21570126068400,21594356103350), powerIntervalFromScaled (871363971312605837/500000000000000000:ℚ) (22511026876315,22537719142723)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36451068289421,36669988299698), powerIntervalFromScaled (751057854043/411159552000:ℚ) (36744479258690,36966533507251)⟩,⟨powerIntervalFromScaled (289208210464710197/200000000000000000:ℚ) (17139438009364,17152930112117), powerIntervalFromScaled (758174663247383809/500000000000000000:ℚ) (18370327350025,18386650675240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36373707698971,36591803174870), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36686200064679,36907630895164)⟩,⟨powerIntervalFromScaled (287660998655710197/200000000000000000:ℚ) (17005655583217,17018847602694), powerIntervalFromScaled (755229532643033809/500000000000000000:ℚ) (18266176563135,18282255533807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96385019131/51394944000:ℚ) (38893098539624,39138433152559), powerIntervalFromScaled (129007763403/68526592000:ℚ) (39217011748983,39465904934217)⟩,⟨powerIntervalFromScaled (338048815468770197/200000000000000000:ℚ) (21527581387470,21551701488623), powerIntervalFromScaled (883143234595683809/500000000000000000:ℚ) (22956950765617,22984830230039)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (36744479258690,36966533507251), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37039153895451,37264366914806)⟩,⟨powerIntervalFromScaled (45524463662111821/31250000000000000:ℚ) (17325746932312,17339659482863), powerIntervalFromScaled (381906244463728939/250000000000000000:ℚ) (18570222051735,18587016779579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36686200064679,36907630895164), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575)⟩,⟨powerIntervalFromScaled (22671170590413723/15625000000000000:ℚ) (17224586793421,17238270687586), powerIntervalFromScaled (380920135257953939/250000000000000000:ℚ) (18500217496693,18516846775819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129007763403/68526592000:ℚ) (39217011748983,39465904934217), powerIntervalFromScaled (194253251947/102789888000:ℚ) (39542368134727,39794848353329)⟩,⟨powerIntervalFromScaled (26625563847138723/15625000000000000:ℚ) (21784672726441,21809459008782), powerIntervalFromScaled (445168280426803939/250000000000000000:ℚ) (23230619673454,23259234032523)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37039153895451,37264366914806), powerIntervalFromScaled (756622889161/411159552000:ℚ) (37335092947606,37563489332450)⟩,⟨powerIntervalFromScaled (1467478965643027841/1000000000000000000:ℚ) (17511894099023,17526229661125), powerIntervalFromScaled (1538855484216202483/1000000000000000000:ℚ) (18769993437676,18787262424407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37000128492922,37224922546575), powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164)⟩,⟨powerIntervalFromScaled (1463576425390127841/1000000000000000000:ℚ) (17443904601339,17458085322806), powerIntervalFromScaled (1536874462087602483/1000000000000000000:ℚ) (18734705500667,18751890486254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194253251947/102789888000:ℚ) (39542368134727,39794848353329), powerIntervalFromScaled (389989717579/205579776000:ℚ) (39869168580359,40125264367150)⟩,⟨powerIntervalFromScaled (1717800389570627841/1000000000000000000:ℚ) (22042205433302,22067663494648), powerIntervalFromScaled (1795032987686202483/1000000000000000000:ℚ) (23504797020624,23534152374039)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (37335092947606,37563489332450), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (739064647380187231/500000000000000000:ℚ) (17697866498242,17712627567112), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37315493890380,37543679111164), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (738084694518887231/500000000000000000:ℚ) (17663596785485,17678279229005), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (389989717579/205579776000:ℚ) (39869168580359,40125264367150), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40197413966557,40457153929907)⟩,⟨powerIntervalFromScaled (865768429017837231/500000000000000000:ℚ) (22300167167012,22326302543447), powerIntervalFromScaled (1809365926628356127/1000000000000000000:ℚ) (23779470035572,23809572419199)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T4Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T4Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T4Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T4Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T4Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T4Pack4Fast.wy smallRowParametersB6T4Pack4Fast.wz smallRowParametersB6T4Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T5Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(6194801273129/8000000000000:ℚ),(3315441273129/8000000000000:ℚ),(216813/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (12240313/401523000:ℚ) (5134026995,5316396056)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113013914307559511/200000000000000000:ℚ) (4338446963603,4343733535286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (559686231/4282912000:ℚ) (120827523324,123311567630)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106582072298699511/200000000000000000:ℚ) (3982035857455,3987386567934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (232871063/1606092000:ℚ) (151397562009,154349572377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106582072298699511/200000000000000000:ℚ) (3982035857455,3987386567934)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5134026995,5316396056), powerIntervalFromScaled (257351689/1606092000:ℚ) (188070998664,191546519331)⟩,⟨powerIntervalFromScaled (100549081276312221/200000000000000000:ℚ) (3656649615617,3662018319355), powerIntervalFromScaled (14409996520667139/20000000000000000:ℚ) (6190470233808,6194801195753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (120827523324,123311567630), powerIntervalFromScaled (6508454567/25697472000:ℚ) (507907730523,514930893421)⟩,⟨powerIntervalFromScaled (94081393794512221/200000000000000000:ℚ) (3317731396192,3323073827831), powerIntervalFromScaled (14178609528009139/20000000000000000:ℚ) (6045589687553,6050028228645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (151397562009,154349572377), powerIntervalFromScaled (882523/3212184:ℚ) (605994372676,613874134889)⟩,⟨powerIntervalFromScaled (92102528965152221/200000000000000000:ℚ) (3216139472285,3221464413887), powerIntervalFromScaled (14117469450639139/20000000000000000:ℚ) (6007489221719,6011955218457)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1606092000:ℚ) (188070998664,191546519331), powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929)⟩,⟨powerIntervalFromScaled (65011621749554209/100000000000000000:ℚ) (5326142222297,5331037495961), powerIntervalFromScaled (171659629870515673/200000000000000000:ℚ) (7996779285871,7999386678418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (507907730523,514930893421), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1196245480243,1208008488143)⟩,⟨powerIntervalFromScaled (59829648547414209/100000000000000000:ℚ) (4716686715906,4721858552224), powerIntervalFromScaled (165262895233335673/200000000000000000:ℚ) (7564613302996,7567692901866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (605994372676,613874134889), powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343)⟩,⟨powerIntervalFromScaled (57754198405414209/100000000000000000:ℚ) (4479252855450,4484502118458), powerIntervalFromScaled (163301162390275673/200000000000000000:ℚ) (7433608556703,7436824285354)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (681324446802,689811167929), powerIntervalFromScaled (2071358941/6424368000:ℚ) (857594818191,867357021768)⟩,⟨powerIntervalFromScaled (788626592264388151/1000000000000000000:ℚ) (7065236486149,7068816774224), powerIntervalFromScaled (420860111862645103/500000000000000000:ℚ) (7771828478222,7774686029116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1196245480243,1208008488143), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1418055735201,1430877808118)⟩,⟨powerIntervalFromScaled (732274513629388151/1000000000000000000:ℚ) (6339032167900,6343247686690), powerIntervalFromScaled (395114060190595103/500000000000000000:ℚ) (7086236869350,7089797113059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343), powerIntervalFromScaled (561399637/1284873600:ℚ) (1658415835225,1672204233935)⟩,⟨powerIntervalFromScaled (708141871047688151/1000000000000000000:ℚ) (6035753739930,6040199402518), powerIntervalFromScaled (384786393214595103/500000000000000000:ℚ) (6816909473373,6820719812423)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (2071358941/6424368000:ℚ) (857594818191,867357021768), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1055900582963,1066896923247)⟩,⟨powerIntervalFromScaled (200376546264475783/250000000000000000:ℚ) (7234679919767,7238095907787), powerIntervalFromScaled (106797832234896823/125000000000000000:ℚ) (7943465771210,7946133294725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1418055735201,1430877808118), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1660329146621,1674124557468)⟩,⟨powerIntervalFromScaled (185195855408950783/250000000000000000:ℚ) (6447081073048,6451209436377), powerIntervalFromScaled (99792070772271823/125000000000000000:ℚ) (7192862734428,7196319812961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1658415835225,1672204233935), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1937237882381,1951946113856)⟩,⟨powerIntervalFromScaled (178250316499250783/250000000000000000:ℚ) (6096443474582,6100844825008), powerIntervalFromScaled (96787569521971823/125000000000000000:ℚ) (6878263625397,6882018333446)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1055900582963,1066896923247), powerIntervalFromScaled (497627963/1284873600:ℚ) (1276604245168,1288771253943)⟩,⟨powerIntervalFromScaled (809708170145709201/1000000000000000000:ℚ) (7343245065018,7346552735634), powerIntervalFromScaled (862412283962764319/1000000000000000000:ℚ) (8052918970020,8055462484447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1660329146621,1674124557468), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1923320327156,1937987282892)⟩,⟨powerIntervalFromScaled (744786567250809201/1000000000000000000:ℚ) (6498113825998,6502200104618), powerIntervalFromScaled (801969427596964319/1000000000000000000:ℚ) (7240797959624,7244207906342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1937237882381,1951946113856), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2239549394559,2255045436935)⟩,⟨powerIntervalFromScaled (713080751846509201/1000000000000000000:ℚ) (6097437781838,6101838398924), powerIntervalFromScaled (774278554020964319/1000000000000000000:ℚ) (6877977691965,6881732661131)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1276604245168,1288771253943), powerIntervalFromScaled (5184670067/12848736000:ℚ) (1395461181564,1408183180522)⟩,⟨powerIntervalFromScaled (412869540557499379/500000000000000000:ℚ) (7556908335571,7559996032876), powerIntervalFromScaled (17067409583989881/20000000000000000:ℚ) (7929702268245,7932385230758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1923320327156,1937987282892), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2062660653173,2077720396322)⟩,⟨powerIntervalFromScaled (379392679767499379/500000000000000000:ℚ) (6677570060396,6681503741135), powerIntervalFromScaled (15773977420013881/20000000000000000:ℚ) (7066183831616,7069763217429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2239549394559,2255045436935), powerIntervalFromScaled (1331189711/2569747200:ℚ) (2399598186311,2415433189690)⟩,⟨powerIntervalFromScaled (362507040099099379/500000000000000000:ℚ) (6247295020056,6251582431960), powerIntervalFromScaled (15141519285207881/20000000000000000:ℚ) (6655573807028,6659526573678)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (5184670067/12848736000:ℚ) (1395461181564,1408183180522), powerIntervalFromScaled (674132563/1606092000:ℚ) (1520041706753,1533295126769)⟩,⟨powerIntervalFromScaled (826316285039391451/1000000000000000000:ℚ) (7564637529064,7567717102452), powerIntervalFromScaled (170783518756231719/200000000000000000:ℚ) (7937140938851,7939815561467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2062660653173,2077720396322), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2207269459186,2222690853064)⟩,⟨powerIntervalFromScaled (757376712409891451/1000000000000000000:ℚ) (6659442125950,6663391543767), powerIntervalFromScaled (157439529324051719/200000000000000000:ℚ) (7046515786645,7050113866521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1331189711/2569747200:ℚ) (2399598186311,2415433189690), powerIntervalFromScaled (429021187/803046000:ℚ) (2565618908931,2581753441240)⟩,⟨powerIntervalFromScaled (721470453592291451/1000000000000000000:ℚ) (6202674483558,6206996156124), powerIntervalFromScaled (150700778661291719/200000000000000000:ℚ) (6609683130280,6613675374348)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1520041706753,1533295126769), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1650384300998,1664143153241)⟩,⟨powerIntervalFromScaled (825726388294682913/1000000000000000000:ℚ) (7556738397285,7559826273078), powerIntervalFromScaled (853300717254550771/1000000000000000000:ℚ) (7928753930668,7931437955684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2207269459186,2222690853064), powerIntervalFromScaled (105623368613/205579776000:ℚ) (2357174790270,2372924888429)⟩,⟨powerIntervalFromScaled (754848214775882913/1000000000000000000:ℚ) (6626941941084,6630919392567), powerIntervalFromScaled (784577942011250771/1000000000000000000:ℚ) (7012235739309,7015866210329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2565618908931,2581753441240), powerIntervalFromScaled (7072729429/12848736000:ℚ) (2737642946960,2754035530455)⟩,⟨powerIntervalFromScaled (716737150573282913/1000000000000000000:ℚ) (6143231958074,6147598544753), powerIntervalFromScaled (748742997036750771/1000000000000000000:ℚ) (6548675969548,6552719975600)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1650384300998,1664143153241), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1786526229052,1800762167916)⟩,⟨powerIntervalFromScaled (411984882379512257/500000000000000000:ℚ) (7533231449004,7536343960629), powerIntervalFromScaled (851520267750079593/1000000000000000000:ℚ) (7904562813227,7907273885665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105623368613/205579776000:ℚ) (2357174790270,2372924888429), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2512403984574,2528448068552)⟩,⟨powerIntervalFromScaled (375600587347712257/500000000000000000:ℚ) (6580153239545,6584170641395), powerIntervalFromScaled (780841218822879593/1000000000000000000:ℚ) (6963430640374,6967106805678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7072729429/12848736000:ℚ) (2737642946960,2754035530455), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2915700903621,2932308057127)⟩,⟨powerIntervalFromScaled (355407587918962257/500000000000000000:ℚ) (6069117281051,6073538692987), powerIntervalFromScaled (742794403153879593/1000000000000000000:ℚ) (6472701477323,6476808785795)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1786526229052,1800762167916), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2076351549351,2091447489639)⟩,⟨powerIntervalFromScaled (403110442507590517/500000000000000000:ℚ) (7297023274201,7300377349007), powerIntervalFromScaled (107333682394952113/125000000000000000:ℚ) (8001840913246,8004442569945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2512403984574,2528448068552), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2838940006569,2855460996577)⟩,⟨powerIntervalFromScaled (364909767160690517/500000000000000000:ℚ) (6307965631546,6312205714791), powerIntervalFromScaled (98260210450927113/125000000000000000:ℚ) (7031906426417,7035518340424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2915700903621,2932308057127), powerIntervalFromScaled (384895037/642436800:ℚ) (3290037325690,3306935361054)⟩,⟨powerIntervalFromScaled (342336048936840517/500000000000000000:ℚ) (5745359125950,5750004349849), powerIntervalFromScaled (93218998962839613/125000000000000000:ℚ) (6510440257539,6514516283296)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2076351549351,2091447489639), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2389794379643,2405610071847)⟩,⟨powerIntervalFromScaled (397851911456471109/500000000000000000:ℚ) (7158186994276,7161677877440), powerIntervalFromScaled (84815623052086269/100000000000000000:ℚ) (7858919268346,7861681079604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2838940006569,2855460996577), powerIntervalFromScaled (20229175753/34263296000:ℚ) (3187083466483,3203922090659)⟩,⟨powerIntervalFromScaled (357936310515871109/500000000000000000:ℚ) (6132394464235,6136769149506), powerIntervalFromScaled (77189738479906269/100000000000000000:ℚ) (6847054972786,6850838078420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3290037325690,3306935361054), powerIntervalFromScaled (4057340807/6424368000:ℚ) (3688858876509,3705850797786)⟩,⟨powerIntervalFromScaled (332839875159521109/500000000000000000:ℚ) (5513707802841,5518496928225), powerIntervalFromScaled (72678765288696269/100000000000000000:ℚ) (6269665414742,6273935475164)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2389794379643,2405610071847), powerIntervalFromScaled (882523/1606092:ℚ) (2727116442618,2743494701224)⟩,⟨powerIntervalFromScaled (156104812809787291/200000000000000000:ℚ) (6959293271239,6962973287333), powerIntervalFromScaled (833027956599930903/1000000000000000000:ℚ) (7654695144712,7657679216417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20229175753/34263296000:ℚ) (3187083466483,3203922090659), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3557031141540,3574015139528)⟩,⟨powerIntervalFromScaled (139494404043707291/200000000000000000:ℚ) (5903172705320,5907712065160), powerIntervalFromScaled (753299047915930903/1000000000000000000:ℚ) (6607054513147,6611049004454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4057340807/6424368000:ℚ) (3688858876509,3705850797786), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294)⟩,⟨powerIntervalFromScaled (128389502468387291/200000000000000000:ℚ) (5228521855643,5233468586834), powerIntervalFromScaled (703121506913330903/1000000000000000000:ℚ) (5973255817667,5977746183126)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2727116442618,2743494701224), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (87719641158128469/200000000000000000:ℚ) (2994725767565,2999996161293), powerIntervalFromScaled (427489177869212769/500000000000000000:ℚ) (7951569540218,7954227957204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3557031141540,3574015139528), powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905)⟩,⟨powerIntervalFromScaled (67580847613628469/200000000000000000:ℚ) (2044760964626,2049499658391), powerIntervalFromScaled (385993442923112769/500000000000000000:ℚ) (6848216467799,6851998520264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (358225694804362769/500000000000000000:ℚ) (6139649070783,6144018337951)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (429021187/401523000:ℚ) (11538239654274,11545885287893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (110571523969331531/200000000000000000:ℚ) (4201968479725,4207284855725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7322735929632,7333258562905), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12563227230475,12576506419480)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90375262535631531/200000000000000000:ℚ) (3128285755197,3133591802618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11538239654274,11545885287893), powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (667297345975330903/1000000000000000000:ℚ) (5533319980533,5538097464293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12563227230475,12576506419480), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19324308078704,19383335280247)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (754960922588930903/1000000000000000000:ℚ) (6628389565494,6632365773234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420)⟩,⟨powerIntervalFromScaled (57591969664288151/1000000000000000000:ℚ) (153622708822,154561081955), powerIntervalFromScaled (1031130733006230903/1000000000000000000:ℚ) (10458010927632,10458694942096)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18454277326603,18506699514111), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22570727118519,22655953002134)⟩,⟨powerIntervalFromScaled (30914506694874209/100000000000000000:ℚ) (1795255881615,1799757870993), powerIntervalFromScaled (177464109886475673/200000000000000000:ℚ) (8395445605519,8397587171766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19324308078704,19383335280247), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23294918987081,23386298452952)⟩,⟨powerIntervalFromScaled (39614814215884209/100000000000000000:ℚ) (2580361761173,2585464363131), powerIntervalFromScaled (192071018902835673/200000000000000000:ℚ) (9425370683973,9426184161482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420), powerIntervalFromScaled (252516587/160609200:ℚ) (26575540285075,26696067852642)⟩,⟨powerIntervalFromScaled (67012218761954209/100000000000000000:ℚ) (5567621935338,5572378814404), powerIntervalFromScaled (258266406896635673/200000000000000000:ℚ) (14528055004537,14535981833171)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22570727118519,22655953002134), powerIntervalFromScaled (978180511/642436800:ℚ) (24796556044407,24901026614899)⟩,⟨powerIntervalFromScaled (627388434063382113/1000000000000000000:ℚ) (5055957447551,5060988609876), powerIntervalFromScaled (19114717804455139/20000000000000000:ℚ) (9359121144244,9360025185513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23294918987081,23386298452952), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25430225439717,25540349242231)⟩,⟨powerIntervalFromScaled (699807620919582113/1000000000000000000:ℚ) (5932114598809,5936633871826), powerIntervalFromScaled (20393363059119139/20000000000000000:ℚ) (10288615688847,10289043231818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26575540285075,26696067852642), powerIntervalFromScaled (5258722177/3212184000:ℚ) (29000961413822,29144270801080)⟩,⟨powerIntervalFromScaled (1027869750718982113/1000000000000000000:ℚ) (10409731005049,10410341509912), powerIntervalFromScaled (27601206176817139/20000000000000000:ℚ) (16009111160194,16020117182179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24796556044407,24901026614899), powerIntervalFromScaled (79676453/50190375:ℚ) (27135175289076,27260870952637)⟩,⟨powerIntervalFromScaled (149235132551072221/200000000000000000:ℚ) (6515851975601,6519923489261), powerIntervalFromScaled (1098280237669137637/1000000000000000000:ℚ) (11467665012383,11469958812346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25430225439717,25540349242231), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27666411471550,27797062890515)⟩,⟨powerIntervalFromScaled (161908520457272221/200000000000000000:ℚ) (7341048478528,7344358364012), powerIntervalFromScaled (1151899431456937637/1000000000000000000:ℚ) (12294651029977,12298360870985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (29000961413822,29144270801080), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31540489365014,31708668333172)⟩,⟨powerIntervalFromScaled (233323239939372221/200000000000000000:ℚ) (12524788485068,12528907106414), powerIntervalFromScaled (1543059975722637637/1000000000000000000:ℚ) (18844957390613,18862405147307)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27135175289076,27260870952637), powerIntervalFromScaled (10406976421/6424368000:ℚ) (28347018454333,28484088604514)⟩,⟨powerIntervalFromScaled (231048999149326307/250000000000000000:ℚ) (8910747169399,8912245938783), powerIntervalFromScaled (223333832687819511/200000000000000000:ℚ) (11749234102491,11752000538872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27666411471550,27797062890515), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28822532595453,28964132699169)⟩,⟨powerIntervalFromScaled (244329903711176307/250000000000000000:ℚ) (9669943509520,9670416817336), powerIntervalFromScaled (232934714580919511/200000000000000000:ℚ) (12494333065485,12498397232888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31540489365014,31708668333172), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32853266756377,33034681762309)⟩,⟨powerIntervalFromScaled (341181851047776307/250000000000000000:ℚ) (15749945371449,15760397548681), powerIntervalFromScaled (314345695843719511/200000000000000000:ℚ) (19358605813772,19377290144960)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406976421/6424368000:ℚ) (28347018454333,28484088604514), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29587340545513,29736303205445)⟩,⟨powerIntervalFromScaled (986886315695501519/1000000000000000000:ℚ) (9808735399651,9809011644165), powerIntervalFromScaled (59297003901036549/50000000000000000:ℚ) (12829007046658,12833675511210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28822532595453,28964132699169), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30004108980120,30157122789074)⟩,⟨powerIntervalFromScaled (1034437729807501519/1000000000000000000:ℚ) (10507044021076,10507803025572), powerIntervalFromScaled (61401101819181549/50000000000000000:ℚ) (13499416274817,13505333351559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32853266756377,33034681762309), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34194836017417,34390030807010)⟩,⟨powerIntervalFromScaled (1437511145899901519/1000000000000000000:ℚ) (16991946017598,17005107372386), powerIntervalFromScaled (82565641908861549/50000000000000000:ℚ) (20807099772677,20829377072531)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29587340545513,29736303205445), powerIntervalFromScaled (2164751459/1284873600:ℚ) (30856232051958,31017612658851)⟩,⟨powerIntervalFromScaled (524877709976196059/500000000000000000:ℚ) (10735101519958,10736213683965), powerIntervalFromScaled (39232482778706821/31250000000000000:ℚ) (13941958196632,13948726342787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30004108980120,30157122789074), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31211216498580,31376115255604)⟩,⟨powerIntervalFromScaled (545716131706546059/500000000000000000:ℚ) (11363361631729,11365482904158), powerIntervalFromScaled (20176401696779973/15625000000000000:ℚ) (14527359384808,14535284817449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34194836017417,34390030807010), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35565282638173,35774808024389)⟩,⟨powerIntervalFromScaled (755252483571396059/500000000000000000:ℚ) (18266987471002,18283068340843), powerIntervalFromScaled (54098718296013071/31250000000000000:ℚ) (22293058315761,22319174968119)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (30856232051958,31017612658851), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32153781982766,32328113285537)⟩,⟨powerIntervalFromScaled (111279618902793411/100000000000000000:ℚ) (11689752622468,11692418383932), powerIntervalFromScaled (662579484418363263/500000000000000000:ℚ) (15087339797372,15096404593641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31211216498580,31376115255604), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32443929858181,32621190947755)⟩,⟨powerIntervalFromScaled (114829463369013411/100000000000000000:ℚ) (12238485659166,12242096689047), powerIntervalFromScaled (677233367529263263/500000000000000000:ℚ) (15577260488805,15587347092135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35565282638173,35774808024389), powerIntervalFromScaled (367743343/200761500:ℚ) (36964690800186,37189104571631)⟩,⟨powerIntervalFromScaled (158370124764943411/100000000000000000:ℚ) (19574405710890,19593615549281), powerIntervalFromScaled (905629048723063263/500000000000000000:ℚ) (23815806297512,23846007854283)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32153781982766,32328113285537), powerIntervalFromScaled (22272685901/12848736000:ℚ) (32813331280756,32994339970044)⟩,⟨powerIntervalFromScaled (151201887011752939/125000000000000000:ℚ) (13204849770848,13210212081494), powerIntervalFromScaled (66386737546648587/50000000000000000:ℚ) (15130199360086,15139352628202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32443929858181,32621190947755), powerIntervalFromScaled (119216781031/68526592000:ℚ) (33069911765237,33253534938071)⟩,⟨powerIntervalFromScaled (154828735454440439/125000000000000000:ℚ) (13670102244303,13676345096358), powerIntervalFromScaled (67682712386783587/50000000000000000:ℚ) (15563612180521,15573670009446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36964690800186,37189104571631), powerIntervalFromScaled (23743964389/12848736000:ℚ) (37675281418752,37907350709112)⟩,⟨powerIntervalFromScaled (211338247229502939/125000000000000000:ℚ) (21536175897329,21560318196445), powerIntervalFromScaled (90951791241988587/50000000000000000:ℚ) (23965349388586,23995959948992)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (22272685901/12848736000:ℚ) (32813331280756,32994339970044), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33480077918819,33667899879027)⟩,⟨powerIntervalFromScaled (248391356003971129/200000000000000000:ℚ) (13723772983523,13730118919138), powerIntervalFromScaled (1362043384907956849/1000000000000000000:ℚ) (15704715913710,15715072071095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (33069911765237,33253534938071), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33702322639121,33892429509125)⟩,⟨powerIntervalFromScaled (253522965693591129/200000000000000000:ℚ) (14139918333833,14147073878355), powerIntervalFromScaled (1384496347917756849/1000000000000000000:ℚ) (16084340179064,16095508121985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (37675281418752,37907350709112), powerIntervalFromScaled (11976177413/6424368000:ℚ) (38393143419590,38633010251851)⟩,⟨powerIntervalFromScaled (345630358763891129/200000000000000000:ℚ) (22236510033553,22262477861113), powerIntervalFromScaled (1858554422190356849/1000000000000000000:ℚ) (24729719575495,24762441869580)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33480077918819,33667899879027), powerIntervalFromScaled (907578671/513949440:ℚ) (34154032629488,34348804631636)⟩,⟨powerIntervalFromScaled (1274339151071988091/1000000000000000000:ℚ) (14249626173042,14256998160705), powerIntervalFromScaled (1396401138225557179/1000000000000000000:ℚ) (16286777689395,16298383904165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33702322639121,33892429509125), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34341171507245,34537884434411)⟩,⟨powerIntervalFromScaled (1296563623102188091/1000000000000000000:ℚ) (14614116242272,14622216156911), powerIntervalFromScaled (1415309118503057179/1000000000000000000:ℚ) (16609938905169,16622252368968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (38393143419590,38633010251851), powerIntervalFromScaled (24160745263/12848736000:ℚ) (39118286976211,39366094220812)⟩,⟨powerIntervalFromScaled (1765645701149088091/1000000000000000000:ℚ) (22944785625189,22972632532530), powerIntervalFromScaled (1898130097143157179/1000000000000000000:ℚ) (25502737087537,25537630196866)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (907578671/513949440:ℚ) (34154032629488,34348804631636), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34835206062049,35037065757963)⟩,⟨powerIntervalFromScaled (653380711308842527/500000000000000000:ℚ) (14782333272746,14790773642407), powerIntervalFromScaled (357701783615919357/250000000000000000:ℚ) (16876308475582,16889211825139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34341171507245,34537884434411), powerIntervalFromScaled (30591779553/17131648000:ℚ) (34986467331046,35189909416843)⟩,⟨powerIntervalFromScaled (662737655196692527/500000000000000000:ℚ) (15092601476422,15101677124403), powerIntervalFromScaled (361522875087919357/250000000000000000:ℚ) (17140311509888,17153805576999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (39118286976211,39366094220812), powerIntervalFromScaled (243691357/128487360:ℚ) (39850722188047,40106613557658)⟩,⟨powerIntervalFromScaled (901593428644992527/500000000000000000:ℚ) (23660932394673,23690711817556), powerIntervalFromScaled (484440478608294357/250000000000000000:ℚ) (26284330588832,26321453488247)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34835206062049,35037065757963), powerIntervalFromScaled (23106247649/12848736000:ℚ) (35523608783941,35732694700535)⟩,⟨powerIntervalFromScaled (133922282599588831/100000000000000000:ℚ) (15321820644025,15331371627819), powerIntervalFromScaled (366315129320872973/250000000000000000:ℚ) (17473234375373,17487481845565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (34986467331046,35189909416843), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35638219007041,35848514089873)⟩,⟨powerIntervalFromScaled (135434895289558831/100000000000000000:ℚ) (15575281728950,15585364159423), powerIntervalFromScaled (369210614054322973/250000000000000000:ℚ) (17675363264093,17690072692602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39850722188047,40106613557658), powerIntervalFromScaled (24577526137/12848736000:ℚ) (40590459081617,40854579125996)⟩,⟨powerIntervalFromScaled (184077443859568831/100000000000000000:ℚ) (24384881847284,24416647105622), powerIntervalFromScaled (494362239957397973/250000000000000000:ℚ) (27074430489378,27113842046458)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (35523608783941,35732694700535), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36219251282124,36435702815770)⟩,⟨powerIntervalFromScaled (1371722609856106231/1000000000000000000:ℚ) (15868016931400,15878720663045), powerIntervalFromScaled (299952089937284949/200000000000000000:ℚ) (18077483673554,18093122157914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35638219007041,35848514089873), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36296435367840,36513708018580)⟩,⟨powerIntervalFromScaled (1383183632166106231/1000000000000000000:ℚ) (16062066766891,16073186715340), powerIntervalFromScaled (301512193993484949/200000000000000000:ℚ) (18215001453995,18230960677815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (40590459081617,40854579125996), powerIntervalFromScaled (12392958287/6424368000:ℚ) (41337507611674,41610001712600)⟩,⟨powerIntervalFromScaled (1878407639623706231/1000000000000000000:ℚ) (25116567184230,25150371481855), powerIntervalFromScaled (403438067873884949/200000000000000000:ℚ) (27872968862164,27914727836720)⟩⟩])

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36219251282124,36435702815770), powerIntervalFromScaled (23523028523/12848736000:ℚ) (36922143964404,37146101375386)⟩,⟨powerIntervalFromScaled (43883126235343071/31250000000000000:ℚ) (16420852929572,16432751443846), powerIntervalFromScaled (767153056654133809/500000000000000000:ℚ) (18688986714208,18706063013267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36296435367840,36513708018580), powerIntervalFromScaled (7383379729/4030976000:ℚ) (36961125183148,37185500700725)⟩,⟨powerIntervalFromScaled (44124326503205571/31250000000000000:ℚ) (16552868328457,16565056217166), powerIntervalFromScaled (769123022921083809/500000000000000000:ℚ) (18759135284242,18776378413336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (41337507611674,41610001712600), powerIntervalFromScaled (24994307011/12848736000:ℚ) (42091877662322,42372892028593)⟩,⟨powerIntervalFromScaled (59877677265186821/31250000000000000:ℚ) (25855923221696,25891819646165), powerIntervalFromScaled (1028492589314483809/500000000000000000:ℚ) (28679879365787,28724044409403)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (36922143964404,37146101375386), powerIntervalFromScaled (47254447483/25697472000:ℚ) (37276312355699,37504075571432)⟩,⟨powerIntervalFromScaled (1455777972538327841/1000000000000000000:ℚ) (17308291315177,17322164348222), powerIntervalFromScaled (1532914108114402483/1000000000000000000:ℚ) (18664222570666,18681240066664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (36961125183148,37185500700725), powerIntervalFromScaled (756255069539/411159552000:ℚ) (37295900359816,37523874524235)⟩,⟨powerIntervalFromScaled (1459676094412727841/1000000000000000000:ℚ) (17376037014970,17390063560296), powerIntervalFromScaled (1534894003394702483/1000000000000000000:ℚ) (18699448546239,18716549701610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (42091877662322,42372892028593), powerIntervalFromScaled (50197004459/25697472000:ℚ) (42471811327598,42757140911938)⟩,⟨powerIntervalFromScaled (1972751342330127841/1000000000000000000:ℚ) (26980524489769,27019662244344), powerIntervalFromScaled (2058220642165002483/1000000000000000000:ℚ) (28705046612711,28749287240460)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (47254447483/25697472000:ℚ) (37276312355699,37504075571432), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (736125617784837231/500000000000000000:ℚ) (17595149204739,17609674899789), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (37295900359816,37523874524235), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (737105017990687231/500000000000000000:ℚ) (17629357688685,17643961674291), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (42471811327598,42757140911938), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42853579048098,43143260710612)⟩,⟨powerIntervalFromScaled (995900566379787231/500000000000000000:ℚ) (27361968967163,27402221862371), powerIntervalFromScaled (2077976604698856127/1000000000000000000:ℚ) (29108433567217,29153890068145)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T5Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T5Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (408230933870,414292685501), powerIntervalFromScaled (461763727/1070728000:ℚ) (1612082342736,1625697787190)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (96563441920139511/200000000000000000:ℚ) (3446560155151,3451918257429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (4253796047/12848736000:ℚ) (908276920283,918373019198)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (739617643/2141456000:ℚ) (995650444459,1006291746999)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1612082342736,1625697787190), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2546297956460,2562400244073)⟩,⟨powerIntervalFromScaled (53132006781472221/200000000000000000:ℚ) (1438171196731,1442244094160), powerIntervalFromScaled (11196099889185139/20000000000000000:ℚ) (4279441803732,4284742040903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (908276920283,918373019198), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1678389816373,1692250917341)⟩,⟨powerIntervalFromScaled (70534993316112221/200000000000000000:ℚ) (2176836712510,2181682338244), powerIntervalFromScaled (12603710734091139/20000000000000000:ℚ) (5088968262766,5093983928998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (995650444459,1006291746999), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1861475805109,1875953668806)⟩,⟨powerIntervalFromScaled (66860938286812221/200000000000000000:ℚ) (2012973510220,2017684638408), powerIntervalFromScaled (12428963685739139/20000000000000000:ℚ) (4986077845661,4991140772211)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2546297956460,2562400244073), powerIntervalFromScaled (499341369/856582400:ℚ) (3100370741247,3117147446976)⟩,⟨powerIntervalFromScaled (40738258959084209/100000000000000000:ℚ) (2688116272844,2693271267351), powerIntervalFromScaled (549499619033059183/1000000000000000000:ℚ) (4164682813529,4170006216660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1678389816373,1692250917341), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2159774005325,2175081590336)⟩,⟨powerIntervalFromScaled (50158917525484209/100000000000000000:ℚ) (3644353105738,3649721684108), powerIntervalFromScaled (636290433041759183/1000000000000000000:ℚ) (5161252575839,5166233222777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1861475805109,1875953668806), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2404747175767,2420592247312)⟩,⟨powerIntervalFromScaled (47703810955724209/100000000000000000:ℚ) (3386375041305,3391726713176), powerIntervalFromScaled (617981834168159183/1000000000000000000:ℚ) (4945443037233,4950523779437)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3100370741247,3117147446976), powerIntervalFromScaled (919405471/1511616000:ℚ) (3399557253890,3416502192312)⟩,⟨powerIntervalFromScaled (230306088964178563/500000000000000000:ℚ) (3217156460488,3222481600125), powerIntervalFromScaled (21273427051579971/40000000000000000:ℚ) (3970293298534,3975645352554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2159774005325,2175081590336), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2425136080661,2441020521183)⟩,⟨powerIntervalFromScaled (279080172520628563/500000000000000000:ℚ) (4261061130391,4266365382949), powerIntervalFromScaled (25035813995267971/40000000000000000:ℚ) (5038364236533,5043403529339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2404747175767,2420592247312), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2704657345965,2721004413624)⟩,⟨powerIntervalFromScaled (265080977898578563/500000000000000000:ℚ) (3952027245389,3957381288632), powerIntervalFromScaled (24055921313499971/40000000000000000:ℚ) (4752500703909,4757659326905)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (919405471/1511616000:ℚ) (3399557253890,3416502192312), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029)⟩,⟨powerIntervalFromScaled (466994583099747921/1000000000000000000:ℚ) (3282581170833,3287918071554), powerIntervalFromScaled (107429904765995673/200000000000000000:ℚ) (4028461958436,4033806863991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2425136080661,2441020521183), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2707147856455,2723498425204)⟩,⟨powerIntervalFromScaled (567709319682247921/1000000000000000000:ℚ) (4368129238727,4373408492714), powerIntervalFromScaled (126918328230575673/200000000000000000:ℚ) (5141105843521,5146096400083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2704657345965,2721004413624), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691)⟩,⟨powerIntervalFromScaled (536022575133547921/1000000000000000000:ℚ) (4016103323542,4021449850938), powerIntervalFromScaled (121327902924495673/200000000000000000:ℚ) (4813219273973,4818354597883)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (31/64:ℚ) (2074169921543,2089260121869)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029), powerIntervalFromScaled (1328349673/2055797760:ℚ) (3876327779200,3893293756263)⟩,⟨powerIntervalFromScaled (486032918814888151/1000000000000000000:ℚ) (3480194384392,3485555410882), powerIntervalFromScaled (522422449197117433/1000000000000000000:ℚ) (3867910196156,3873271802239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2707147856455,2723498425204), powerIntervalFromScaled (23072707051/41115955200:ℚ) (2854442665091,2870981820111)⟩,⟨powerIntervalFromScaled (588264112430088151/1000000000000000000:ℚ) (4601430737574,4606642390713), powerIntervalFromScaled (623073146472017433/1000000000000000000:ℚ) (5005162899432,5010217291613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691), powerIntervalFromScaled (60716279509/102789888000:ℚ) (3190360990779,3207201740047)⟩,⟨powerIntervalFromScaled (554642120436488151/1000000000000000000:ℚ) (4221825482733,4227137919201), powerIntervalFromScaled (591422605872517433/1000000000000000000:ℚ) (4637619419273,4642819018872)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2074169921543,2089260121869), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (1328349673/2055797760:ℚ) (3876327779200,3893293756263), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4042767079981,4059674942355)⟩,⟨powerIntervalFromScaled (486118731081454739/1000000000000000000:ℚ) (3481093340051,3486454438171), powerIntervalFromScaled (261109945242745103/500000000000000000:ℚ) (3865716382046,3871078149928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23072707051/41115955200:ℚ) (2854442665091,2870981820111), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3005953493735,3022650047397)⟩,⟨powerIntervalFromScaled (589821220577254739/1000000000000000000:ℚ) (4619260211824,4624465978064), powerIntervalFromScaled (312204200948195103/500000000000000000:ℚ) (5020862628895,5025909921001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60716279509/102789888000:ℚ) (3190360990779,3207201740047), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3361902417174,3378833091356)⟩,⟨powerIntervalFromScaled (554202916181354739/1000000000000000000:ℚ) (4216935496079,4222248915360), powerIntervalFromScaled (295408284663795103/500000000000000000:ℚ) (4630668755446,4635870702177)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4042767079981,4059674942355), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4212985157287,4229800940132)⟩,⟨powerIntervalFromScaled (121303945842350783/250000000000000000:ℚ) (3471637885511,3476998213230), powerIntervalFromScaled (26051309280656559/50000000000000000:ℚ) (3852795953324,3858158637255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3005953493735,3022650047397), powerIntervalFromScaled (120928570373/205579776000:ℚ) (3161697460253,3178519096927)⟩,⟨powerIntervalFromScaled (147585991922475783/250000000000000000:ℚ) (4625250753360,4630454519120), powerIntervalFromScaled (31235377211886559/50000000000000000:ℚ) (5024382031707,5029427722365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3361902417174,3378833091356), powerIntervalFromScaled (63682706879/102789888000:ℚ) (3538297416396,3555278480162)⟩,⟨powerIntervalFromScaled (138167007341600783/250000000000000000:ℚ) (4199860556105,4205177342285), powerIntervalFromScaled (29455632594691559/50000000000000000:ℚ) (4611144128337,4616352586792)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4212985157287,4229800940132), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4386994240499,4403683155066)⟩,⟨powerIntervalFromScaled (96665229982030467/200000000000000000:ℚ) (3451876452206,3457235048424), powerIntervalFromScaled (64855452996196823/125000000000000000:ℚ) (3829207760672,3834571953867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120928570373/205579776000:ℚ) (3161697460253,3178519096927), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3321691351048,3338604645245)⟩,⟨powerIntervalFromScaled (117966800178450467/200000000000000000:ℚ) (4619406641500,4624612358977), powerIntervalFromScaled (77996549209121823/125000000000000000:ℚ) (5015734400014,5020784019200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63682706879/102789888000:ℚ) (3538297416396,3555278480162), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3719565473592,3736556093916)⟩,⟨powerIntervalFromScaled (110007771205030467/200000000000000000:ℚ) (4170663157570,4175985466260), powerIntervalFromScaled (73289049757334323/125000000000000000:ℚ) (4579113714518,4584332594268)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4386994240499,4403683155066), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4564806369356,4581332813649)⟩,⟨powerIntervalFromScaled (480452014175109201/1000000000000000000:ℚ) (3421887817798,3427243470912), powerIntervalFromScaled (515674617195308349/1000000000000000000:ℚ) (3795040212900,3800406216169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3321691351048,3338604645245), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3485951634887,3502922068725)⟩,⟨powerIntervalFromScaled (588293088667509201/1000000000000000000:ℚ) (4601762327104,4606973871677), powerIntervalFromScaled (622204906140408349/1000000000000000000:ℚ) (4994962614014,5000021580736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3719565473592,3736556093916), powerIntervalFromScaled (22216378083/34263296000:ℚ) (3905725700742,3922683767600)⟩,⟨powerIntervalFromScaled (546316918780009201/1000000000000000000:ℚ) (4129440830919,4134770428649), powerIntervalFromScaled (582417493886008349/1000000000000000000:ℚ) (4534679929002,4539912724217)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4564806369356,4581332813649), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4746433400319,4762760969433)⟩,⟨powerIntervalFromScaled (476595674157308079/1000000000000000000:ℚ) (3381781243091,3387132360408), powerIntervalFromScaled (511521705323464319/1000000000000000000:ℚ) (3750411420844,3755779112123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3485951634887,3502922068725), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3654494475861,3671486455876)⟩,⟨powerIntervalFromScaled (585723125513008079/1000000000000000000:ℚ) (4572382385460,4577603413831), powerIntervalFromScaled (619407178770364319/1000000000000000000:ℚ) (4962139113288,4967212594053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (3905725700742,3922683767600), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4096796852068,4113678998357)⟩,⟨powerIntervalFromScaled (541503871264908079/1000000000000000000:ℚ) (4076326454048,4081664558121), powerIntervalFromScaled (577429772184864319/1000000000000000000:ℚ) (4477979719992,4483229349557)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4746433400319,4762760969433), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4931887012611,4947978508758)⟩,⟨powerIntervalFromScaled (235879774145699379/500000000000000000:ℚ) (3331696763607,3337041241614), powerIntervalFromScaled (10127751273687881/20000000000000000:ℚ) (3695469480372,3700838185156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3654494475861,3671486455876), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3827335745543,3844312618894)⟩,⟨powerIntervalFromScaled (291063068638899379/500000000000000000:ℚ) (4531361594726,4536595403759), powerIntervalFromScaled (12311629122603881/20000000000000000:ℚ) (4917365983185,4922458751220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4096796852068,4113678998357), powerIntervalFromScaled (69615561619/102789888000:ℚ) (4292797338474,4309558959202)⟩,⟨powerIntervalFromScaled (267800751623499379/500000000000000000:ℚ) (4011488741370,4016835860135), powerIntervalFromScaled (11427024370189881/20000000000000000:ℚ) (4409185023936,4414453672013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4931887012611,4947978508758), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5121178713961,5136996156201)⟩,⟨powerIntervalFromScaled (465946182096191451/1000000000000000000:ℚ) (3271805643099,3277140738609), powerIntervalFromScaled (100055002135291719/200000000000000000:ℚ) (3630392901006,3635761263694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3827335745543,3844312618894), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4004491034411,4021415104513)⟩,⟨powerIntervalFromScaled (577504287264991451/1000000000000000000:ℚ) (4478825141762,4484074527975), powerIntervalFromScaled (122146027476651719/200000000000000000:ℚ) (4860775158111,4865891453290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69615561619/102789888000:ℚ) (4292797338474,4309558959202), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4493745241104,4510340511886)⟩,⟨powerIntervalFromScaled (528611746527691451/1000000000000000000:ℚ) (3935132921287,3940488694797), powerIntervalFromScaled (112836795618031719/200000000000000000:ℚ) (4328503390544,4333792347550)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5121178713961,5136996156201), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5511321589727,5526473895697)⟩,⟨powerIntervalFromScaled (439493314049082913/1000000000000000000:ℚ) (3003671257856,3008944306854), powerIntervalFromScaled (504440826453779593/1000000000000000000:ℚ) (3674704078616,3680072857215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4004491034411,4021415104513), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4371804690016,4388505963794)⟩,⟨powerIntervalFromScaled (553290107239382913/1000000000000000000:ℚ) (4206778256258,4212093690554), powerIntervalFromScaled (616109594408779593/1000000000000000000:ℚ) (4923539238087,4928629382018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4493745241104,4510340511886), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4910554046565,4926674355375)⟩,⟨powerIntervalFromScaled (499473268081282913/1000000000000000000:ℚ) (3621884422214,3627252615070), powerIntervalFromScaled (567184173739479593/1000000000000000000:ℚ) (4362219207411,4367499941933)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5511321589727,5526473895697), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5916950860353,5931276939661)⟩,⟨powerIntervalFromScaled (211118970006490517/500000000000000000:ℚ) (2832723144689,2837938588234), powerIntervalFromScaled (60773740386514613/125000000000000000:ℚ) (3481839191993,3487200349288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4371804690016,4388505963794), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4756554937865,4772870471605)⟩,⟨powerIntervalFromScaled (269039293409290517/500000000000000000:ℚ) (4038659520433,4044003046111), powerIntervalFromScaled (75017701632902113/125000000000000000:ℚ) (4737982325039,4743146352076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4910554046565,4926674355375), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5347361788685,5362809640064)⟩,⟨powerIntervalFromScaled (239542334986340517/500000000000000000:ℚ) (3407650093234,3413004215062), powerIntervalFromScaled (68283334676039613/125000000000000000:ℚ) (4128885269381,4134214961263)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5916950860353,5931276939661), powerIntervalFromScaled (536919011/642436800:ℚ) (6775011954168,6787178672172)⟩,⟨powerIntervalFromScaled (178773481440221109/500000000000000000:ℚ) (2220970851423,2225849565899), powerIntervalFromScaled (480312308528930903/1000000000000000000:ℚ) (3420432245424,3425787745961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4756554937865,4772870471605), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5578824105430,5593848176017)⟩,⟨powerIntervalFromScaled (238440006247971109/500000000000000000:ℚ) (3384733295983,3390084770710), powerIntervalFromScaled (596351900777730903/1000000000000000000:ℚ) (4694276104012,4699456007113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5347361788685,5362809640064), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733)⟩,⟨powerIntervalFromScaled (203383420012171109/500000000000000000:ℚ) (2682174295201,2687326567132), powerIntervalFromScaled (537271215695730903/1000000000000000000:ℚ) (4029797205792,4035141932809)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6775011954168,6787178672172), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225094402291712769/500000000000000000:ℚ) (3111209596000,3116511556319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5578824105430,5593848176017), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (284903794728612769/500000000000000000:ℚ) (4391768574721,4397041790347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249769709313912769/500000000000000000:ℚ) (3622586204529,3627954412495)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15921246205307,15955563153723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4678663153723/10000000000000:ℚ) (3291549419543,3296887783360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14754448996483,14781041840807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3504141840807/10000000000000:ℚ) (2156452324882,2161282228517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16725660735960,16765536873412)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1372159218353/2500000000000:ℚ) (4157633579134,4162958256239)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15921246205307,15955563153723), powerIntervalFromScaled (574496653/428291200:ℚ) (18858382478403,18913849248476)⟩,⟨powerIntervalFromScaled (328885324149482913/1000000000000000000:ℚ) (1965413716023,1970082229267), powerIntervalFromScaled (708012319411830903/1000000000000000000:ℚ) (6034138380847,6038585210767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14754448996483,14781041840807), powerIntervalFromScaled (15788353/12092928:ℚ) (17788510285954,17836006947757)⟩,⟨powerIntervalFromScaled (212205603267082913/1000000000000000000:ℚ) (1035309507855,1038739259882), powerIntervalFromScaled (600228089339930903/1000000000000000000:ℚ) (4738981138747,4744144796081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16725660735960,16765536873412), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20186628979194,20252383069413)⟩,⟨powerIntervalFromScaled (409326777214782913/1000000000000000000:ℚ) (2706904949442,2712068426905), powerIntervalFromScaled (841865701505530903/1000000000000000000:ℚ) (7773793660399,7776649066571)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18858382478403,18913849248476), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20427448324337,20495112049947)⟩,⟨powerIntervalFromScaled (569043543380309201/1000000000000000000:ℚ) (4383156074521,4388431511633), powerIntervalFromScaled (157518983386451719/200000000000000000:ℚ) (7051718870342,7055312012567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17788510285954,17836006947757), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19420245181725,19480012047749)⟩,⟨powerIntervalFromScaled (462056324135409201/1000000000000000000:ℚ) (3231923592726,3237251555164), powerIntervalFromScaled (137216983342491719/200000000000000000:ℚ) (5762711611007,5767345500588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20186628979194,20252383069413), powerIntervalFromScaled (37056471731/25697472000:ℚ) (22048706479003,22129563754136)⟩,⟨powerIntervalFromScaled (701868193459409201/1000000000000000000:ℚ) (5957685607497,5962186961965), powerIntervalFromScaled (190208017470231719/200000000000000000:ℚ) (9291924790569,9292919992207)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20427448324337,20495112049947), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420)⟩,⟨powerIntervalFromScaled (662727126874888151/1000000000000000000:ℚ) (5477966259130,5482776338655), powerIntervalFromScaled (112408184767534323/125000000000000000:ℚ) (8561300425458,8563239997115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19420245181725,19480012047749), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21129122142500,21202424943242)⟩,⟨powerIntervalFromScaled (562006812613688151/1000000000000000000:ℚ) (4304088577904,4309383250248), powerIntervalFromScaled (100625579252809323/125000000000000000:ℚ) (7280924363205,7284294500433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (22048706479003,22129563754136), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23999288687434,24096754193927)⟩,⟨powerIntervalFromScaled (824852942341488151/1000000000000000000:ℚ) (7545047139989,7548147281829), powerIntervalFromScaled (136804694886371823/125000000000000000:ℚ) (11409099096950,11411295851755)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420), powerIntervalFromScaled (443741869/302323200:ℚ) (22907795320330,22995872041637)⟩,⟨powerIntervalFromScaled (791084015533747921/1000000000000000000:ℚ) (7097468063473,7101017550044), powerIntervalFromScaled (184262490676535673/200000000000000000:ℚ) (8870103221810,8871654301656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21129122142500,21202424943242), powerIntervalFromScaled (29622717659/20557977600:ℚ) (22012640610708,22093198178503)⟩,⟨powerIntervalFromScaled (697591376452647921/1000000000000000000:ℚ) (5904650636941,5909188976039), powerIntervalFromScaled (166209013413855673/200000000000000000:ℚ) (7628053519929,7631066005358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23999288687434,24096754193927), powerIntervalFromScaled (4621328501/3023232000:ℚ) (25007944020088,25114292158702)⟩,⟨powerIntervalFromScaled (984608030946047921/1000000000000000000:ℚ) (9775625719406,9775949235888), powerIntervalFromScaled (226630893017835673/200000000000000000:ℚ) (12003479068856,12006680764273)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22907795320330,22995872041637), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23768569823375,23864031053147)⟩,⟨powerIntervalFromScaled (418830964596278563/500000000000000000:ℚ) (7717070557863,7719987577654), powerIntervalFromScaled (38915834229155971/40000000000000000:ℚ) (9605976437892,9606539595071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (22012640610708,22093198178503), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22915624696488,23003767913186)⟩,⟨powerIntervalFromScaled (374073229115178563/500000000000000000:ℚ) (6541044421431,6545094844409), powerIntervalFromScaled (35474781669311971/40000000000000000:ℚ) (8389203524595,8391352600470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (25007944020088,25114292158702), powerIntervalFromScaled (13340966367/8565824000:ℚ) (26038933219370,26154557046489)⟩,⟨powerIntervalFromScaled (523838399584178563/500000000000000000:ℚ) (10704063460276,10705127140153), powerIntervalFromScaled (48077938202523971/40000000000000000:ℚ) (13082766685433,13087901879320)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23768569823375,23864031053147), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24205357054156,24304621456462)⟩,⟨powerIntervalFromScaled (225974669989319071/250000000000000000:ℚ) (8625908014884,8627767629317), powerIntervalFromScaled (979211560325259183/1000000000000000000:ℚ) (9697341819381,9697776454282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22915624696488,23003767913186), powerIntervalFromScaled (304574729267/205579776000:ℚ) (23374434523858,23466496111491)⟩,⟨powerIntervalFromScaled (204651041817144071/250000000000000000:ℚ) (7461573306007,7464760256257), powerIntervalFromScaled (895399025828159183/1000000000000000000:ℚ) (8507502563534,8509508172851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (26038933219370,26154557046489), powerIntervalFromScaled (161574810089/102789888000:ℚ) (26562823978054,26683234749008)⟩,⟨powerIntervalFromScaled (282733754889194071/250000000000000000:ℚ) (11969149690885,11972292151745), powerIntervalFromScaled (1217072889579859183/1000000000000000000:ℚ) (13323949833548,13329535303089)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3044999303850,3061730638564), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24205357054156,24304621456462), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24646418633815,24749560777318)⟩,⟨powerIntervalFromScaled (231776196111295279/250000000000000000:ℚ) (8951806468612,8953252118804), powerIntervalFromScaled (20077691024718787/20000000000000000:ℚ) (10056797426275,10056880611601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304574729267/205579776000:ℚ) (23374434523858,23466496111491), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23838132456395,23934196886726)⟩,⟨powerIntervalFromScaled (211003132853845279/250000000000000000:ℚ) (7802812318926,7805635971124), powerIntervalFromScaled (18446963243534787/20000000000000000:ℚ) (8884694915482,8886227246352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161574810089/102789888000:ℚ) (26562823978054,26683234749008), powerIntervalFromScaled (81529011887/51394944000:ℚ) (27092323223697,27217621237770)⟩,⟨powerIntervalFromScaled (290712869208745279/250000000000000000:ℚ) (12465788526580,12469801755272), powerIntervalFromScaled (25013811945622787/20000000000000000:ℚ) (13864985412856,13871604034394)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24646418633815,24749560777318), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25091760283611,25198855200859)⟩,⟨powerIntervalFromScaled (475051851196099331/500000000000000000:ℚ) (9278543573605,9279556844225), powerIntervalFromScaled (257089058598932789/250000000000000000:ℚ) (10416929083534,10417550527243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23838132456395,23934196886726), powerIntervalFromScaled (62027952877/41115955200:ℚ) (24306725611957,24406877932659)⟩,⟨powerIntervalFromScaled (434637542325099331/500000000000000000:ℚ) (8146841814629,8149277186899), powerIntervalFromScaled (237289626893932789/250000000000000000:ℚ) (9265042651772,9266074124532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (27092323223697,27217621237770), powerIntervalFromScaled (54847079153/34263296000:ℚ) (27627439162319,27757725388000)⟩,⟨powerIntervalFromScaled (597347080690199331/500000000000000000:ℚ) (12967579707862,12972502142186), powerIntervalFromScaled (321060813277457789/250000000000000000:ℚ) (14411698558900,14419392558969)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3413498007637,3430447738202), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25091760283611,25198855200859), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25541387684931,25652510869637)⟩,⟨powerIntervalFromScaled (97289336264954209/100000000000000000:ℚ) (9605940426132,9606503633720), powerIntervalFromScaled (1052624330140483147/1000000000000000000:ℚ) (10777986752548,10779166122897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (24306725611957,24406877932659), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24780221054476,24884546885456)⟩,⟨powerIntervalFromScaled (89438989548414209/100000000000000000:ℚ) (8493479182649,8495501924582), powerIntervalFromScaled (975827931722383147/1000000000000000000:ℚ) (9648358923703,9648862618726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54847079153/34263296000:ℚ) (27627439162319,27757725388000), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28168179937475,28303556008164)⟩,⟨powerIntervalFromScaled (122646125052034209/100000000000000000:ℚ) (13474359541586,13480229059315), powerIntervalFromScaled (1317728843993183147/1000000000000000000:ℚ) (14963921848823,14972732879556)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25541387684931,25652510869637), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25995306479895,26110533884252)⟩,⟨powerIntervalFromScaled (199094349284867669/200000000000000000:ℚ) (9933822823921,9933919011930), powerIntervalFromScaled (21533732343161139/20000000000000000:ℚ) (11139790354499,11141546554202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24780221054476,24884546885456), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25258625794848,25367211324632)⟩,⟨powerIntervalFromScaled (183871016675767669/200000000000000000:ℚ) (8842547342405,8844133733608), powerIntervalFromScaled (20047087223921139/20000000000000000:ℚ) (10034411852446,10034462195771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28168179937475,28303556008164), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28714553631290,28855121841072)⟩,⟨powerIntervalFromScaled (251630194335747669/200000000000000000:ℚ) (13985968744875,13992822664013), powerIntervalFromScaled (27022908256801139/20000000000000000:ℚ) (15521492148288,15531461287057)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3804787669946,3821768589495), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25995306479895,26110533884252), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26453522271945,26572930303978)⟩,⟨powerIntervalFromScaled (508918442387034777/500000000000000000:ℚ) (10261633961066,10262021027478), powerIntervalFromScaled (550270464822829763/500000000000000000:ℚ) (11502164179019,11504515349877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25258625794848,25367211324632), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25741946791793,25854878773962)⟩,⟨powerIntervalFromScaled (472084408134684777/500000000000000000:ℚ) (9193874386722,9195001334998), powerIntervalFromScaled (514367888322029763/500000000000000000:ℚ) (10422545931972,10423175916601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28714553631290,28855121841072), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29266568265459,29412431564940)⟩,⟨powerIntervalFromScaled (644880799956784777/500000000000000000:ℚ) (14502252183752,14510127263030), powerIntervalFromScaled (692245527870929763/500000000000000000:ℚ) (16084250364896,16095418114196)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (85/128:ℚ) (4113328878855,4130202498758)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26453522271945,26572930303978), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26684243282518,26805770423133)⟩,⟨powerIntervalFromScaled (525951710806029549/500000000000000000:ℚ) (10767205346914,10768367797970), powerIntervalFromScaled (550395791122223427/500000000000000000:ℚ) (11505991262124,11508348806621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25741946791793,25854878773962), powerIntervalFromScaled (639757151683/411159552000:ℚ) (25985453047023,26100590963596)⟩,⟨powerIntervalFromScaled (490372936798429549/500000000000000000:ℚ) (9719579065023,9719982228996), powerIntervalFromScaled (515136818145373427/500000000000000000:ℚ) (10445314500619,10445979152219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29266568265459,29412431564940), powerIntervalFromScaled (19968527689/12092928000:ℚ) (29544693425676,29693243080522)⟩,⟨powerIntervalFromScaled (666604010481729549/500000000000000000:ℚ) (15221398708815,15230740823705), powerIntervalFromScaled (694769423991673427/500000000000000000:ℚ) (16169988912348,16181341830098)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4113328878855,4130202498758), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26684243282518,26805770423133), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26916040626420,27039706147380)⟩,⟨powerIntervalFromScaled (1063058957333085147/1000000000000000000:ℚ) (10934420261985,10935846891003), powerIntervalFromScaled (222484926079680101/200000000000000000:ℚ) (11684051200875,11686707335660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (639757151683/411159552000:ℚ) (25985453047023,26100590963596), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26230190952701,26347556702384)⟩,⟨powerIntervalFromScaled (993179933783585147/1000000000000000000:ℚ) (9900382666776,9900527215896), powerIntervalFromScaled (208641937179760101/200000000000000000:ℚ) (10637456343905,10638416422589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19968527689/12092928000:ℚ) (29544693425676,29693243080522), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29824231802235,29975493794436)⟩,⟨powerIntervalFromScaled (1349103971648885147/1000000000000000000:ℚ) (15487245622458,15497142773217), powerIntervalFromScaled (281200679020800101/200000000000000000:ℚ) (16450642062550,16462605738583)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (87/128:ℚ) (4326245335445,4342982218358)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26916040626420,27039706147380), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27148914993455,27274738222774)⟩,⟨powerIntervalFromScaled (537080150429993349/500000000000000000:ℚ) (11101627575260,11103322110637), powerIntervalFromScaled (1124004312692470927/1000000000000000000:ℚ) (11862148564799,11865107323739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26230190952701,26347556702384), powerIntervalFromScaled (645322186801/411159552000:ℚ) (26476161364368,26595776915516)⟩,⟨powerIntervalFromScaled (502787666744043349/500000000000000000:ℚ) (10081550640176,10081670225923), powerIntervalFromScaled (1056108181966670927/1000000000000000000:ℚ) (10830136752850,10831398184765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29824231802235,29975493794436), powerIntervalFromScaled (114143799361/68526592000:ℚ) (30105184381285,30259184773754)⟩,⟨powerIntervalFromScaled (682489709220743349/500000000000000000:ℚ) (15754194268853,15764655476055), powerIntervalFromScaled (1422448967790470927/1000000000000000000:ℚ) (16732487791463,16745071873967)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4326245335445,4342982218358), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27148914993455,27274738222774), powerIntervalFromScaled (819326371/513949440:ℚ) (27382867071120,27510867392904)⟩,⟨powerIntervalFromScaled (1085207221556982113/1000000000000000000:ℚ) (11268807580788,11270773661937), powerIntervalFromScaled (227106075811520559/200000000000000000:ℚ) (12040262983782,12043528308400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (645322186801/411159552000:ℚ) (26476161364368,26595776915516), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26723365134453,26845252524866)⟩,⟨powerIntervalFromScaled (1017931858648282113/1000000000000000000:ℚ) (10263032747314,10263421909562), powerIntervalFromScaled (213793778450760559/200000000000000000:ℚ) (11023335468508,11024904099049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114143799361/68526592000:ℚ) (30105184381285,30259184773754), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30387552145379,30544317081699)⟩,⟨powerIntervalFromScaled (1380834160339982113/1000000000000000000:ℚ) (16022226586567,16033260800676), powerIntervalFromScaled (287775069587420559/200000000000000000:ℚ) (17015507632809,17028721698719)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27382867071120,27510867392904), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27617897544614,27748094398902)⟩,⟨powerIntervalFromScaled (548099745718178393/500000000000000000:ℚ) (11435940804658,11438181982375), powerIntervalFromScaled (1147002582295637637/1000000000000000000:ℚ) (12218374318034,12221950057852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26723365134453,26845252524866), powerIntervalFromScaled (650887221919/411159552000:ℚ) (26971803112309,27095984449012)⟩,⟨powerIntervalFromScaled (515124648884828393/500000000000000000:ℚ) (10444954037959,10445618140159), powerIntervalFromScaled (1081791587306637637/1000000000000000000:ℚ) (11217032483333,11218914077299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30387552145379,30544317081699), powerIntervalFromScaled (345397825453/205579776000:ℚ) (30671336073502,30830891777683)⟩,⟨powerIntervalFromScaled (698333999431128393/500000000000000000:ℚ) (16291324722781,16302940824220), powerIntervalFromScaled (1455282320173737637/1000000000000000000:ℚ) (17299683326453,17313536881490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4544966435196,4561512611406), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27617897544614,27748094398902), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27854007096858,27986419979469)⟩,⟨powerIntervalFromScaled (27678422127498347/25000000000000000:ℚ) (11603007999992,11605527736831), powerIntervalFromScaled (289605169504070569/250000000000000000:ℚ) (12396462653224,12400352566107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (650887221919/411159552000:ℚ) (26971803112309,27095984449012), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27221476144225,27347973603265)⟩,⟨powerIntervalFromScaled (26063186046735847/25000000000000000:ℚ) (10627295260960,10628239588559), powerIntervalFromScaled (273644010098970569/250000000000000000:ℚ) (11411208034407,11413408276153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345397825453/205579776000:ℚ) (30671336073502,30830891777683), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30956537141099,31118909917329)⟩,⟨powerIntervalFromScaled (35312018449718347/25000000000000000:ℚ) (16561471027867,16573677827093), powerIntervalFromScaled (367917417950570569/250000000000000000:ℚ) (17584996813094,17599499291803)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27854007096858,27986419979469), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28091196408513,28225844870886)⟩,⟨powerIntervalFromScaled (279504794920749573/250000000000000000:ℚ) (11769990142154,11772791812805), powerIntervalFromScaled (292446106143708163/250000000000000000:ℚ) (12574508295781,12578716048289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27221476144225,27347973603265), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27472385073462,27601220899694)⟩,⟨powerIntervalFromScaled (263691521104924573/250000000000000000:ℚ) (10810037406649,10811267167277), powerIntervalFromScaled (276830506863908163/250000000000000000:ℚ) (11605842596963,11608367090565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30956537141099,31118909917329), powerIntervalFromScaled (348364252823/205579776000:ℚ) (31243156320100,31408372552505)⟩,⟨powerIntervalFromScaled (357068046026774573/250000000000000000:ℚ) (16832648050174,16845454287756), powerIntervalFromScaled (372009298184183163/250000000000000000:ℚ) (17871430229186,17886590994986)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4769514651099,4785814629932), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28091196408513,28225844870886), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28329466157993,28466369807036)⟩,⟨powerIntervalFromScaled (564423077399912461/500000000000000000:ℚ) (11936868424129,11939955315806), powerIntervalFromScaled (1181093583013816869/1000000000000000000:ℚ) (12752491768406,12757020936151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27472385073462,27601220899694), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27724530740268,27855727247152)⟩,⟨powerIntervalFromScaled (533482510647362461/500000000000000000:ℚ) (10993161700453,10994682024123), powerIntervalFromScaled (1120029327025416869/1000000000000000000:ℚ) (11800916878195,11803771147618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348364252823/205579776000:ℚ) (31243156320100,31408372552505), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31531194578954,31699280731354)⟩,⟨powerIntervalFromScaled (722021072979262461/500000000000000000:ℚ) (17104838531012,17118252877715), powerIntervalFromScaled (1504384675445616869/1000000000000000000:ℚ) (18158965902071,18174794247303)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28329466157993,28466369807036), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28568817021486,28707995519418)⟩,⟨powerIntervalFromScaled (1139617592490398477/1000000000000000000:ℚ) (12103624252090,12106999564913), powerIntervalFromScaled (9538783336037021/8000000000000000:ℚ) (12930393805729,12935247873737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27724530740268,27855727247152), powerIntervalFromScaled (132403458431/82231910400:ℚ) (27977913981904,28111493551299)⟩,⟨powerIntervalFromScaled (1079124050717898477/1000000000000000000:ℚ) (11176649596757,11178465536065), powerIntervalFromScaled (9061581761541821/8000000000000000:ℚ) (11996411811325,11999601300596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31531194578954,31699280731354), powerIntervalFromScaled (117110226731/68526592000:ℚ) (31820652882651,31991635498319)⟩,⟨powerIntervalFromScaled (1459790434586498477/1000000000000000000:ℚ) (17378025399851,17392056456720), powerIntervalFromScaled (12165695319157821/8000000000000000:ℚ) (18447586345267,18464091491251)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4999912040757,5015908834067), powerIntervalFromScaled (187/256:ℚ) (5058427868245,5074339787460)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28568817021486,28707995519418), powerIntervalFromScaled (19698630571/12092928000:ℚ) (28688898081689,28829221394642)⟩,⟨powerIntervalFromScaled (57848173932826163/50000000000000000:ℚ) (12373689453691,12377538981567), powerIntervalFromScaled (1191397058540073867/1000000000000000000:ℚ) (12915333134079,12920159557521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (27977913981904,28111493551299), powerIntervalFromScaled (1326817101869/822319104000:ℚ) (28105069954118,28239849469283)⟩,⟨powerIntervalFromScaled (54893658734916163/50000000000000000:ℚ) (11461456524149,11463740015723), powerIntervalFromScaled (1132459866004173867/1000000000000000000:ℚ) (11992731990635,11995915126751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (31820652882651,31991635498319), powerIntervalFromScaled (41420269063/24185856000:ℚ) (31965914851935,32138355677730)⟩,⟨powerIntervalFromScaled (74107353238651163/50000000000000000:ℚ) (17768184233197,17783106936697), powerIntervalFromScaled (1522310486848873867/1000000000000000000:ℚ) (18475921753857,18492493703011)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5058427868245,5074339787460), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (28688898081689,28829221394642), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28809249672962,28950722737166)⟩,⟨powerIntervalFromScaled (1162341383190263117/1000000000000000000:ℚ) (12457801207278,12461800199438), powerIntervalFromScaled (239389684288495919/200000000000000000:ℚ) (13003339455271,13008327781092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1326817101869/822319104000:ℚ) (28105069954118,28239849469283), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28232535632672,28368520714629)⟩,⟨powerIntervalFromScaled (1103958570433163117/1000000000000000000:ℚ) (11554380921416,11556819214667), powerIntervalFromScaled (227745643837755919/200000000000000000:ℚ) (12089827978691,12093179301284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41420269063/24185856000:ℚ) (31965914851935,32138355677730), powerIntervalFromScaled (176406946939/102789888000:ℚ) (32111532192749,32285437894176)⟩,⟨powerIntervalFromScaled (1490043060214863117/1000000000000000000:ℚ) (17906633427848,17921875564252), powerIntervalFromScaled (306083987428695919/200000000000000000:ℚ) (18619876521336,18636788836797)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (189/256:ℚ) (5176561646935,5192292764602)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28809249672962,28950722737166), powerIntervalFromScaled (112058674527/68526592000:ℚ) (28929871879210,29072499637764)⟩,⟨powerIntervalFromScaled (583852652262398531/500000000000000000:ℚ) (12541873092447,12546022308331), powerIntervalFromScaled (1202485924211721829/1000000000000000000:ℚ) (13091313643286,13096464683387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28232535632672,28368520714629), powerIntervalFromScaled (1332382136987/822319104000:ℚ) (28360311121393,28497507399656)⟩,⟨powerIntervalFromScaled (555016950247898531/500000000000000000:ℚ) (11647387381605,11649981707964), powerIntervalFromScaled (1144986700400921829/1000000000000000000:ℚ) (12187017088841,12190537901702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (32111532192749,32285437894176), powerIntervalFromScaled (235703667147/137053184000:ℚ) (32257505024754,32432882277185)⟩,⟨powerIntervalFromScaled (748966778251748531/500000000000000000:ℚ) (18045324355847,18060888053959), powerIntervalFromScaled (1538524188153821829/1000000000000000000:ℚ) (18764090604060,18781345532625)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5176561646935,5192292764602), powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758)⟩ ![
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (28929871879210,29072499637764), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29050764784199,29194552187065)⟩,⟨powerIntervalFromScaled (586527608101769049/500000000000000000:ℚ) (12625902855357,12630203043611), powerIntervalFromScaled (241601907668657397/200000000000000000:ℚ) (13179253373036,13184567928188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332382136987/822319104000:ℚ) (28360311121393,28497507399656), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28488396523928,28626809636491)⟩,⟨powerIntervalFromScaled (558049570210919049/500000000000000000:ℚ) (11740473663575,11743225244827), powerIntervalFromScaled (230247056657177397/200000000000000000:ℚ) (12284297023174,12287988620217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (235703667147/137053184000:ℚ) (32257505024754,32432882277185), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32403833467404,32580688956060)⟩,⟨powerIntervalFromScaled (752909265378969049/500000000000000000:ℚ) (18184254946536,18200142326447), powerIntervalFromScaled (309324643048557397/200000000000000000:ℚ) (18908561886953,18926161666599)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758), powerIntervalFromScaled (191/256:ℚ) (5296167137510,5311702564614)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29050764784199,29194552187065), powerIntervalFromScaled (67495065491/41115955200:ℚ) (29171928471560,29316880475554)⟩,⟨powerIntervalFromScaled (589195545955471917/500000000000000000:ℚ) (12709888254527,12714340153028), powerIntervalFromScaled (1213519235483129757/1000000000000000000:ℚ) (13267156331758,13272635191628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28488396523928,28626809636491), powerIntervalFromScaled (267589434421/164463820800:ℚ) (28616791943740,28756427537066)⟩,⟨powerIntervalFromScaled (561077132941921917/500000000000000000:ℚ) (11833637539168,11836547587467), powerIntervalFromScaled (1157473941634329757/1000000000000000000:ℚ) (12381665496667,12385529161940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32403833467404,32580688956060), powerIntervalFromScaled (710077428811/411159552000:ℚ) (32550517639940,32728858059878)⟩,⟨powerIntervalFromScaled (756848980115721917/500000000000000000:ℚ) (18323423139986,18339636313081), powerIntervalFromScaled (1554716993915529757/1000000000000000000:ℚ) (19053288265576,19071235125457)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5296167137510,5311702564614), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (29171928471560,29316880475554), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29293363024790,29439484593568)⟩,⟨powerIntervalFromScaled (236742581094132221/200000000000000000:ℚ) (12793827060709,12798431396591), powerIntervalFromScaled (121901498742693481/100000000000000000:ℚ) (13355020218913,13360664162085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267589434421/164463820800:ℚ) (28616791943740,28756427537066), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28745497484113,28886361213118)⟩,⟨powerIntervalFromScaled (225639850537732221/200000000000000000:ℚ) (11926876793041,11929946510926), powerIntervalFromScaled (116370264938193481/100000000000000000:ℚ) (12479120237051,12483157244750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (710077428811/411159552000:ℚ) (32550517639940,32728858059878), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32697557661395,32877389717493)⟩,⟨powerIntervalFromScaled (304314364461732221/200000000000000000:ℚ) (18462826886846,18479367955809), powerIntervalFromScaled (156280549981943481/100000000000000000:ℚ) (19198267646018,19216563806478)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (193/256:ℚ) (5417246975982,5432571643221)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29293363024790,29439484593568), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29415068527248,29562364631305)⟩,⟨powerIntervalFromScaled (1189020630844611051/1000000000000000000:ℚ) (12877717056786,12882474546466), powerIntervalFromScaled (244899353223639511/200000000000000000:ℚ) (13442842746069,13448652540068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28745497484113,28886361213118), powerIntervalFromScaled (1343512207223/822319104000:ℚ) (28874513248150,29016610776193)⟩,⟨powerIntervalFromScaled (1134234076776911051/1000000000000000000:ℚ) (12020189222524,12023419802929), powerIntervalFromScaled (233984276121399511/200000000000000000:ℚ) (12576658984644,12580870599123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32697557661395,32877389717493), powerIntervalFromScaled (713043856181/411159552000:ℚ) (32844953650592,33026284057536)⟩,⟨powerIntervalFromScaled (1529440094505111051/1000000000000000000:ℚ) (18602464148235,18619335207055), powerIntervalFromScaled (314177741748259511/200000000000000000:ℚ) (19343497944760,19362145617333)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5417246975982,5432571643221), powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519)⟩ ![
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29415068527248,29562364631305), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29537045062162,29685520678813)⟩,⟨powerIntervalFromScaled (1194314242131235889/1000000000000000000:ℚ) (12961556037654,12966467386854), powerIntervalFromScaled (614982271823392921/500000000000000000:ℚ) (13530621636786,13536598038103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1343512207223/822319104000:ℚ) (28874513248150,29016610776193), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29003839338774,29147176337645)⟩,⟨powerIntervalFromScaled (1140258714221435889/1000000000000000000:ℚ) (12113572637467,12116965263737), powerIntervalFromScaled (588065054764992921/500000000000000000:ℚ) (12674279492221,12678666968006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713043856181/411159552000:ℚ) (32844953650592,33026284057536), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32992705726147,33175541208413)⟩,⟨powerIntervalFromScaled (1537302754465635889/1000000000000000000:ℚ) (18742332895618,18759536029595), powerIntervalFromScaled (789483298303392921/500000000000000000:ℚ) (19488977088568,19507978475980)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519), powerIntervalFromScaled (195/256:ℚ) (5539803775552,5554902434640)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29537045062162,29685520678813), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29659292712624,29808952826002)⟩,⟨powerIntervalFromScaled (14994921419553523/12500000000000000:ℚ) (13045341810113,13050407713888), powerIntervalFromScaled (38606821632732297/31250000000000000:ℚ) (13618354626512,13624498380629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29003839338774,29147176337645), powerIntervalFromScaled (1349077242341/822319104000:ℚ) (29133475858730,29278058008636)⟩,⟨powerIntervalFromScaled (14328414265318523/12500000000000000:ℚ) (12207024860084,12210580705989), powerIntervalFromScaled (36947775328463547/31250000000000000:ℚ) (12771979524846,12776544106649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32992705726147,33175541208413), powerIntervalFromScaled (238670094517/137053184000:ℚ) (33140814006469,33325161298313)⟩,⟨powerIntervalFromScaled (19314497249534773/12500000000000000:ℚ) (18882431110680,18899968396432), powerIntervalFromScaled (12398743277176043/7812500000000000:ℚ) (19634703014366,19654060310544)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5539803775552,5554902434640), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29659292712624,29808952826002), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29781811561592,29932661162636)⟩,⟨powerIntervalFromScaled (1204859019511396977/1000000000000000000:ℚ) (13129072192757,13134293335522), powerIntervalFromScaled (19388406004662133/15625000000000000:ℚ) (13706039462477,13712351303889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1349077242341/822319104000:ℚ) (29133475858730,29278058008636), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29263422910582,29409255900138)⟩,⟨powerIntervalFromScaled (1152277334121996977/1000000000000000000:ℚ) (12300543724820,12304263954569), powerIntervalFromScaled (1160661580125563/976562500000000:ℚ) (12869756859753,12874499782478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (238670094517/137053184000:ℚ) (33140814006469,33325161298313), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33289278609761,33475144455200)⟩,⟨powerIntervalFromScaled (1553011148895896977/1000000000000000000:ℚ) (19022756785220,19040630290691), powerIntervalFromScaled (24923536149293383/15625000000000000:ℚ) (19780673669123,19800389059200)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (197/256:ℚ) (5663840127038,5678697351991)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29781811561592,29932661162636), powerIntervalFromScaled (341373239077/205579776000:ℚ) (29904601691894,30056645778339)⟩,⟨powerIntervalFromScaled (1210110134472526921/1000000000000000000:ℚ) (13212745015869,13218122071420), powerIntervalFromScaled (623141796160017951/500000000000000000:ℚ) (13793673903589,13800154555828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29263422910582,29409255900138), powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29393680596721,29540770122932)⟩,⟨powerIntervalFromScaled (1158271269371526921/1000000000000000000:ℚ) (12394127078196,12398012846452), powerIntervalFromScaled (597348013389667951/500000000000000000:ℚ) (12967609286188,12972531774955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33289278609761,33475144455200), powerIntervalFromScaled (718976710921/411159552000:ℚ) (33438099654019,33625490806821)⟩,⟨powerIntervalFromScaled (1560856839289426921/1000000000000000000:ℚ) (19163307921027,19181519705489), powerIntervalFromScaled (801584047584117951/500000000000000000:ℚ) (19926887009749,19946962670064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5663840127038,5678697351991), powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319)⟩ ![
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (29904601691894,30056645778339), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30027663186222,30180906762592)⟩,⟨powerIntervalFromScaled (1215347033079412689/1000000000000000000:ℚ) (13296358121322,13301891752867), powerIntervalFromScaled (625847544486625889/500000000000000000:ℚ) (13881255720326,13887905895989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29393680596721,29540770122932), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29524249019358,29672600787611)⟩,⟨powerIntervalFromScaled (1164254923562112689/1000000000000000000:ℚ) (12487772778691,12491825230585), powerIntervalFromScaled (600432245737575889/500000000000000000:ℚ) (13065534605285,13070637875432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (718976710921/411159552000:ℚ) (33438099654019,33625490806821), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33587277257036,33776200480703)⟩,⟨powerIntervalFromScaled (1568696829291912689/1000000000000000000:ℚ) (19304082529772,19322634643837), powerIntervalFromScaled (805612230392175889/500000000000000000:ℚ) (20073341002969,20093779101077)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319), powerIntervalFromScaled (199/256:ℚ) (5789358599298,5803958787692)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30027663186222,30180906762592), powerIntervalFromScaled (342672542951/205579776000:ℚ) (30150996127138,30305444204734)⟩,⟨powerIntervalFromScaled (305142422523240213/250000000000000000:ℚ) (13379909362463,13385600222645), powerIntervalFromScaled (251418489411583463/200000000000000000:ℚ) (13968782694636,13975603095406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29524249019358,29672600787611), powerIntervalFromScaled (1360207312577/822319104000:ℚ) (29655128280528,29804748004580)⟩,⟨powerIntervalFromScaled (292557068351640213/250000000000000000:ℚ) (12581478696582,12585698967726), powerIntervalFromScaled (241404565408503463/200000000000000000:ℚ) (13163530629925,13168815887029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33587277257036,33776200480703), powerIntervalFromScaled (721943138291/411159552000:ℚ) (33736811536400,33927273604154)⟩,⟨powerIntervalFromScaled (394132774293590213/250000000000000000:ℚ) (19445078632892,19463973118517), powerIntervalFromScaled (323855077399983463/200000000000000000:ℚ) (20220033625221,20240836319895)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5789358599298,5803958787692), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (30150996127138,30305444204734), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30274600597072,30430258193966)⟩,⟨powerIntervalFromScaled (306444520100876307/250000000000000000:ℚ) (13463396604033,13469245334955), powerIntervalFromScaled (631237819756181919/500000000000000000:ℚ) (14056252619850,14063243936522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360207312577/822319104000:ℚ) (29655128280528,29804748004580), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29786318482092,29937211884056)⟩,⟨powerIntervalFromScaled (294047823935626307/250000000000000000:ℚ) (12675242713829,12679631930333), powerIntervalFromScaled (606585504260681919/500000000000000000:ℚ) (13261595184613,13267063624497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721943138291/411159552000:ℚ) (33736811536400,33927273604154), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33886702609496,34078710304267)⟩,⟨powerIntervalFromScaled (396089905332426307/250000000000000000:ℚ) (19586294261496,19605533151986), powerIntervalFromScaled (813660425271231919/500000000000000000:ℚ) (20366962862556,20388132303795)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (201/256:ℚ) (5916361739630,5930689113844)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30274600597072,30430258193966), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30398476678322,30555348819347)⟩,⟨powerIntervalFromScaled (307743044757031491/250000000000000000:ℚ) (13546817722046,13552824955300), powerIntervalFromScaled (63392231970546549/50000000000000000:ℚ) (14143663300566,14150826213072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29786318482092,29937211884056), powerIntervalFromScaled (273154469539/164463820800:ℚ) (29917819725733,30069992536068)⟩,⟨powerIntervalFromScaled (295535991882531491/250000000000000000:ℚ) (12769062723931,12773622002417), powerIntervalFromScaled (60965450554151549/50000000000000000:ℚ) (13359726105335,13365378914088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33886702609496,34078710304267), powerIntervalFromScaled (241636521887/137053184000:ℚ) (34036950593508,34230510707915)⟩,⟨powerIntervalFromScaled (398045595067631491/250000000000000000:ℚ) (19727727456234,19747312776255), powerIntervalFromScaled (81768041413386549/50000000000000000:ℚ) (20514126710516,20535665039546)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5916361739630,5930689113844), powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657)⟩ ![
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30398476678322,30555348819347), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30522624453055,30680716169795)⟩,⟨powerIntervalFromScaled (1236151961110536767/1000000000000000000:ℚ) (13630170603711,13636336960401), powerIntervalFromScaled (127319941996316453/100000000000000000:ℚ) (14231012552563,14238347729997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273154469539/164463820800:ℚ) (29917819725733,30069992536068), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30049632112965,30203090070460)⟩,⟨powerIntervalFromScaled (1188086265851636767/1000000000000000000:ℚ) (12862936631809,12867667079425), powerIntervalFromScaled (122543681002966453/100000000000000000:ℚ) (13457921239446,13463759593430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241636521887/137053184000:ℚ) (34036950593508,34230510707915), powerIntervalFromScaled (363196389673/205579776000:ℚ) (34187555605416,34382674941759)⟩,⟨powerIntervalFromScaled (1599999352629136767/1000000000000000000:ℚ) (19869376267221,19889310032801), powerIntervalFromScaled (164339529715956453/100000000000000000:ℚ) (20661523174049,20683432523332)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657), powerIntervalFromScaled (203/256:ℚ) (6044852074174,6058890682605)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30522624453055,30680716169795), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30647044003310,30806360334091)⟩,⟨powerIntervalFromScaled (248263480383763351/200000000000000000:ℚ) (13713453147319,13719779238089), powerIntervalFromScaled (639269977256262449/500000000000000000:ℚ) (14318298202708,14325806303348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30049632112965,30203090070460), powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30181755745123,30336504596889)⟩,⟨powerIntervalFromScaled (238803633581963351/200000000000000000:ℚ) (12956862353673,12961765068109), powerIntervalFromScaled (615777190396162449/500000000000000000:ℚ) (13556178445537,13562203511404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (34187555605416,34382674941759), powerIntervalFromScaled (727875993031/411159552000:ℚ) (34338517762000,34535203132242)⟩,⟨powerIntervalFromScaled (321562103430983351/200000000000000000:ℚ) (20011238753904,20031522972445), powerIntervalFromScaled (825712117163812449/500000000000000000:ℚ) (20809150267390,20831432760626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6044852074174,6058890682605), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30647044003310,30806360334091), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30771735410995,30932281400875)⟩,⟨powerIntervalFromScaled (24929369536907443/20000000000000000:ℚ) (13796663262167,13803149687227), powerIntervalFromScaled (641933108267486097/500000000000000000:ℚ) (14405518088859,14413199760196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30181755745123,30336504596889), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30314190723372,30470236224829)⟩,⟨powerIntervalFromScaled (23998793020533443/20000000000000000:ℚ) (13050837816900,13055913886402), powerIntervalFromScaled (618830849465186097/500000000000000000:ℚ) (13654495593319,13660708528024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (727875993031/411159552000:ℚ) (34338517762000,34535203132242), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34489837179840,34688095405595)⟩,⟨powerIntervalFromScaled (32312317054287443/20000000000000000:ℚ) (20153312984985,20173949655265), powerIntervalFromScaled (829723808503486097/500000000000000000:ℚ) (20957006013975,20979663766110)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (205/256:ℚ) (6174832108290,6188565826555)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30771735410995,30932281400875), powerIntervalFromScaled (346570454573/205579776000:ℚ) (30896698757888,31058479458652)⟩,⟨powerIntervalFromScaled (250321032280943841/200000000000000000:ℚ) (13879798868453,13886446217606), powerIntervalFromScaled (644589089818993731/500000000000000000:ℚ) (14492670059781,14500525938542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30314190723372,30470236224829), powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30446937148704,30604285063569)⟩,⟨powerIntervalFromScaled (241170138528483841/200000000000000000:ℚ) (13144860959913,13150111463298), powerIntervalFromScaled (621879370064843731/500000000000000000:ℚ) (13752870563501,13759272514315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34489837179840,34688095405595), powerIntervalFromScaled (730842420401/411159552000:ℚ) (34641513975318,34841351887834)⟩,⟨powerIntervalFromScaled (324683067657843841/200000000000000000:ℚ) (20295597038305,20316588150490), powerIntervalFromScaled (833732711278093731/500000000000000000:ℚ) (21105088446333,21128123563564)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6174832108290,6188565826555), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (30896698757888,31058479458652), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31021934125638,31184954595786)⟩,⟨powerIntervalFromScaled (125672743123290759/100000000000000000:ℚ) (13962857897192,13969666749858), powerIntervalFromScaled (129447581755884499/100000000000000000:ℚ) (14579751975048,14587782687223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30446937148704,30604285063569), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30579995121940,30738651222214)⟩,⟨powerIntervalFromScaled (121175127031450759/100000000000000000:ℚ) (13238929732063,13244355738737), powerIntervalFromScaled (124984548020164499/100000000000000000:ℚ) (13851301247675,13857893352200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (730842420401/411159552000:ℚ) (34641513975318,34841351887834), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34793548264616,34994972704765)⟩,⟨powerIntervalFromScaled (163120895297590759/100000000000000000:ℚ) (20438089000763,20459436536411), powerIntervalFromScaled (167547762845674499/100000000000000000:ℚ) (21253395606000,21276810185781)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (207/256:ℚ) (6306304326933,6319716859048)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31021934125638,31184954595786), powerIntervalFromScaled (115956586149/68526592000:ℚ) (31147441595766,31311706900504)⟩,⟨powerIntervalFromScaled (157729407760727011/125000000000000000:ℚ) (14045838290119,14052809215363), powerIntervalFromScaled (1299759104163546313/1000000000000000000:ℚ) (14666761704960,14674967865825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30579995121940,30738651222214), powerIntervalFromScaled (1382467453049/822319104000:ℚ) (30713364743729,30873334809686)⟩,⟨powerIntervalFromScaled (152205170214502011/125000000000000000:ℚ) (13333042093512,13338644663481), powerIntervalFromScaled (1255921895081746313/1000000000000000000:ℚ) (13949785548196,13956568934379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34793548264616,34994972704765), powerIntervalFromScaled (244602949257/137053184000:ℚ) (34945940163717,35148957981979)⟩,⟨powerIntervalFromScaled (204874584497952011/125000000000000000:ℚ) (20580786968200,20602492900268), powerIntervalFromScaled (1683484212311046313/1000000000000000000:ℚ) (21401925543410,21425721674456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6306304326933,6319716859048), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (31147441595766,31311706900504), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31273221249666,31438736460897)⟩,⟨powerIntervalFromScaled (1266928629838801519/1000000000000000000:ℚ) (14128737999614,14135871556174), powerIntervalFromScaled (1305028013445792523/1000000000000000000:ℚ) (14753697130457,14762079344600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1382467453049/822319104000:ℚ) (30713364743729,30873334809686), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30847046114550,31008335934725)⟩,⟨powerIntervalFromScaled (1223520944635101519/1000000000000000000:ℚ) (13427196015120,13432976199008), powerIntervalFromScaled (1261987960828592523/1000000000000000000:ℚ) (14048321378074,14055297164220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (244602949257/137053184000:ℚ) (34945940163717,35148957981979), powerIntervalFromScaled (45955753841/25697472000:ℚ) (35098689788409,35303307844859)⟩,⟨powerIntervalFromScaled (1646778486633901519/1000000000000000000:ℚ) (20723689045317,20745755338171), powerIntervalFromScaled (1691485151841992523/1000000000000000000:ℚ) (21550676317816,21574856080108)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (209/256:ℚ) (6439271195018,6452346074556)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31273221249666,31438736460897), powerIntervalFromScaled (349169062321/205579776000:ℚ) (31399273168604,31566043364921)⟩,⟨powerIntervalFromScaled (318001877621248609/250000000000000000:ℚ) (14211554988607,14218851724918), powerIntervalFromScaled (40946328735175571/31250000000000000:ℚ) (14840556143033,14849115004380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30847046114550,31008335934725), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (30981039334713,31143654705891)⟩,⟨powerIntervalFromScaled (307347499243348609/250000000000000000:ℚ) (13521389478329,13527348317393), powerIntervalFromScaled (39626364175706821/31250000000000000:ℚ) (14146906660865,14154075955650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (35098689788409,35303307844859), powerIntervalFromScaled (736775275141/411159552000:ℚ) (35251797254281,35458022418576)⟩,⟨powerIntervalFromScaled (413638591089823609/250000000000000000:ℚ) (20866793345584,20889221955004), powerIntervalFromScaled (26554381638923723/15625000000000000:ℚ) (21699645997183,21724211461978)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6439271195018,6452346074556), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (349169062321/205579776000:ℚ) (31399273168604,31566043364921), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31525597433716,31693627700392)⟩,⟨powerIntervalFromScaled (1277071880134296973/1000000000000000000:ℚ) (14294287230495,14301747684718), powerIntervalFromScaled (657761298324107579/500000000000000000:ℚ) (14927336644653,14936072736494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (30981039334713,31143654705891), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31115344504358,31279291231561)⟩,⟨powerIntervalFromScaled (1235248496745196973/1000000000000000000:ℚ) (13615620475057,13621759001201), powerIntervalFromScaled (637044474882557579/500000000000000000:ℚ) (14245539330561,14252903233048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736775275141/411159552000:ℚ) (35251797254281,35458022418576), powerIntervalFromScaled (123043081471/68526592000:ℚ) (35405262676731,35613101828092)⟩,⟨powerIntervalFromScaled (1662324288701996973/1000000000000000000:ℚ) (21010097991135,21032890864322), powerIntervalFromScaled (853735004709107579/500000000000000000:ℚ) (21848832658118,21873785887949)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (211/256:ℚ) (6573735157770,6586455749005)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31525597433716,31693627700392), powerIntervalFromScaled (70093673239/41115955200:ℚ) (31652194126016,31821489554995)⟩,⟨powerIntervalFromScaled (256424343002411031/200000000000000000:ℚ) (14376932709056,14384557409104), powerIntervalFromScaled (660374109591344557/500000000000000000:ℚ) (15014036547670,15022950442683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31115344504358,31279291231561), powerIntervalFromScaled (278719504657/164463820800:ℚ) (31249961723456,31415245619932)⟩,⟨powerIntervalFromScaled (248219284415251031/200000000000000000:ℚ) (13709887007584,13716206243378), powerIntervalFromScaled (640061912838194557/500000000000000000:ℚ) (14344217331472,14351776931127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (35405262676731,35613101828092), powerIntervalFromScaled (739741702511/411159552000:ℚ) (35559086170956,35768546198160)⟩,⟨powerIntervalFromScaled (334017647862711031/200000000000000000:ℚ) (21153601112699,21176760188283), powerIntervalFromScaled (857726941749594557/500000000000000000:ℚ) (21998234385756,22023577434444)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6573735157770,6586455749005), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (70093673239/41115955200:ℚ) (31652194126016,31821489554995), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31779063326388,31949629016276)⟩,⟨powerIntervalFromScaled (1287156991458843977/1000000000000000000:ℚ) (14459489418381,14467278881943), powerIntervalFromScaled (132595936162103487/100000000000000000:ℚ) (15100653774743,15109746035022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (278719504657/164463820800:ℚ) (31249961723456,31415245619932), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31384891091812,31551517979024)⟩,⟨powerIntervalFromScaled (1246933751202843977/1000000000000000000:ℚ) (13804187088455,13810688047147), powerIntervalFromScaled (128614825789583487/100000000000000000:ℚ) (14442938618147,14450694994850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739741702511/411159552000:ℚ) (35559086170956,35768546198160), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35713267851963,35924355653327)⟩,⟨powerIntervalFromScaled (1677846195952843977/1000000000000000000:ℚ) (21297300849489,21320828057539), powerIntervalFromScaled (172343202532613487/100000000000000000:ℚ) (22147849273700,22173584186355)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (213/256:ℚ) (6709698641068,6722048140097)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31779063326388,31949629016276), powerIntervalFromScaled (117255890023/68526592000:ℚ) (31906205115591,32078046171650)⟩,⟨powerIntervalFromScaled (1292177685928201407/1000000000000000000:ℚ) (14541955362770,14549910097344), powerIntervalFromScaled (129995702986037/97656250000000:ℚ) (15187186258763,15196457435843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31384891091812,31551517979024), powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31520132709062,31688108416675)⟩,⟨powerIntervalFromScaled (1252760462470601407/1000000000000000000:ℚ) (13898518740366,13905202425901), powerIntervalFromScaled (8076013894246993/6250000000000000:ℚ) (14541701155243,14549655379303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35713267851963,35924355653327), powerIntervalFromScaled (247569376627/137053184000:ℚ) (35867807834565,36080530317930)⟩,⟨powerIntervalFromScaled (1685598138485701407/1000000000000000000:ℚ) (21441195349131,21465092611158), powerIntervalFromScaled (1352659697816421/781250000000000:ℚ) (22297675423910,22323804236940)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6709698641068,6722048140097), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (117255890023/68526592000:ℚ) (31906205115591,32078046171650), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32033619574261,32206741108394)⟩,⟨powerIntervalFromScaled (324295943746612943/250000000000000000:ℚ) (14624328556676,14632449059590), powerIntervalFromScaled (334084526196200677/250000000000000000:ℚ) (15273631942770,15283082577650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31520132709062,31688108416675), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31655686674676,31825017040547)⟩,⟨powerIntervalFromScaled (314644133583387943/250000000000000000:ℚ) (13992879996069,13999747403100), powerIntervalFromScaled (324541424500025677/250000000000000000:ℚ) (14640502917445,14648656049616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247569376627/137053184000:ℚ) (35867807834565,36080530317930), powerIntervalFromScaled (372095671783/205579776000:ℚ) (36022706233380,36237070316102)⟩,⟨powerIntervalFromScaled (423336011720962943/250000000000000000:ℚ) (21585282767577,21609551996544), powerIntervalFromScaled (434842756388900677/250000000000000000:ℚ) (22447710946641,22474235687755)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (215/256:ℚ) (6847164051780,6859125487630)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32033619574261,32206741108394), powerIntervalFromScaled (353066973943/205579776000:ℚ) (32161306782906,32335713913655)⟩,⟨powerIntervalFromScaled (130217523531155253/100000000000000000:ℚ) (14706607024615,14714893783058), powerIntervalFromScaled (670752827549082131/500000000000000000:ℚ) (15359988779876,15369619403050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31655686674676,31825017040547), powerIntervalFromScaled (82631034913/48371712000:ℚ) (31791553087959,31962243958123)⟩,⟨powerIntervalFromScaled (126438194535305253/100000000000000000:ℚ) (14087268898265,14094321012176), powerIntervalFromScaled (652079329772482131/500000000000000000:ℚ) (14739341889353,14747694980848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (36022706233380,36237070316102), powerIntervalFromScaled (745674557251/411159552000:ℚ) (36177963162835,36393975771770)⟩,⟨powerIntervalFromScaled (170108390122345253/100000000000000000:ℚ) (21729561269010,21754204369341), powerIntervalFromScaled (873665920454832131/500000000000000000:ℚ) (22597953960341,22624876648559)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6847164051780,6859125487630), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (353066973943/205579776000:ℚ) (32161306782906,32335713913655), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32289266821910,32464964674445)⟩,⟨powerIntervalFromScaled (653576021845846059/500000000000000000:ℚ) (14788788801092,14797242292138), powerIntervalFromScaled (67332931224466059/50000000000000000:ℚ) (15446254733197,15456065864677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (31791553087959,31962243958123), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31927732048048,32099789276710)⟩,⟨powerIntervalFromScaled (635088337098496059/500000000000000000:ℚ) (14181683499515,14188921296429), powerIntervalFromScaled (65507054235791059/50000000000000000:ℚ) (14838216065396,14846770157901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (36177963162835,36393975771770), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36333578737167,36551246808655)⟩,⟨powerIntervalFromScaled (854408840842296059/500000000000000000:ℚ) (21874029025774,21899047893357), powerIntervalFromScaled (87764341895516059/50000000000000000:ℚ) (22748402591583,22775725237239)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (217/256:ℚ) (6986133778090,6997690013803)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32289266821910,32464964674445), powerIntervalFromScaled (354366277817/205579776000:ℚ) (32417499771534,32594493477643)⟩,⟨powerIntervalFromScaled (1312114177024449493/1000000000000000000:ℚ) (14870871930521,14879492621160), powerIntervalFromScaled (675898494023663263/500000000000000000:ℚ) (15532427775762,15542419925104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31927732048048,32099789276710), powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32064223653918,32237653103438)⟩,⟨powerIntervalFromScaled (1275960699638249493/1000000000000000000:ℚ) (14276121862128,14283546308929), powerIntervalFromScaled (658056475313413263/500000000000000000:ℚ) (14937123449722,14945879575412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36333578737167,36551246808655), powerIntervalFromScaled (748640984621/411159552000:ℚ) (36489553070421,36708883550275)⟩,⟨powerIntervalFromScaled (1716545368550149493/1000000000000000000:ℚ) (22018684218285,22044080740486), powerIntervalFromScaled (881617997655263263/500000000000000000:ℚ) (22899054974972,22926779579721)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6986133778090,6997690013803), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (354366277817/205579776000:ℚ) (32417499771534,32594493477643), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32546005711915,32724300409996)⟩,⟨powerIntervalFromScaled (1317061612316104749/1000000000000000000:ℚ) (14952854467164,14961642814325), powerIntervalFromScaled (135692072097816879/100000000000000000:ℚ) (15618505890463,15628679556795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32064223653918,32237653103438), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32201028004378,32375835545262)⟩,⟨powerIntervalFromScaled (1281734000554504749/1000000000000000000:ℚ) (14370582058080,14378194112426), powerIntervalFromScaled (132207423450476879/100000000000000000:ℚ) (15036062056126,15045021237678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (36489553070421,36708883550275), powerIntervalFromScaled (375062099153/205579776000:ℚ) (36645886276452,36866886119945)⟩,⟨powerIntervalFromScaled (1724266942204804749/1000000000000000000:ℚ) (22163525034958,22189301090623), powerIntervalFromScaled (177117929197306879/100000000000000000:ℚ) (23049909253086,23078037809913)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (219/256:ℚ) (7126610189812,7137743923519)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32546005711915,32724300409996), powerIntervalFromScaled (118555193897/68526592000:ℚ) (32674784723065,32854385558119)⟩,⟨powerIntervalFromScaled (1321994326680185889/1000000000000000000:ℚ) (15034734475043,15043690925624), powerIntervalFromScaled (136202979860229097/100000000000000000:ℚ) (15704487069960,15714842742006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32201028004378,32375835545262), powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32338145198074,32514336708962)⟩,⟨powerIntervalFromScaled (1287496555926485889/1000000000000000000:ℚ) (14465062168912,14472862779252), powerIntervalFromScaled (132802491368659097/100000000000000000:ℚ) (15135029907931,15144193158542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (36645886276452,36866886119945), powerIntervalFromScaled (250535803997/137053184000:ℚ) (36802578468925,37025254640776)⟩,⟨powerIntervalFromScaled (1731982383133885889/1000000000000000000:ℚ) (22308549672118,22334707131583), powerIntervalFromScaled (177911670686799097/100000000000000000:ℚ) (23200963576372,23229498069595)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7126610189812,7137743923519), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (118555193897/68526592000:ℚ) (32674784723065,32854385558119), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32803836884876,32984749008496)⟩,⟨powerIntervalFromScaled (66345614866840249/50000000000000000:ℚ) (15116510027876,15125635018772), powerIntervalFromScaled (341781049088672643/250000000000000000:ℚ) (15790369316627,15800907472736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32338145198074,32514336708962), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32475575333489,32653156701142)⟩,⟨powerIntervalFromScaled (64662417241885249/50000000000000000:ℚ) (14559560285641,14567550391233), powerIntervalFromScaled (333491241404822643/250000000000000000:ℚ) (15234025037915,15243393361314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (36802578468925,37025254640776), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36959629761318,37183989235678)⟩,⟨powerIntervalFromScaled (86984583596140249/50000000000000000:ℚ) (22453756333929,22480297059031), powerIntervalFromScaled (446762054768222643/250000000000000000:ℚ) (23352216103089,23381158508366)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (221/256:ℚ) (7268595638698,7279289404676)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32803836884876,32984749008496), powerIntervalFromScaled (4199586889/2418585600:ℚ) (32933162277115,33115390847479)⟩,⟨powerIntervalFromScaled (332953875402923039/250000000000000000:ℚ) (15198179209009,15207473167137), powerIntervalFromScaled (686101944891733191/500000000000000000:ℚ) (15876150642477,15886871750647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32475575333489,32653156701142), powerIntervalFromScaled (11371381591/6578552832:ℚ) (32613318508943,32792295628236)⟩,⟨powerIntervalFromScaled (324747336618248039/250000000000000000:ℚ) (14654074508670,14662255039593), powerIntervalFromScaled (669947183929583191/500000000000000000:ℚ) (15333045488226,15342619878689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36959629761318,37183989235678), powerIntervalFromScaled (44386696433/24185856000:ℚ) (37117040266920,37343090027360)⟩,⟨powerIntervalFromScaled (436848697313973039/250000000000000000:ℚ) (22599143232321,22626069076399), powerIntervalFromScaled (897486903885783191/500000000000000000:ℚ) (23503664999230,23533017283567)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7268595638698,7279289404676), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (4199586889/2418585600:ℚ) (32933162277115,33115390847479), powerIntervalFromScaled (59602422917/34263296000:ℚ) (33062760979429,33246311161291)⟩,⟨powerIntervalFromScaled (334175979233754751/250000000000000000:ℚ) (15279740111339,15289203453666), powerIntervalFromScaled (688634427274382619/500000000000000000:ℚ) (15961829069091,15972733586996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (32613318508943,32792295628236), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32751374822596,32931753596501)⟩,⟨powerIntervalFromScaled (326179885029454751/250000000000000000:ℚ) (14748602947696,14756974824869), powerIntervalFromScaled (672906549034882619/500000000000000000:ℚ) (15432089310275,15441870752643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (37117040266920,37343090027360), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37274810098832,37502557138330)⟩,⟨powerIntervalFromScaled (438772928978879751/250000000000000000:ℚ) (22744708586907,22772021394815), powerIntervalFromScaled (901446726126332619/500000000000000000:ℚ) (23655308438441,23685072560196)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (223/256:ℚ) (7412092458743,7422328628452)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (33062760979429,33246311161291), powerIntervalFromScaled (358264189439/205579776000:ℚ) (33192633071340,33377510036024)⟩,⟨powerIntervalFromScaled (335394380210249103/250000000000000000:ℚ) (15361190837255,15370823970828), powerIntervalFromScaled (1382319066421792647/1000000000000000000:ℚ) (16047402627551,16058491002569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32751374822596,32931753596501), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (32889744372443,33071530712022)⟩,⟨powerIntervalFromScaled (327609726289424103/250000000000000000:ℚ) (14843143721630,14851707856829), powerIntervalFromScaled (1351721134021592647/1000000000000000000:ℚ) (15531154564662,15541144034354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37274810098832,37502557138330), powerIntervalFromScaled (757540266731/411159552000:ℚ) (37432939369971,37662390690897)⟩,⟨powerIntervalFromScaled (440695608195324103/250000000000000000:ℚ) (22890450624916,22918152233031), powerIntervalFromScaled (1810807131909092647/1000000000000000000:ℚ) (23807144601950,23837322510841)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7412092458743,7422328628452), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (358264189439/205579776000:ℚ) (33192633071340,33377510036024), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33322778632253,33508987557640)⟩,⟨powerIntervalFromScaled (134643629096613411/100000000000000000:ℚ) (15442529498560,15452332820529), powerIntervalFromScaled (1387354501284010633/1000000000000000000:ℚ) (16132869358378,16144142027616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (32889744372443,33071530712022), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33028427256323,33211627080716)⟩,⟨powerIntervalFromScaled (131614742107643411/100000000000000000:ℚ) (14937694958500,14946452254374), powerIntervalFromScaled (1357618453591610633/1000000000000000000:ℚ) (15630239321099,15640437784127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (37432939369971,37662390690897), powerIntervalFromScaled (23719483763/12848736000:ℚ) (37591428193066,37822590807169)⟩,⟨powerIntervalFromScaled (177046692082923411/100000000000000000:ℚ) (23036367581120,23064459817347), powerIntervalFromScaled (1818714826236910633/1000000000000000000:ℚ) (23959171678498,23989765315612)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (225/256:ℚ) (7557102966475,7566863749579)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33322778632253,33508987557640), powerIntervalFromScaled (119854497771/68526592000:ℚ) (33453197741449,33640743811971)⟩,⟨powerIntervalFromScaled (1351280205049025749/1000000000000000000:ℚ) (15523754216412,15533728114064), powerIntervalFromScaled (69618756756283587/50000000000000000:ℚ) (16218227311458,16229684701780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33028427256323,33211627080716), powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33167423571910,33352042808323)⟩,⟨powerIntervalFromScaled (1321845067456025749/1000000000000000000:ℚ) (15032254795376,15041206145461), powerIntervalFromScaled (68175251738043587/50000000000000000:ℚ) (15729341658305,15739750071291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (37591428193066,37822590807169), powerIntervalFromScaled (253502231367/137053184000:ℚ) (37750276680660,37983157609060)⟩,⟨powerIntervalFromScaled (1778145161130325749/1000000000000000000:ℚ) (23182457697752,23210942381534), powerIntervalFromScaled (91330825741728587/50000000000000000:ℚ) (24111387864270,24142399162066)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7557102966475,7566863749579), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (119854497771/68526592000:ℚ) (33453197741449,33640743811971), powerIntervalFromScaled (1440852581/822319104:ℚ) (33583890478090,33772778884723)⟩,⟨powerIntervalFromScaled (54244369637167913/40000000000000000:ℚ) (15604863121259,15615007972039), powerIntervalFromScaled (55895237761835229/40000000000000000:ℚ) (16303474545991,16315117074045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33167423571910,33352042808323), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33306733416723,33492778000416)⟩,⟨powerIntervalFromScaled (53101272959011913/40000000000000000:ℚ) (15126821378279,15135967667018), powerIntervalFromScaled (54775234224607229/40000000000000000:ℚ) (15828459663947,15839078974137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (37750276680660,37983157609060), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37909484945114,38144091218282)⟩,⟨powerIntervalFromScaled (71432685394011913/40000000000000000:ℚ) (23328719224447,23357598166773), powerIntervalFromScaled (73380487096071229/40000000000000000:ℚ) (24263791362821,24295222245136)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (227/256:ℚ) (7703629461241,7712896906620)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33583890478090,33772778884723), powerIntervalFromScaled (360862797187/205579776000:ℚ) (33714856921218,33905092861470)⟩,⟨powerIntervalFromScaled (68046168827318461/50000000000000000:ℚ) (15685854352773,15696170524317), powerIntervalFromScaled (1402371904250303023/1000000000000000000:ℚ) (16388609130413,16400437202656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33306733416723,33492778000416), powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33446356888120,33633832762398)⟩,⟨powerIntervalFromScaled (66660383520483461/50000000000000000:ℚ) (15221392862115,15230734964872), powerIntervalFromScaled (1375245894343103023/1000000000000000000:ℚ) (15927591434545,15938422579826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37909484945114,38144091218282), powerIntervalFromScaled (763473121471/411159552000:ℚ) (38069053098603,38305391756351)⟩,⟨powerIntervalFromScaled (89674141162438461/50000000000000000:ℚ) (23475150418175,23504425421587), powerIntervalFromScaled (1842401793738403023/1000000000000000000:ℚ) (24416380385002,24448232767062)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7703629461241,7712896906620), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (360862797187/205579776000:ℚ) (33714856921218,33905092861470), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33846097149754,34037685827660)⟩,⟨powerIntervalFromScaled (170715323742402939/125000000000000000:ℚ) (15766726059784,15777213909944), powerIntervalFromScaled (1407347992051313671/1000000000000000000:ℚ) (16473629142343,16485643155068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33446356888120,33633832762398), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33586294083299,33775207199500)⟩,⟨powerIntervalFromScaled (167359073328677939/125000000000000000:ℚ) (15315967410572,15325506193651), powerIntervalFromScaled (1381100129235313671/1000000000000000000:ℚ) (16026735075398,16037778984310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (38069053098603,38305391756351), powerIntervalFromScaled (63746361263/34263296000:ℚ) (38228981253119,38467059344590)⟩,⟨powerIntervalFromScaled (225142775959715439/125000000000000000:ℚ) (23621749543157,23651422401759), powerIntervalFromScaled (1850285343744313671/1000000000000000000:ℚ) (24569153148911,24601428937336)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (229/256:ℚ) (7851674225486,7860430222228)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33846097149754,34037685827660), powerIntervalFromScaled (362162101061/205579776000:ℚ) (33977611242502,34170557868614)⟩,⟨powerIntervalFromScaled (342626714811242667/250000000000000000:ℚ) (15847476400224,15858136277096), powerIntervalFromScaled (1412309183866656849/1000000000000000000:ℚ) (16558532668520,16570733007886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33586294083299,33775207199500), powerIntervalFromScaled (1443682839347/822319104000:ℚ) (33726545099302,33916901416788)⟩,⟨powerIntervalFromScaled (336131638149867667/250000000000000000:ℚ) (15410543196058,15420279516717), powerIntervalFromScaled (1386943538684056849/1000000000000000000:ℚ) (16125888700507,16137146292264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (38228981253119,38467059344590), powerIntervalFromScaled (766439548841/411159552000:ℚ) (38389269520472,38629094104123)⟩,⟨powerIntervalFromScaled (452198817395367667/250000000000000000:ℚ) (23768514870813,23798587370281), powerIntervalFromScaled (1858162807417556849/1000000000000000000:ℚ) (24722107879806,24754808972615)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7851674225486,7860430222228), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (362162101061/205579776000:ℚ) (33977611242502,34170557868614), powerIntervalFromScaled (181405876499/102789888000:ℚ) (34109399278144,34303709069524)⟩,⟨powerIntervalFromScaled (171909520337299227/125000000000000000:ℚ) (15928103541063,15938935783016), powerIntervalFromScaled (708627728109284633/500000000000000000:ℚ) (16643317804741,16655704846798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1443682839347/822319104000:ℚ) (33726545099302,33916901416788), powerIntervalFromScaled (723232678453/411159552000:ℚ) (33867110033015,34058915519155)⟩,⟨powerIntervalFromScaled (168771193547299227/125000000000000000:ℚ) (15505118399619,15515053106089), powerIntervalFromScaled (696388050590834633/500000000000000000:ℚ) (16225050432496,16236522616996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (38389269520472,38629094104123), powerIntervalFromScaled (383961381263/205579776000:ℚ) (38549918012291,38791496155881)⟩,⟨powerIntervalFromScaled (227055248811924227/125000000000000000:ℚ) (23915444679691,23945918597276), powerIntervalFromScaled (933017082427134633/500000000000000000:ℚ) (24875242810056,24908371096676)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (231/256:ℚ) (8001239525022,8009465803401)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (34109399278144,34303709069524), powerIntervalFromScaled (24230760329/13705318400:ℚ) (34241461335247,34437139515456)⟩,⟨powerIntervalFromScaled (1380030478630672631/1000000000000000000:ℚ) (16008605658246,16019610593949), powerIntervalFromScaled (1422186785732839701/1000000000000000000:ℚ) (16727982655804,16740556766519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (33867110033015,34058915519155), powerIntervalFromScaled (289849574893/164463820800:ℚ) (34007988981164,34201249611331)⟩,⟨powerIntervalFromScaled (1355801554117772631/1000000000000000000:ℚ) (15599691210865,15609825142366), powerIntervalFromScaled (1398597795320339701/1000000000000000000:ℚ) (16324218402540,16335906080385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (38549918012291,38791496155881), powerIntervalFromScaled (256468658737/137053184000:ℚ) (38710926840021,38954265620599)⟩,⟨powerIntervalFromScaled (1824082352045372631/1000000000000000000:ℚ) (24062537255403,24093414359944), powerIntervalFromScaled (1873899396247139701/1000000000000000000:ℚ) (25028556179062,25062113540333)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8001239525022,8009465803401), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (24230760329/13705318400:ℚ) (34241461335247,34437139515456), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34373797492258,34570849291351)⟩,⟨powerIntervalFromScaled (276953957093791129/200000000000000000:ℚ) (16088980936635,16100158885087), powerIntervalFromScaled (713551574568947041/500000000000000000:ℚ) (16812525335443,16825286870728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289849574893/164463820800:ℚ) (34007988981164,34201249611331), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34149182040322,34343903797875)⟩,⟨powerIntervalFromScaled (272284510012131129/200000000000000000:ℚ) (15694259827883,15704593814639), powerIntervalFromScaled (702204299895147041/500000000000000000:ℚ) (16423390750282,16435294812792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (38710926840021,38954265620599), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38872296114929,39117402618822)⟩,⟨powerIntervalFromScaled (366343267189271129/200000000000000000:ℚ) (24209790890548,24241072942479), powerIntervalFromScaled (940879240942497041/500000000000000000:ℚ) (25182046233202,25216034541387)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (233/256:ℚ) (8152327609298,8160005741739)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34373797492258,34570849291351), powerIntervalFromScaled (364760708809/205579776000:ℚ) (34506407827506,34704838482022)⟩,⟨powerIntervalFromScaled (1389494061735634709/1000000000000000000:ℚ) (16169227569960,16180578840515), powerIntervalFromScaled (1432004523264157179/1000000000000000000:ℚ) (16896943966280,16909893272019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34149182040322,34343903797875), powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34290689306904,34486878183183)⟩,⟨powerIntervalFromScaled (1367032516542034709/1000000000000000000:ℚ) (15788822457185,15799357320443), powerIntervalFromScaled (1410208493380257179/1000000000000000000:ℚ) (16522565623777,16534686953004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38872296114929,39117402618822), powerIntervalFromScaled (772372403581/411159552000:ℚ) (39034025948100,39280907270899)⟩,⟨powerIntervalFromScaled (1839343924002734709/1000000000000000000:ℚ) (24357203884676,24388892636032), powerIntervalFromScaled (1889611402151857179/1000000000000000000:ℚ) (25335711225771,25370132344560)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8152327609298,8160005741739), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (364760708809/205579776000:ℚ) (34506407827506,34704838482022), powerIntervalFromScaled (60901726791/34263296000:ℚ) (34639292419203,34839107172157)⟩,⟨powerIntervalFromScaled (1394203286046740689/1000000000000000000:ℚ) (16249343760739,16260868653137), powerIntervalFromScaled (718445442521386919/500000000000000000:ℚ) (16981236679756,16994374091836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34290689306904,34486878183183), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34432510877170,34630172871482)⟩,⟨powerIntervalFromScaled (1372631433986540689/1000000000000000000:ℚ) (15883377313610,15894113865657), powerIntervalFromScaled (707998727487636919/500000000000000000:ℚ) (16621741179400,16634080648149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (39034025948100,39280907270899), powerIntervalFromScaled (128975936211/68526592000:ℚ) (39196116450440,39444779696988)⟩,⟨powerIntervalFromScaled (1846965098106140689/1000000000000000000:ℚ) (24504774544191,24536871738621), powerIntervalFromScaled (948729068762936919/500000000000000000:ℚ) (25489549416909,25524405201426)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (235/256:ℚ) (8304940711654,8312052113684)⟩ ![
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (34639292419203,34839107172157), powerIntervalFromScaled (366060012683/205579776000:ℚ) (34772451345445,34973655446321)⟩,⟨powerIntervalFromScaled (349724359278067251/250000000000000000:ℚ) (16329327720248,16341026524641), powerIntervalFromScaled (720881105752735337/500000000000000000:ℚ) (17065401616092,17078727460424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34432510877170,34630172871482), powerIntervalFromScaled (1460377944701/822319104000:ℚ) (34574646847228,34773787966836)⟩,⟨powerIntervalFromScaled (344554820727242251/250000000000000000:ℚ) (15977922620272,15988861664452), powerIntervalFromScaled (710887731778485337/500000000000000000:ℚ) (16720915581795,16733474053635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (39196116450440,39444779696988), powerIntervalFromScaled (775338830951/411159552000:ℚ) (39358567732678,39609020017057)⟩,⟨powerIntervalFromScaled (463644960058992251/250000000000000000:ℚ) (24652501182322,24685008555093), powerIntervalFromScaled (952649334289535337/500000000000000000:ℚ) (25643559073554,25678851370368)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8304940711654,8312052113684), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (366060012683/205579776000:ℚ) (34772451345445,34973655446321), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34905884684210,35108483388951)⟩,⟨powerIntervalFromScaled (1403576493734588091/1000000000000000000:ℚ) (16409177668448,16421050665429), powerIntervalFromScaled (723309239891295037/500000000000000000:ℚ) (17149436924213,17162951516764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1460377944701/822319104000:ℚ) (34574646847228,34773787966836), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34717097313029,34917723573142)⟩,⟨powerIntervalFromScaled (1383796043912888091/1000000000000000000:ℚ) (16072456608486,16083598939215), powerIntervalFromScaled (713771249100845037/500000000000000000:ℚ) (16820087003786,16832865333067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (39358567732678,39609020017057), powerIntervalFromScaled (194205511159/102789888000:ℚ) (39521379905363,39773628350881)⟩,⟨powerIntervalFromScaled (1862188132457888091/1000000000000000000:ℚ) (24800382119045,24833301397050), powerIntervalFromScaled (956566487987795037/500000000000000000:ℚ) (25797738469366,25833469116493)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34905884684210,35108483388951), powerIntervalFromScaled (10823793191/6046464000:ℚ) (35173574910646,35378978616744)⟩,⟨powerIntervalFromScaled (1399518456402430963/1000000000000000000:ℚ) (16339918586104,16351640461648), powerIntervalFromScaled (366249605085444357/250000000000000000:ℚ) (17468668731464,17482905806421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34717097313029,34917723573142), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35002942114905,35206556733385)⟩,⟨powerIntervalFromScaled (1380639719284330963/1000000000000000000:ℚ) (16018930832825,16029957961104), powerIntervalFromScaled (361939058001469357/250000000000000000:ℚ) (17169143980724,17182702923835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (39521379905363,39773628350881), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39848087363386,40103949537952)⟩,⟨powerIntervalFromScaled (1861067978517730963/1000000000000000000:ℚ) (24778592388840,24811450892765), powerIntervalFromScaled (484373878115644357/250000000000000000:ℚ) (26279051977222,26316159702080)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (10823793191/6046464000:ℚ) (35173574910646,35378978616744), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35442363720025,35650593528567)⟩,⟨powerIntervalFromScaled (704357825366742527/500000000000000000:ℚ) (16497020867909,16509086151608), powerIntervalFromScaled (18433643176509617/12500000000000000:ℚ) (17637768381654,17652391631112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35002942114905,35206556733385), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35290046047356,35496673180125)⟩,⟨powerIntervalFromScaled (695826185579692527/500000000000000000:ℚ) (16205930537410,16217361275960), powerIntervalFromScaled (18241242740957117/12500000000000000:ℚ) (17369487111569,17383498797857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39848087363386,40103949537952), powerIntervalFromScaled (16307393737/8565824000:ℚ) (40176239705365,40435744212620)⟩,⟨powerIntervalFromScaled (938083448003742527/500000000000000000:ℚ) (25072810669796,25106492141285), powerIntervalFromScaled (24415081531575867/12500000000000000:ℚ) (26590928104628,26628935041670)⟩⟩])

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35442363720025,35650593528567), powerIntervalFromScaled (185303788121/102789888000:ℚ) (35712251732021,35923328795482)⟩,⟨powerIntervalFromScaled (708926008935668709/500000000000000000:ℚ) (16653552825934,16665962449038), powerIntervalFromScaled (371080981694547973/250000000000000000:ℚ) (17806319701706,17821330235104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35290046047356,35496673180125), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35578409872513,35788073738675)⟩,⟨powerIntervalFromScaled (701310125302218709/500000000000000000:ℚ) (16392849013998,16404686343685), powerIntervalFromScaled (367699605274372973/250000000000000000:ℚ) (17569790799560,17584258521429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (40176239705365,40435744212620), powerIntervalFromScaled (392860663373/205579776000:ℚ) (40505837809348,40769013326299)⟩,⟨powerIntervalFromScaled (945619808202668709/500000000000000000:ℚ) (25367608816639,25402119949075), powerIntervalFromScaled (492223094964972973/250000000000000000:ℚ) (26903460362470,26942373778092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (185303788121/102789888000:ℚ) (35712251732021,35923328795482), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35983239564477,36197185086592)⟩,⟨powerIntervalFromScaled (142692739299308831/100000000000000000:ℚ) (16809500684176,16822255503292), powerIntervalFromScaled (746947829755421617/500000000000000000:ℚ) (17974308235164,17989707083233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35578409872513,35788073738675), powerIntervalFromScaled (371355150683/205579776000:ℚ) (35868034350092,36080759231767)⟩,⟨powerIntervalFromScaled (141354320704228831/100000000000000000:ℚ) (16579672539064,16591919370539), powerIntervalFromScaled (741126537014171617/500000000000000000:ℚ) (17770040764258,17784967740767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (40505837809348,40769013326299), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40836882550592,41103757827412)⟩,⟨powerIntervalFromScaled (190628600072578831/100000000000000000:ℚ) (25662973738068,25698321158527), powerIntervalFromScaled (992276466796421617/500000000000000000:ℚ) (27216635217833,27256462310111)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35983239564477,36197185086592), powerIntervalFromScaled (12440206133/6852659200:ℚ) (36255327833422,36472163069058)⟩,⟨powerIntervalFromScaled (717970806330846541/500000000000000000:ℚ) (16964850799496,16977951597043), powerIntervalFromScaled (300681295003044949/200000000000000000:ℚ) (18141719658699,18157507773910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (35868034350092,36080759231767), powerIntervalFromScaled (29819712757/16446382080:ℚ) (36158920237414,36374730479567)⟩,⟨powerIntervalFromScaled (712210545611596541/500000000000000000:ℚ) (16766387512494,16779046686469), powerIntervalFromScaled (298732643213224949/200000000000000000:ℚ) (17970222848377,17985612225497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40836882550592,41103757827412), powerIntervalFromScaled (131942363581/68526592000:ℚ) (41169374801581,41439978661415)⟩,⟨powerIntervalFromScaled (960652955636596541/500000000000000000:ℚ) (25958892443968,25995082713361), powerIntervalFromScaled (400037606850184949/200000000000000000:ℚ) (27530439238756,27571187137565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (12440206133/6852659200:ℚ) (36255327833422,36472163069058), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36528517153079,36748263408108)⟩,⟨powerIntervalFromScaled (1444894514804206231/1000000000000000000:ℚ) (17119589660064,17133037144738), powerIntervalFromScaled (60514247898491141/40000000000000000:ℚ) (18308539780552,18324718037559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (36158920237414,36374730479567), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36451068289421,36669988299698)⟩,⟨powerIntervalFromScaled (1435253755203406231/1000000000000000000:ℚ) (16952980455628,16966054743155), powerIntervalFromScaled (60201147464851141/40000000000000000:ℚ) (18170323015861,18186177866737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (41169374801581,41439978661415), powerIntervalFromScaled (99327576107/51394944000:ℚ) (41503315432050,41777676770819)⟩,⟨powerIntervalFromScaled (1936299211620106231/1000000000000000000:ℚ) (26255352043706,26292391656912), powerIntervalFromScaled (80631901349335141/40000000000000000:ℚ) (27844859092549,27886534859682)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36528517153079,36748263408108), powerIntervalFromScaled (187902395869/102789888000:ℚ) (36802808135876,37025486767051)⟩,⟨powerIntervalFromScaled (290757187737870197/200000000000000000:ℚ) (17273703883836,17287498691064), powerIntervalFromScaled (761122326237383809/500000000000000000:ℚ) (18474754539054,18491323735141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36451068289421,36669988299698), powerIntervalFromScaled (751057854043/411159552000:ℚ) (36744479258690,36966533507251)⟩,⟨powerIntervalFromScaled (289208210464710197/200000000000000000:ℚ) (17139438009364,17152930112117), powerIntervalFromScaled (758174663247383809/500000000000000000:ℚ) (18370327350025,18386650675240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (41503315432050,41777676770819), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41838705308996,42116853095206)⟩,⟨powerIntervalFromScaled (390253153317290197/200000000000000000:ℚ) (26552339744484,26590235130493), powerIntervalFromScaled (1015690642645133809/500000000000000000:ℚ) (28159881544170,28202492173456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (187902395869/102789888000:ℚ) (36802808135876,37025486767051), powerIntervalFromScaled (31425341301/17131648000:ℚ) (37078201392461,37303833807288)⟩,⟨powerIntervalFromScaled (45706741403318071/31250000000000000:ℚ) (17427180217077,17441322909483), powerIntervalFromScaled (382892916775778939/250000000000000000:ℚ) (18640350001149,18657310856685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (36744479258690,36966533507251), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37039153895451,37264366914806)⟩,⟨powerIntervalFromScaled (45524463662111821/31250000000000000:ℚ) (17325746932312,17339659482863), powerIntervalFromScaled (381906244463728939/250000000000000000:ℚ) (18570222051735,18587016779579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41838705308996,42116853095206), powerIntervalFromScaled (66712788633/34263296000:ℚ) (42175545296707,42457508571252)⟩,⟨powerIntervalFromScaled (61443920069318071/31250000000000000:ℚ) (26849842849714,26888600371763), powerIntervalFromScaled (511734785874878939/250000000000000000:ℚ) (28475493454629,28519045872058)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (37078201392461,37303833807288), powerIntervalFromScaled (189201699743/102789888000:ℚ) (37354697531710,37583305188327)⟩,⟨powerIntervalFromScaled (1471383715344027841/1000000000000000000:ℚ) (17580005532943,17594496600811), powerIntervalFromScaled (1540837069803902483/1000000000000000000:ℚ) (18805312361008,18822665519891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37039153895451,37264366914806), powerIntervalFromScaled (756622889161/411159552000:ℚ) (37335092947606,37563489332450)⟩,⟨powerIntervalFromScaled (1467478965643027841/1000000000000000000:ℚ) (17511894099023,17526229661125), powerIntervalFromScaled (1538855484216202483/1000000000000000000:ℚ) (18769993437676,18787262424407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (42175545296707,42457508571252), powerIntervalFromScaled (401759945483/205579776000:ℚ) (42513836256770,42799644132747)⟩,⟨powerIntervalFromScaled (1981118105768627841/1000000000000000000:ℚ) (27147848757485,27187474713201), powerIntervalFromScaled (2062470964245902483/1000000000000000000:ℚ) (28791681779463,28836182843305)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (189201699743/102789888000:ℚ) (37354697531710,37583305188327), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (740044876585387231/500000000000000000:ℚ) (17732166830068,17747006691805), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (37335092947606,37563489332450), powerIntervalFromScaled (296642737/160609200:ℚ) (37632297160738,37863901567789)⟩,⟨powerIntervalFromScaled (739064647380187231/500000000000000000:ℚ) (17697866498242,17712627567112), powerIntervalFromScaled (1550040690416556127/1000000000000000000:ℚ) (18969627938625,18987373968739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (42513836256770,42799644132747), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42853579048098,43143260710612)⟩,⟨powerIntervalFromScaled (998001812838387231/500000000000000000:ℚ) (27446344959001,27486845580540), powerIntervalFromScaled (2077976604698856127/1000000000000000000:ℚ) (29108433567217,29153890068145)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T5Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T5Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T5Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T5Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T5Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T5Pack4Fast.wy smallRowParametersB6T5Pack4Fast.wz smallRowParametersB6T5Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5458139273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4521179273129/8000000000000:ℚ)):ℝ)*|v|^p+(((153269/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6194801273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3315441273129/8000000000000:ℚ)):ℝ)*|v|^p+(((216813/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB6T4Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB6T5Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
