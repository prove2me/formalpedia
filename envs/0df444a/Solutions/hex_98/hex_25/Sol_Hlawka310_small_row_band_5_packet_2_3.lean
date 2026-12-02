-- Prove2me | solution 1 for Hlawka310.small_row_band_5_packet_2_3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:52:12.263962+00:00
-- url     : https://prove2.me/submissions/041fec68-bb8c-40ae-ae7b-a150c810360b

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

def smallRowParametersB5T2Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(5054792273129/8000000000000:ℚ),(4481304273129/8000000000000:ℚ),(25747/125000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (232871063/1606092000:ℚ) (154349572374,157359142223)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132843300531299853/250000000000000000:ℚ) (3959848357021,3965243448410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (480079020094,486875320584)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (154349572374,157359142223), powerIntervalFromScaled (882523/3212184:ℚ) (613874134886,621856357874)⟩,⟨powerIntervalFromScaled (457969164274394543/1000000000000000000:ℚ) (3184825559792,3190185794261), powerIntervalFromScaled (703662377051380397/1000000000000000000:ℚ) (5975455227610,5979979146978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216), powerIntervalFromScaled (296642737/856582400:ℚ) (1012146731767,1022936867860)⟩,⟨powerIntervalFromScaled (417861113275794543/1000000000000000000:ℚ) (2784631623926,2789868856986), powerIntervalFromScaled (676938717094780397/1000000000000000000:ℚ) (5645924939547,5650670464485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (480079020094,486875320584), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1152576729313,1164163471085)⟩,⟨powerIntervalFromScaled (403738452953294543/1000000000000000000:ℚ) (2647834676814,2653011035501), powerIntervalFromScaled (671089432279380397/1000000000000000000:ℚ) (5574592731055,5579382561776)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (613874134886,621856357874), powerIntervalFromScaled (1090913437/3212184000:ℚ) (970371724796,980907905249)⟩,⟨powerIntervalFromScaled (61908162335151787/100000000000000000:ℚ) (4953206986046,4958324081910), powerIntervalFromScaled (740874983671295433/1000000000000000000:ℚ) (6444083771439,6448246897269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1012146731767,1022936867860), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1412045017502,1424900139821)⟩,⟨powerIntervalFromScaled (57468239989431787/100000000000000000:ℚ) (4441543247391,4446844294673), powerIntervalFromScaled (701047723983195433/1000000000000000000:ℚ) (5942952700378,5947499688453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1152576729313,1164163471085), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1607958783876,1621621768500)⟩,⟨powerIntervalFromScaled (55501023702641787/100000000000000000:ℚ) (4220571123681,4225925378928), powerIntervalFromScaled (687004724228595433/1000000000000000000:ℚ) (5769351997655,5774017742322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (970371724796,980907905249), powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457)⟩,⟨powerIntervalFromScaled (328771095541379061/500000000000000000:ℚ) (5410494229746,5415380866582), powerIntervalFromScaled (389162560980963229/500000000000000000:ℚ) (6926889826889,6930628894305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1412045017502,1424900139821), powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942)⟩,⟨powerIntervalFromScaled (305254950117129061/500000000000000000:ℚ) (4853051523996,4858211005722), powerIntervalFromScaled (367078896345663229/500000000000000000:ℚ) (6358664105215,6362896835981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1607958783876,1621621768500), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686)⟩,⟨powerIntervalFromScaled (292147904779929061/500000000000000000:ℚ) (4550822270648,4556090983159), powerIntervalFromScaled (357283208026963229/500000000000000000:ℚ) (6111607266010,6116031745518)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457), powerIntervalFromScaled (561399637/1284873600:ℚ) (1672204233932,1686107272127)⟩,⟨powerIntervalFromScaled (704996489241681199/1000000000000000000:ℚ) (5992061130510,5996573163513), powerIntervalFromScaled (766640527148941439/1000000000000000000:ℚ) (6775065979927,6778943892684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942), powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805)⟩,⟨powerIntervalFromScaled (657298344073881199/1000000000000000000:ℚ) (5407554784457,5412443089353), powerIntervalFromScaled (719782754383241439/1000000000000000000:ℚ) (6177083907353,6181458972962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2445727267709,2461724624547)⟩,⟨powerIntervalFromScaled (627434753999681199/1000000000000000000:ℚ) (5051430914644,5056503551871), powerIntervalFromScaled (693641431618441439/1000000000000000000:ℚ) (5851191879850,5855802581587)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1672204233932,1686107272127), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1951946113853,1966766015698)⟩,⟨powerIntervalFromScaled (709849883843939571/1000000000000000000:ℚ) (6052595340024,6057063472273), powerIntervalFromScaled (192841218036786877/250000000000000000:ℚ) (6836323120637,6840145607734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805), powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814)⟩,⟨powerIntervalFromScaled (661932914032339571/1000000000000000000:ℚ) (5463508713401,5468364864439), powerIntervalFromScaled (180952830041061877/250000000000000000:ℚ) (6227802707275,6232138795294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2445727267709,2461724624547), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2767113457053,2783621453199)⟩,⟨powerIntervalFromScaled (628164340093839571/1000000000000000000:ℚ) (5060039105562,5065107711981), powerIntervalFromScaled (173503142192361877/250000000000000000:ℚ) (5855779314275,5860386880667)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1951946113853,1966766015698), powerIntervalFromScaled (6239167681/12848736000:ℚ) (2100560061847,2115789421530)⟩,⟨powerIntervalFromScaled (181359146446974551/250000000000000000:ℚ) (6248301701532,6252621863587), powerIntervalFromScaled (378838579857823193/500000000000000000:ℚ) (6659326877607,6663307285472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2578118759500,2594348821408)⟩,⟨powerIntervalFromScaled (169395161450024551/250000000000000000:ℚ) (5653770796487,5658511367104), powerIntervalFromScaled (354937473741723193/500000000000000000:ℚ) (6052908448569,6057376351425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2767113457053,2783621453199), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2935819080715,2952524465614)⟩,⟨powerIntervalFromScaled (160440770344874551/250000000000000000:ℚ) (5221335271879,5226324412302), powerIntervalFromScaled (338080212697823193/500000000000000000:ℚ) (5636417051080,5641168558375)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (6239167681/12848736000:ℚ) (2100560061847,2115789421530), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2255045436932,2270648700578)⟩,⟨powerIntervalFromScaled (72429160950338957/100000000000000000:ℚ) (6233858228362,6238189622057), powerIntervalFromScaled (151300278596567413/200000000000000000:ℚ) (6644191871606,6648185465285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2578118759500,2594348821408), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580)⟩,⟨powerIntervalFromScaled (67661173460318957/100000000000000000:ℚ) (5641929785348,5646677826901), powerIntervalFromScaled (141749104643507413/200000000000000000:ℚ) (6038804175822,6043282388263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2935819080715,2952524465614), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3109897917014,3126759881298)⟩,⟨powerIntervalFromScaled (63868049143138957/100000000000000000:ℚ) (5184631653019,5189639527821), powerIntervalFromScaled (134595098219207413/200000000000000000:ℚ) (5597561815614,5602337525329)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2255045436932,2270648700578), powerIntervalFromScaled (429021187/803046000:ℚ) (2581753441237,2597989439562)⟩,⟨powerIntervalFromScaled (352650218733787971/500000000000000000:ℚ) (5995846467305,6000355781329), powerIntervalFromScaled (38331807996296061/50000000000000000:ℚ) (6775009434350,6778887397894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580), powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541)⟩,⟨powerIntervalFromScaled (329160891584837971/500000000000000000:ℚ) (5419895196865,5424776483150), powerIntervalFromScaled (35952096065921061/50000000000000000:ℚ) (6167771316320,6172153472382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3109897917014,3126759881298), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3474266638340,3491312952496)⟩,⟨powerIntervalFromScaled (307984043087087971/500000000000000000:ℚ) (4916752077895,4921884949081), powerIntervalFromScaled (34057545595886061/50000000000000000:ℚ) (5697470776683,5702183460664)⟩⟩])

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2581753441237,2597989439562), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2932308057124,2949009801110)⟩,⟨powerIntervalFromScaled (695903674889706601/1000000000000000000:ℚ) (5879172014153,5883763510485), powerIntervalFromScaled (757190289855719341/1000000000000000000:ℚ) (6653058340384,6657044215614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876)⟩,⟨powerIntervalFromScaled (650097984813106601/1000000000000000000:ℚ) (5320987324568,5325923696439), powerIntervalFromScaled (710269449590919341/1000000000000000000:ℚ) (6057837459671,6062301748257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3474266638340,3491312952496), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3860397556265,3877446128392)⟩,⟨powerIntervalFromScaled (603060042161506601/1000000000000000000:ℚ) (4766533742407,4771727396098), powerIntervalFromScaled (667938970145419341/1000000000000000000:ℚ) (5536292243565,5541105311339)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2932308057124,2949009801110), powerIntervalFromScaled (384895037/642436800:ℚ) (3306935361051,3323920186797)⟩,⟨powerIntervalFromScaled (681767743143831053/1000000000000000000:ℚ) (5705031592280,5709739401351), powerIntervalFromScaled (29721360975423221/40000000000000000:ℚ) (6471616119336,6475756454786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082)⟩,⟨powerIntervalFromScaled (637613867915331053/1000000000000000000:ℚ) (5171950791809,5176965050636), powerIntervalFromScaled (27890406986299221/40000000000000000:ℚ) (5895969938267,5900549810587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3860397556265,3877446128392), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4268461277741,4285317976582)⟩,⟨powerIntervalFromScaled (585627964165331053/1000000000000000000:ℚ) (4566031735837,4571295640207), powerIntervalFromScaled (26009002978859221/40000000000000000:ℚ) (5322511431555,5327446974952)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3306935361051,3323920186797), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240)⟩,⟨powerIntervalFromScaled (77571856471870243/125000000000000000:ℚ) (4970720784297,4975830160977), powerIntervalFromScaled (185134139563470163/250000000000000000:ℚ) (6439771509112,6443938188863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082), powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716)⟩,⟨powerIntervalFromScaled (72648425090920243/125000000000000000:ℚ) (4515395694454,4520675316293), powerIntervalFromScaled (174097729220670163/250000000000000000:ℚ) (5885203919839,5889791250248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4268461277741,4285317976582), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5151036621215,5166880992043)⟩,⟨powerIntervalFromScaled (64813388711832743/125000000000000000:ℚ) (3820168247723,3825574939218), powerIntervalFromScaled (161095991646220163/250000000000000000:ℚ) (5252606066402,5257578946371)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (357381989085562769/500000000000000000:ℚ) (6114083071519,6118505701257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (337673294950862769/500000000000000000:ℚ) (5626480389804,5631238124066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5151036621215,5166880992043), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (306293168939362769/500000000000000000:ℚ) (4877253807684,4882403322870)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15495417078090,15527013717011)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4250113717011/10000000000000:ℚ) (2854720520889,2859985083365)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234), powerIntervalFromScaled (527096249/401523000:ℚ) (17950887324114,17999801504671)⟩,⟨powerIntervalFromScaled (170620497275106601/1000000000000000000:ℚ) (749611799789,752471566254), powerIntervalFromScaled (153957561206520163/250000000000000000:ℚ) (4915140137046,4920273696630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16712153148514,16752119673603)⟩,⟨powerIntervalFromScaled (96988885948106601/1000000000000000000:ℚ) (327664856829,329315196652), powerIntervalFromScaled (122765515429820163/250000000000000000:ℚ) (3527596365997,3533002685406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15495417078090,15527013717011), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19019432019665,19076387539927)⟩,⟨powerIntervalFromScaled (284966362809706601/1000000000000000000:ℚ) (1589312235421,1593614338220), powerIntervalFromScaled (180872212087920163/250000000000000000:ℚ) (6223738008892,6228077243072)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17950887324114,17999801504671), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314)⟩,⟨powerIntervalFromScaled (413315948865781199/1000000000000000000:ℚ) (2740367144212,2745585785125), powerIntervalFromScaled (47158277847526061/50000000000000000:ℚ) (9178429286385,9179585822515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16712153148514,16752119673603), powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799)⟩,⟨powerIntervalFromScaled (289442531305781199/1000000000000000000:ℚ) (1626021299759,1630368052858), powerIntervalFromScaled (37917529999951061/50000000000000000:ℚ) (6668000630971,6671973459373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19019432019665,19076387539927), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22932053658307,23020747858500)⟩,⟨powerIntervalFromScaled (520170418420881199/1000000000000000000:ℚ) (3838136110438,3843541724712), powerIntervalFromScaled (51941774473456061/50000000000000000:ℚ) (10573221325281,10574088810444)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24164125214926,24263489983832)⟩,⟨powerIntervalFromScaled (371670295539379061/500000000000000000:ℚ) (6475528515064,6479665597985), powerIntervalFromScaled (523165646412363229/500000000000000000:ℚ) (10685019809227,10686061903464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799), powerIntervalFromScaled (296642737/205579776:ℚ) (21998580684656,22079396318858)⟩,⟨powerIntervalFromScaled (280008711319179061/500000000000000000:ℚ) (4276475369266,4281817735468), powerIntervalFromScaled (413960963163663229/500000000000000000:ℚ) (7583067329051,7586151417056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22932053658307,23020747858500), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25035703427487,25142795600360)⟩,⟨powerIntervalFromScaled (419104986179579061/500000000000000000:ℚ) (7721523078904,7724458058855), powerIntervalFromScaled (567130927238763229/500000000000000000:ℚ) (12023850584785,12027112848615)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24164125214926,24263489983832), powerIntervalFromScaled (252516587/160609200:ℚ) (26455556876097,26575540285078)⟩,⟨powerIntervalFromScaled (87820493536901787/100000000000000000:ℚ) (8267256189845,8269568555349), powerIntervalFromScaled (1204436425667695433/1000000000000000000:ℚ) (13127554393625,13132813585302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21998580684656,22079396318858), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945)⟩,⟨powerIntervalFromScaled (66165048234201787/100000000000000000:ℚ) (5460093639678,5464951777392), powerIntervalFromScaled (950023147554395433/1000000000000000000:ℚ) (9276368555325,9277392706345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25035703427487,25142795600360), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27238392755250,27365637997294)⟩,⟨powerIntervalFromScaled (96536275662511787/100000000000000000:ℚ) (9496637501060,9497358392219), powerIntervalFromScaled (1283446196889295433/1000000000000000000:ℚ) (14406301958917,14414045372959)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26455556876097,26575540285078), powerIntervalFromScaled (10309053917/6424368000:ℚ) (27642992872201,27774032910291)⟩,⟨powerIntervalFromScaled (1061945566265716649/1000000000000000000:ℚ) (10919094731062,10920507972168), powerIntervalFromScaled (1241120625317880397/1000000000000000000:ℚ) (13716597568121,13722979299284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24934592326351,25040780652187)⟩,⟨powerIntervalFromScaled (809795690009616649/1000000000000000000:ℚ) (7341070525129,7344406273857), powerIntervalFromScaled (967795399507480397/1000000000000000000:ℚ) (9531719480808,9532391375327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27238392755250,27365637997294), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28377060662065,28515056323060)⟩,⟨powerIntervalFromScaled (1140229154181016649/1000000000000000000:ℚ) (12116505720674,12119930063250), powerIntervalFromScaled (1315222966594780397/1000000000000000000:ℚ) (14931096123009,14939908397375)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (27642992872201,27774032910291), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28858356713282,29000961413825)⟩,⟨powerIntervalFromScaled (283182635367955457/250000000000000000:ℚ) (12000109980446,12003330884682), powerIntervalFromScaled (1318402378167407861/1000000000000000000:ℚ) (14983930335663,14992851742171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24934592326351,25040780652187), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102)⟩,⟨powerIntervalFromScaled (215472621721705457/250000000000000000:ℚ) (8043217303648,8045791875293), powerIntervalFromScaled (1025555220595107861/1000000000000000000:ℚ) (10376065004600,10376628825099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28377060662065,28515056323060), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29540706147052,29689909693408)⟩,⟨powerIntervalFromScaled (301534330114555457/250000000000000000:ℚ) (13154684571283,13159994621781), powerIntervalFromScaled (1387297206125707861/1000000000000000000:ℚ) (16143166645863,16154550039562)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28858356713282,29000961413825), powerIntervalFromScaled (10725834791/6424368000:ℚ) (30101732366876,30256416999398)⟩,⟨powerIntervalFromScaled (601867153852652347/500000000000000000:ℚ) (13116360407962,13121598639236), powerIntervalFromScaled (69797871107581021/50000000000000000:ℚ) (16290807887960,16302513848583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27001564898343,27126601966269)⟩,⟨powerIntervalFromScaled (456803020481852347/500000000000000000:ℚ) (8760064769663,8761769334503), powerIntervalFromScaled (54148795941936021/50000000000000000:ℚ) (11236887213708,11238816153976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29540706147052,29689909693408), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30729399344589,30890274295575)⟩,⟨powerIntervalFromScaled (635984625541152347/500000000000000000:ℚ) (14218226057780,14225593223967), powerIntervalFromScaled (72967157588466021/50000000000000000:ℚ) (17384260935403,17398416167438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (30101732366876,30256416999398), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31373202397905,31540489365017)⟩,⟨powerIntervalFromScaled (1274948036749394543/1000000000000000000:ℚ) (14266965062631,14274429381446), powerIntervalFromScaled (1473775450450563229/1000000000000000000:ℚ) (17636352882531,17651087418395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27001564898343,27126601966269), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394)⟩,⟨powerIntervalFromScaled (964931289896094543/1000000000000000000:ℚ) (9490419460080,9491149015734), powerIntervalFromScaled (1140044804788263229/1000000000000000000:ℚ) (12113639932811,12117059246656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30729399344589,30890274295575), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31943209293531,32116225140616)⟩,⟨powerIntervalFromScaled (1337714734520694543/1000000000000000000:ℚ) (15306120781460,15315713602764), powerIntervalFromScaled (1531349028010463229/1000000000000000000:ℚ) (18653343220297,18670468011565)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31373202397905,31540489365017), powerIntervalFromScaled (22076840893/12848736000:ℚ) (32019498235332,32193284472454)⟩,⟨powerIntervalFromScaled (274911240874346679/200000000000000000:ℚ) (15926730230054,15937644358352), powerIntervalFromScaled (371462126390099853/250000000000000000:ℚ) (17848115617986,17863340893314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28609700747788,28749919495648)⟩,⟨powerIntervalFromScaled (208809703864586679/200000000000000000:ℚ) (10650933278434,10651921952086), powerIntervalFromScaled (285378001969949853/250000000000000000:ℚ) (12136454153434,12139913528132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31943209293531,32116225140616), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32559554333901,32738818533209)⟩,⟨powerIntervalFromScaled (286311378786866679/200000000000000000:ℚ) (16902160825670,16915223284409), powerIntervalFromScaled (385100477908974853/250000000000000000:ℚ) (18814889157631,18832401281699)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (22076840893/12848736000:ℚ) (32019498235332,32193284472454), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32672848018691,32853266756380)⟩,⟨powerIntervalFromScaled (88187060591176289/62500000000000000:ℚ) (16548144986408,16560417885600), powerIntervalFromScaled (381064105971833821/250000000000000000:ℚ) (18527086271908,18543909777668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28609700747788,28749919495648), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605)⟩,⟨powerIntervalFromScaled (66875826294026289/62500000000000000:ℚ) (11040664903472,11042273833963), powerIntervalFromScaled (292289875502458821/250000000000000000:ℚ) (12568886437929,12573116972913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32559554333901,32738818533209), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33182203973779,33367836102461)⟩,⟨powerIntervalFromScaled (91562411207232539/62500000000000000:ℚ) (17482908581883,17497289866861), powerIntervalFromScaled (393928339623858821/250000000000000000:ℚ) (19449205016854,19468257648130)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32672848018691,32853266756380), powerIntervalFromScaled (22493621767/12848736000:ℚ) (33333261695941,33520447028875)⟩,⟨powerIntervalFromScaled (361869790252100863/250000000000000000:ℚ) (17177892302227,17191577313036), powerIntervalFromScaled (312544634115508707/200000000000000000:ℚ) (19215082813655,19233563245101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29709477809015,29860324992723)⟩,⟨powerIntervalFromScaled (273968982940675863/250000000000000000:ℚ) (11433243136764,11435497361821), powerIntervalFromScaled (239342193392468707/200000000000000000:ℚ) (13004552582605,13009582232138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33182203973779,33367836102461), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33811166550886,34003286911025)⟩,⟨powerIntervalFromScaled (374603689129300863/250000000000000000:ℚ) (18069376687887,18085118673380), powerIntervalFromScaled (322201431758508707/200000000000000000:ℚ) (20089814595282,20110454001210)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (33333261695941,33520447028875), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34000749136281,34194836017420)⟩,⟨powerIntervalFromScaled (742006911163649/500000000000000:ℚ) (17815883556405,17831033896823), powerIntervalFromScaled (1601247678256710457/1000000000000000000:ℚ) (19912015975904,19932211915274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29709477809015,29860324992723), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031)⟩,⟨powerIntervalFromScaled (560817716817349/500000000000000:ℚ) (11828542127487,11831466202611), powerIntervalFromScaled (1224165052617810457/1000000000000000000:ℚ) (13443322992119,13449179205629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33811166550886,34003286911025), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34446450341010,34645179955016)⟩,⟨powerIntervalFromScaled (765902153910899/500000000000000:ℚ) (18661457016667,18678601213003), powerIntervalFromScaled (1646282072016310457/1000000000000000000:ℚ) (20736607011742,20758879088791)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34000749136281,34194836017420), powerIntervalFromScaled (22910402641/12848736000:ℚ) (34675320131494,34876444366335)⟩,⟨powerIntervalFromScaled (1520596021108178061/1000000000000000000:ℚ) (18462032915666,18478701680346), powerIntervalFromScaled (819914453448019913/500000000000000000:ℚ) (20617799189438,20639769105064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30831472321376,30993359685061)⟩,⟨powerIntervalFromScaled (1147290534276878061/1000000000000000000:ℚ) (12226439111002,12230057111116), powerIntervalFromScaled (625760219384319913/500000000000000000:ℚ) (13885071068603,13891780792031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34446450341010,34645179955016), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35088063558988,35293524165078)⟩,⟨powerIntervalFromScaled (1565166141581078061/1000000000000000000:ℚ) (19259043952891,19277631506908), powerIntervalFromScaled (840768443385169913/500000000000000000:ℚ) (21389473847473,21413424121223)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (34675320131494,34876444366335), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35356984397258,35565282638176)⟩,⟨powerIntervalFromScaled (1557224848425346507/1000000000000000000:ℚ) (19116257171727,19134497331479), powerIntervalFromScaled (419616460668795571/250000000000000000:ℚ) (21332348430297,21356150675802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30831472321376,30993359685061), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760)⟩,⟨powerIntervalFromScaled (1172840067413546507/1000000000000000000:ℚ) (12626814245645,12631149766846), powerIntervalFromScaled (319693958483395571/250000000000000000:ℚ) (14329673058750,14337262736019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35088063558988,35293524165078), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35736014359684,35948328407413)⟩,⟨powerIntervalFromScaled (1598499191174746507/1000000000000000000:ℚ) (19862034266527,19882105962100), powerIntervalFromScaled (429192604899720571/250000000000000000:ℚ) (22048309025547,22073982650851)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35356984397258,35565282638176), powerIntervalFromScaled (4665436703/2569747200:ℚ) (36045751574418,36261361315098)⟩,⟨powerIntervalFromScaled (1593899417787763649/1000000000000000000:ℚ) (19778475591692,19798339993055), powerIntervalFromScaled (68686299876449217/40000000000000000:ℚ) (22055582078994,22081274892578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31975741822013,32149086088370)⟩,⟨powerIntervalFromScaled (1198282891544063649/1000000000000000000:ℚ) (13029550462738,13034626624159), powerIntervalFromScaled (52237198969537217/40000000000000000:ℚ) (14777007912894,14785503487467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35736014359684,35948328407413), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36390310838926,36609601484796)⟩,⟨powerIntervalFromScaled (1631802414030363649/1000000000000000000:ℚ) (20470326995770,20491923254389), powerIntervalFromScaled (70079260555241217/40000000000000000:ℚ) (22713008698952,22740450460166)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (36045751574418,36261361315098), powerIntervalFromScaled (367743343/200761500:ℚ) (36741631230233,36964690800189)⟩,⟨powerIntervalFromScaled (326123772848957127/200000000000000000:ℚ) (20448609780291,20470151145176), powerIntervalFromScaled (1755902905049543287/1000000000000000000:ℚ) (22787420790603,22815062294407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31975741822013,32149086088370), powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299)⟩,⟨powerIntervalFromScaled (244723577800857127/200000000000000000:ℚ) (13434533328470,13440372774217), powerIntervalFromScaled (1332981622360543287/1000000000000000000:ℚ) (15226957154921,15236384071462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36390310838926,36609601484796), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37050961034433,37277352137557)⟩,⟨powerIntervalFromScaled (333014958139117127/200000000000000000:ℚ) (21083823338339,21106984219749), powerIntervalFromScaled (1787169038786343287/1000000000000000000:ℚ) (23383471146507,23412725457782)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36741631230233,36964690800189), powerIntervalFromScaled (47279538341/25697472000:ℚ) (37092241207582,37319077825459)⟩,⟨powerIntervalFromScaled (1683878100052953433/1000000000000000000:ℚ) (21433055924761,21457119283538), powerIntervalFromScaled (1759080766378372417/1000000000000000000:ℚ) (22847780173945,22875583962472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32848596051860,33030809429788)⟩,⟨powerIntervalFromScaled (1265339721590053433/1000000000000000000:ℚ) (14109943111620,14117095317877), powerIntervalFromScaled (1330253926811272417/1000000000000000000:ℚ) (15181394151078,15190725855376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37050961034433,37277352137557), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37383671271907,37613659269221)⟩,⟨powerIntervalFromScaled (1714811080472953433/1000000000000000000:ℚ) (22011505346570,22037081928135), powerIntervalFromScaled (1788538910754572417/1000000000000000000:ℚ) (23409697245642,23439023039393)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (47279538341/25697472000:ℚ) (37092241207582,37319077825459), powerIntervalFromScaled (23743964389/12848736000:ℚ) (37444632859587,37675281418755)⟩,⟨powerIntervalFromScaled (340488668255302979/200000000000000000:ℚ) (21779642850882,21804610153125), powerIntervalFromScaled (444579402165034033/250000000000000000:ℚ) (23214235638502,23243029723528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32848596051860,33030809429788), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33142343017974,33327565826966)⟩,⟨powerIntervalFromScaled (255615765140862979/200000000000000000:ℚ) (14318248003886,14325814811325), powerIntervalFromScaled (335886512370309033/250000000000000000:ℚ) (15403830806682,15413629233178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37383671271907,37613659269221), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37717972926716,37951589044545)⟩,⟨powerIntervalFromScaled (346317269541802979/200000000000000000:ℚ) (22327236089733,22353648124965), powerIntervalFromScaled (451487092809784033/250000000000000000:ℚ) (23743809044418,23774049279891)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (37444632859587,37675281418755), powerIntervalFromScaled (9539263843/5139494400:ℚ) (37798807361993,38033302858795)⟩,⟨powerIntervalFromScaled (430254875584361089/250000000000000000:ℚ) (22128189424002,22154073989236), powerIntervalFromScaled (1797567183697261819/1000000000000000000:ℚ) (23582775349344,23612573974014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33142343017974,33327565826966), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33437489212765,33625748109209)⟩,⟨powerIntervalFromScaled (322697629544036089/250000000000000000:ℚ) (14527065030516,14535051944494), powerIntervalFromScaled (1356811708738661819/1000000000000000000:ℚ) (15626842729478,15637113841477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37717972926716,37951589044545), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38053866987631,38291142538935)⟩,⟨powerIntervalFromScaled (437088377262586089/250000000000000000:ℚ) (22644232522359,22671489989255), powerIntervalFromScaled (1823351151711261819/1000000000000000000:ℚ) (24079286274354,24110451670373)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (9539263843/5139494400:ℚ) (37798807361993,38033302858795), powerIntervalFromScaled (11976177413/6424368000:ℚ) (38154765886168,38393143419593)⟩,⟨powerIntervalFromScaled (869803240780684473/500000000000000000:ℚ) (22478686603892,22505501735814), powerIntervalFromScaled (1816829380407832123/1000000000000000000:ℚ) (23953390187524,23984207580423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33437489212765,33625748109209), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621)⟩,⟨powerIntervalFromScaled (651737333319284473/500000000000000000:ℚ) (14736380727144,14744793193842), powerIntervalFromScaled (1370050760210632123/1000000000000000000:ℚ) (15850416052109,15861165751810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38053866987631,38291142538935), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38391354439953,38632320824067)⟩,⟨powerIntervalFromScaled (882556222062584473/500000000000000000:ℚ) (22962482983273,22990595814520), powerIntervalFromScaled (1840747120855232123/1000000000000000000:ℚ) (24416117000418,24448218230023)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (38154765886168,38393143419593), powerIntervalFromScaled (48113100089/25697472000:ℚ) (38512509599139,38754804370494)⟩,⟨powerIntervalFromScaled (175820417845050403/100000000000000000:ℚ) (22831125468959,22858884455426), powerIntervalFromScaled (57378252781062311/31250000000000000:ℚ) (24326071151215,24357921526339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34031982748447,34226394090060)⟩,⟨powerIntervalFromScaled (131613114003430403/100000000000000000:ℚ) (14946181766453,14955025173010), powerIntervalFromScaled (43226970654706061/31250000000000000:ℚ) (16074537043014,16085771171627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38391354439953,38632320824067), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38730436265543,38975124967921)⟩,⟨powerIntervalFromScaled (178186303382900403/100000000000000000:ℚ) (23281975924422,23310954007451), powerIntervalFromScaled (29033377324010843/15625000000000000:ℚ) (24754289399868,24787337090347)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (38512509599139,38754804370494), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38872039663623,39118286976214)⟩,⟨powerIntervalFromScaled (177681249366221849/100000000000000000:ℚ) (23185497213264,23214213326287), powerIntervalFromScaled (463847800229469749/250000000000000000:ℚ) (24700809352794,24733706909526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34031982748447,34226394090060), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158)⟩,⟨powerIntervalFromScaled (132875980859301849/100000000000000000:ℚ) (15156454955170,15165734629824), powerIntervalFromScaled (349112117353069749/250000000000000000:ℚ) (16299192103484,16310916441355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38730436265543,38975124967921), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39071113442849,39319556034805)⟩,⟨powerIntervalFromScaled (179860516030261849/100000000000000000:ℚ) (23602699908438,23632553085473), powerIntervalFromScaled (468879526694244749/250000000000000000:ℚ) (25093791759837,25127796492757)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38872039663623,39118286976214), powerIntervalFromScaled (48529880963/25697472000:ℚ) (39233357238067,39483592496877)⟩,⟨powerIntervalFromScaled (17954313289867617/10000000000000000:ℚ) (23541793143617,23571479639355), powerIntervalFromScaled (937345304439063199/500000000000000000:ℚ) (25077596016024,25111554939112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34632083548954,34832754862349)⟩,⟨powerIntervalFromScaled (13413605438083617/10000000000000000:ℚ) (15367187231160,15376908443388), powerIntervalFromScaled (704803422712663199/500000000000000000:ℚ) (16524367764841,16536588031575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39071113442849,39319556034805), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39413386946928,39665615085386)⟩,⟨powerIntervalFromScaled (18153387069093617/10000000000000000:ℚ) (23924643606265,23955381674374), powerIntervalFromScaled (946446433864513199/500000000000000000:ℚ) (25434612475013,25469584786249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (39233357238067,39483592496877), powerIntervalFromScaled (243691357/128487360:ℚ) (39596463476677,39850722188050)⟩,⟨powerIntervalFromScaled (1814060587326792653/1000000000000000000:ℚ) (23900004676803,23930674795558), powerIntervalFromScaled (189400220678676927/100000000000000000:ℚ) (25456422473337,25491456932870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34632083548954,34832754862349), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894)⟩,⟨powerIntervalFromScaled (1353933218415492653/1000000000000000000:ℚ) (15578365660616,15588533621276), powerIntervalFromScaled (142273805017116927/100000000000000000:ℚ) (16750050685707,16762772540291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39413386946928,39665615085386), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39757257749476,40013303176713)⟩,⟨powerIntervalFromScaled (1832063558212892653/1000000000000000000:ℚ) (24247795794847,24279428505995), powerIntervalFromScaled (191026030565306927/100000000000000000:ℚ) (25776740045373,25812690425146)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39596463476677,39850722188050), powerIntervalFromScaled (48946661837/25697472000:ℚ) (39961359529456,40219677300777)⟩,⟨powerIntervalFromScaled (916350086338242851/500000000000000000:ℚ) (24260123336881,24291790303094), powerIntervalFromScaled (1913325889746923361/1000000000000000000:ℚ) (25837280163208,25873404314597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35237798456686,35444837864900)⟩,⟨powerIntervalFromScaled (683238853184842851/500000000000000000:ℚ) (15789977435360,15800597296831), powerIntervalFromScaled (1435841946159223361/1000000000000000000:ℚ) (16976227649359,16989456690290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39757257749476,40013303176713), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40102726818849,40362621362248)⟩,⟨powerIntervalFromScaled (924389799978192851/500000000000000000:ℚ) (24572145354919,24604682416020), powerIntervalFromScaled (1927620295894023361/1000000000000000000:ℚ) (26120163074018,26157101966927)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (39961359529456,40219677300777), powerIntervalFromScaled (24577526137/12848736000:ℚ) (40328046542233,40590459081620)⟩,⟨powerIntervalFromScaled (370269998020442583/200000000000000000:ℚ) (24622140752606,24654817774853), powerIntervalFromScaled (77306462161247029/40000000000000000:ℚ) (26220160627625,26257388611585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35237798456686,35444837864900), powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345)⟩,⟨powerIntervalFromScaled (275798776565042583/200000000000000000:ℚ) (16002009870225,16013086726553), powerIntervalFromScaled (57956735888147029/40000000000000000:ℚ) (17202885561180,17216627326591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40102726818849,40362621362248), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40449795120090,40713570691891)⟩,⟨powerIntervalFromScaled (373097343808302583/200000000000000000:ℚ) (24897681268842,24931132341815), powerIntervalFromScaled (77798908602331029/40000000000000000:ℚ) (26464870265046,26502808070105)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (40328046542233,40590459081620), powerIntervalFromScaled (49363442711/25697472000:ℚ) (40696525656699,40963068772688)⟩,⟨powerIntervalFromScaled (58437810803829749/31250000000000000:ℚ) (24986048654905,25019748925894), powerIntervalFromScaled (1952009097060126617/1000000000000000000:ℚ) (26605055509638,26643401452167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35849134267111,36062650486106)⟩,⟨powerIntervalFromScaled (5435475094200203/3906250000000000:ℚ) (16214450400540,16225989287585), powerIntervalFromScaled (1461967268401926617/1000000000000000000:ℚ) (17430011446203,17444271413995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40449795120090,40713570691891), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40798463614953,41066152212005)⟩,⟨powerIntervalFromScaled (29409137554816437/15625000000000000:ℚ) (25224392618523,25258767320344), powerIntervalFromScaled (1962317440991826617/1000000000000000000:ℚ) (26810850421506,26849797492179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (40696525656699,40963068772688), powerIntervalFromScaled (12392958287/6424368000:ℚ) (41066798010439,41337507611677)⟩,⟨powerIntervalFromScaled (1888679946689557883/1000000000000000000:ℚ) (25351838874464,25386575571037), powerIntervalFromScaled (1971368417382031389/1000000000000000000:ℚ) (26991956550999,27031434563363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35849134267111,36062650486106), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974)⟩,⟨powerIntervalFromScaled (1403940807730757883/1000000000000000000:ℚ) (16427286579674,16439292475252), powerIntervalFromScaled (1474988426111731389/1000000000000000000:ℚ) (17657592446715,17672376034685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40798463614953,41066152212005), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41148733261930,41420366965444)⟩,⟨powerIntervalFromScaled (1898873742514957883/1000000000000000000:ℚ) (25552268583387,25587576486146), powerIntervalFromScaled (1979654352758731389/1000000000000000000:ℚ) (27158092443414,27198059087654)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (41066798010439,41337507611677), powerIntervalFromScaled (9956044717/5139494400:ℚ) (41438864736961,41713776831901)⟩,⟨powerIntervalFromScaled (1907359901170649687/1000000000000000000:ℚ) (25719503339392,25755289622521), powerIntervalFromScaled (995369707326222269/500000000000000000:ℚ) (27380855589873,27421479768588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36466097729457,36686200064682)⟩,⟨powerIntervalFromScaled (1416371312302249687/1000000000000000000:ℚ) (16640506076694,16652983900729), powerIntervalFromScaled (743990868965272269/500000000000000000:ℚ) (17885615819966,17900928385938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41148733261930,41420366965444), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41500605016270,41776215991576)⟩,⟨powerIntervalFromScaled (1915553426319749687/1000000000000000000:ℚ) (25881298438429,25917549069386), powerIntervalFromScaled (998491665309972269/500000000000000000:ℚ) (27506585325825,27547581806112)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (41438864736961,41713776831901), powerIntervalFromScaled (24994307011/12848736000:ℚ) (41812726965731,42091877662325)⟩,⟨powerIntervalFromScaled (481512429582464691/250000000000000000:ℚ) (26089034072948,26125883087737), powerIntervalFromScaled (502530497403572323/250000000000000000:ℚ) (27771744558618,27813528985440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36466097729457,36686200064682), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925)⟩,⟨powerIntervalFromScaled (357193254394864691/250000000000000000:ℚ) (16854096674070,16867051288737), powerIntervalFromScaled (375236768168572323/250000000000000000:ℚ) (18114068935925,18129915777888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41500605016270,41776215991576), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41854079830006,42133700326314)⟩,⟨powerIntervalFromScaled (483055936565189691/250000000000000000:ℚ) (26211471552294,26248674393937), powerIntervalFromScaled (503576064003297323/250000000000000000:ℚ) (27856318156970,27898354690352)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (41812726965731,42091877662325), powerIntervalFromScaled (50197004459/25697472000:ℚ) (42188385822204,42471811327601)⟩,⟨powerIntervalFromScaled (388949861662206087/200000000000000000:ℚ) (26460423191364,26498348067052), powerIntervalFromScaled (2029516044079016579/1000000000000000000:ℚ) (28164615481657,28207574223562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925), powerIntervalFromScaled (296642737/161239040:ℚ) (37088695547396,37315493890383)⟩,⟨powerIntervalFromScaled (288229160882786087/200000000000000000:ℚ) (17068046265480,17081482475360), powerIntervalFromScaled (1513884300357216579/1000000000000000000:ℚ) (18342939275132,18359325631370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41854079830006,42133700326314), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42209158651977,42492821002133)⟩,⟨powerIntervalFromScaled (389776918947706087/200000000000000000:ℚ) (26542777385454,26580941875552), powerIntervalFromScaled (2031617011532216579/1000000000000000000:ℚ) (28207280116434,28250366874563)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (42188385822204,42471811327601), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42565842427854,42853579048101)⟩,⟨powerIntervalFromScaled (981729291110087231/500000000000000000:ℚ) (26833662901724,26872676751684), powerIntervalFromScaled (512230370227091537/250000000000000000:ℚ) (28559460473415,28603607582591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37088695547396,37315493890383), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (726744777369687231/500000000000000000:ℚ) (17282342853657,17296265405882), powerIntervalFromScaled (381698323043091537/250000000000000000:ℚ) (18572214426611,18589145475838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42209158651977,42492821002133), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42565842427854,42853579048101)⟩,⟨powerIntervalFromScaled (982767932598737231/500000000000000000:ℚ) (26875205488400,26914341020064), powerIntervalFromScaled (512230370227091537/250000000000000000:ℚ) (28559460473415,28603607582591)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T2Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T2Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (739617643/2141456000:ℚ) (1006291746996,1017046781540)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (480079020094,486875320584)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1006291746996,1017046781540), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1875953668803,1890544135918)⟩,⟨powerIntervalFromScaled (331100386469994543/1000000000000000000:ℚ) (1980090881451,1984809373778), powerIntervalFromScaled (618468159589180397/1000000000000000000:ℚ) (4946017473262,4951137711576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216), powerIntervalFromScaled (296642737/856582400:ℚ) (1012146731767,1022936867860)⟩,⟨powerIntervalFromScaled (417861113275794543/1000000000000000000:ℚ) (2784631623926,2789868856986), powerIntervalFromScaled (676938717094780397/1000000000000000000:ℚ) (5645924939547,5650670464485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (480079020094,486875320584), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1152576729313,1164163471085)⟩,⟨powerIntervalFromScaled (403738452953294543/1000000000000000000:ℚ) (2647834676814,2653011035501), powerIntervalFromScaled (671089432279380397/1000000000000000000:ℚ) (5574592731055,5579382561776)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1875953668803,1890544135918), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2420592247309,2436541723298)⟩,⟨powerIntervalFromScaled (47351824154661787/100000000000000000:ℚ) (3344494874466,3349882988649), powerIntervalFromScaled (614667030279595433/1000000000000000000:ℚ) (4901543987570,4906683322619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1012146731767,1022936867860), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1412045017502,1424900139821)⟩,⟨powerIntervalFromScaled (57468239989431787/100000000000000000:ℚ) (4441543247391,4446844294673), powerIntervalFromScaled (701047723983195433/1000000000000000000:ℚ) (5942952700378,5947499688453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1152576729313,1164163471085), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1607958783876,1621621768500)⟩,⟨powerIntervalFromScaled (55501023702641787/100000000000000000:ℚ) (4220571123681,4225925378928), powerIntervalFromScaled (687004724228595433/1000000000000000000:ℚ) (5769351997655,5774017742322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2420592247309,2436541723298), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360)⟩,⟨powerIntervalFromScaled (247333760546229061/500000000000000000:ℚ) (3565607878816,3571016201889), powerIntervalFromScaled (316651534855313229/500000000000000000:ℚ) (5120801194595,5125840739244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1412045017502,1424900139821), powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942)⟩,⟨powerIntervalFromScaled (305254950117129061/500000000000000000:ℚ) (4853051523996,4858211005722), powerIntervalFromScaled (367078896345663229/500000000000000000:ℚ) (6358664105215,6362896835981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1607958783876,1621621768500), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686)⟩,⟨powerIntervalFromScaled (292147904779929061/500000000000000000:ℚ) (4550822270648,4556090983159), powerIntervalFromScaled (357283208026963229/500000000000000000:ℚ) (6111607266010,6116031745518)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3378833091353,3395849029083)⟩,⟨powerIntervalFromScaled (534022313546081199/1000000000000000000:ℚ) (3988805386415,3994197158249), powerIntervalFromScaled (604159290314141439/1000000000000000000:ℚ) (4779268595999,4784457363608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942), powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805)⟩,⟨powerIntervalFromScaled (657298344073881199/1000000000000000000:ℚ) (5407554784457,5412443089353), powerIntervalFromScaled (719782754383241439/1000000000000000000:ℚ) (6177083907353,6181458972962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2145544457645,2160887969686), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2445727267709,2461724624547)⟩,⟨powerIntervalFromScaled (627434753999681199/1000000000000000000:ℚ) (5051430914644,5056503551871), powerIntervalFromScaled (693641431618441439/1000000000000000000:ℚ) (5851191879850,5855802581587)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3378833091353,3395849029083), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3736556093913,3753624325770)⟩,⟨powerIntervalFromScaled (531164052836739571/1000000000000000000:ℚ) (3957565032536,3962960372473), powerIntervalFromScaled (150175496601261877/250000000000000000:ℚ) (4739251949631,4744455902322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805), powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814)⟩,⟨powerIntervalFromScaled (661932914032339571/1000000000000000000:ℚ) (5463508713401,5468364864439), powerIntervalFromScaled (180952830041061877/250000000000000000:ℚ) (6227802707275,6232138795294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2445727267709,2461724624547), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2767113457053,2783621453199)⟩,⟨powerIntervalFromScaled (628164340093839571/1000000000000000000:ℚ) (5060039105562,5065107711981), powerIntervalFromScaled (173503142192361877/250000000000000000:ℚ) (5855779314275,5860386880667)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3736556093913,3753624325770), powerIntervalFromScaled (22216378083/34263296000:ℚ) (3922683767597,3939715463802)⟩,⟨powerIntervalFromScaled (135760995390174551/250000000000000000:ℚ) (4087920572861,4093298657611), powerIntervalFromScaled (289608080854823193/500000000000000000:ℚ) (4492975049585,4498261364869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814), powerIntervalFromScaled (10975781269/20557977600:ℚ) (2578118759500,2594348821408)⟩,⟨powerIntervalFromScaled (169395161450024551/250000000000000000:ℚ) (5653770796487,5658511367104), powerIntervalFromScaled (354937473741723193/500000000000000000:ℚ) (6052908448569,6057376351425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2767113457053,2783621453199), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2935819080715,2952524465614)⟩,⟨powerIntervalFromScaled (160440770344874551/250000000000000000:ℚ) (5221335271879,5226324412302), powerIntervalFromScaled (338080212697823193/500000000000000000:ℚ) (5636417051080,5641168558375)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (3922683767597,3939715463802), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4113678998354,4130630712863)⟩,⟨powerIntervalFromScaled (53829340827488957/100000000000000000:ℚ) (4035632849432,4041018600340), powerIntervalFromScaled (114857804481567413/200000000000000000:ℚ) (4437089573184,4442391855142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/20557977600:ℚ) (2578118759500,2594348821408), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580)⟩,⟨powerIntervalFromScaled (67661173460318957/100000000000000000:ℚ) (5641929785348,5646677826901), powerIntervalFromScaled (141749104643507413/200000000000000000:ℚ) (6038804175822,6043282388263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2935819080715,2952524465614), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3109897917014,3126759881298)⟩,⟨powerIntervalFromScaled (63868049143138957/100000000000000000:ℚ) (5184631653019,5189639527821), powerIntervalFromScaled (134595098219207413/200000000000000000:ℚ) (5597561815614,5602337525329)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4113678998354,4130630712863), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4510340511883,4526997068519)⟩,⟨powerIntervalFromScaled (256199837285937971/500000000000000000:ℚ) (3754422914674,3759832484649), powerIntervalFromScaled (29038640189186061/50000000000000000:ℚ) (4510677174999,4515958219119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580), powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541)⟩,⟨powerIntervalFromScaled (329160891584837971/500000000000000000:ℚ) (5419895196865,5424776483150), powerIntervalFromScaled (35952096065921061/50000000000000000:ℚ) (6167771316320,6172153472382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3109897917014,3126759881298), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3474266638340,3491312952496)⟩,⟨powerIntervalFromScaled (307984043087087971/500000000000000000:ℚ) (4916752077895,4921884949081), powerIntervalFromScaled (34057545595886061/50000000000000000:ℚ) (5697470776683,5702183460664)⟩⟩])

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4510340511883,4526997068519), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4926674355372,4942847583741)⟩,⟨powerIntervalFromScaled (496519896626606601/1000000000000000000:ℚ) (3585187266541,3590596388873), powerIntervalFromScaled (564331582791119341/1000000000000000000:ℚ) (4324828999977,4330160216288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876)⟩,⟨powerIntervalFromScaled (650097984813106601/1000000000000000000:ℚ) (5320987324568,5325923696439), powerIntervalFromScaled (710269449590919341/1000000000000000000:ℚ) (6057837459671,6062301748257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3474266638340,3491312952496), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3860397556265,3877446128392)⟩,⟨powerIntervalFromScaled (603060042161506601/1000000000000000000:ℚ) (4766533742407,4771727396098), powerIntervalFromScaled (667938970145419341/1000000000000000000:ℚ) (5536292243565,5541105311339)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4926674355372,4942847583741), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5362809640061,5378302118328)⟩,⟨powerIntervalFromScaled (476329549990731053/1000000000000000000:ℚ) (3373627055587,3379019031675), powerIntervalFromScaled (21743895782431221/40000000000000000:ℚ) (4094025658932,4099402784269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082)⟩,⟨powerIntervalFromScaled (637613867915331053/1000000000000000000:ℚ) (5171950791809,5176965050636), powerIntervalFromScaled (27890406986299221/40000000000000000:ℚ) (5895969938267,5900549810587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3860397556265,3877446128392), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4268461277741,4285317976582)⟩,⟨powerIntervalFromScaled (585627964165331053/1000000000000000000:ℚ) (4566031735837,4571295640207), powerIntervalFromScaled (26009002978859221/40000000000000000:ℚ) (5322511431555,5327446974952)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5362809640061,5378302118328), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206)⟩,⟨powerIntervalFromScaled (50543364984795243/125000000000000000:ℚ) (2653683277442,2658862447671), powerIntervalFromScaled (133737282588220163/250000000000000000:ℚ) (3998952082112,4004342617551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082), powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716)⟩,⟨powerIntervalFromScaled (72648425090920243/125000000000000000:ℚ) (4515395694454,4520675316293), powerIntervalFromScaled (174097729220670163/250000000000000000:ℚ) (5885203919839,5889791250248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4268461277741,4285317976582), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5151036621215,5166880992043)⟩,⟨powerIntervalFromScaled (64813388711832743/125000000000000000:ℚ) (3820168247723,3825574939218), powerIntervalFromScaled (161095991646220163/250000000000000000:ℚ) (5252606066402,5257578946371)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249096004963612769/500000000000000000:ℚ) (3602890507367,3608300217057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (337673294950862769/500000000000000000:ℚ) (5626480389804,5631238124066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5151036621215,5166880992043), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (306293168939362769/500000000000000000:ℚ) (4877253807684,4882403322870)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16685879442258,16725660735963)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5448760735963/10000000000000:ℚ) (4108142718348,4113517573987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15495417078090,15527013717011)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4250113717011/10000000000000:ℚ) (2854720520889,2859985083365)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16685879442258,16725660735963), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20121088374985,20186628979197)⟩,⟨powerIntervalFromScaled (404012599226506601/1000000000000000000:ℚ) (2650469271173,2655646898712), powerIntervalFromScaled (208628248069670163/250000000000000000:ℚ) (7671677882274,7674666965683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16712153148514,16752119673603)⟩,⟨powerIntervalFromScaled (96988885948106601/1000000000000000000:ℚ) (327664856829,329315196652), powerIntervalFromScaled (122765515429820163/250000000000000000:ℚ) (3527596365997,3533002685406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15495417078090,15527013717011), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19019432019665,19076387539927)⟩,⟨powerIntervalFromScaled (284966362809706601/1000000000000000000:ℚ) (1589312235421,1593614338220), powerIntervalFromScaled (180872212087920163/250000000000000000:ℚ) (6223738008892,6228077243072)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20121088374985,20186628979197), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21968144641191,22048706479006)⟩,⟨powerIntervalFromScaled (173436091359849551/250000000000000000:ℚ) (5852464077209,5857073909975), powerIntervalFromScaled (47081567575986061/50000000000000000:ℚ) (9156563169038,9157749052849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16712153148514,16752119673603), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18388169166340,18440339058787)⟩,⟨powerIntervalFromScaled (88212710698074551/250000000000000000:ℚ) (2173544030850,2178425046321), powerIntervalFromScaled (29039730474891061/50000000000000000:ℚ) (4510925306370,4516206275877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19019432019665,19076387539927), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20926838709374,20998838422064)⟩,⟨powerIntervalFromScaled (145894682476849551/250000000000000000:ℚ) (4542641907184,4547913174867), powerIntervalFromScaled (41832227291276061/50000000000000000:ℚ) (7700404426227,7703362386842)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21968144641191,22048706479006), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23902217405198,23999288687437)⟩,⟨powerIntervalFromScaled (815041680573481199/1000000000000000000:ℚ) (7410851426601,7414115792798), powerIntervalFromScaled (270783541071011877/250000000000000000:ℚ) (11239289398767,11241222288128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18388169166340,18440339058787), powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799)⟩,⟨powerIntervalFromScaled (457044133088381199/1000000000000000000:ℚ) (3175405064065,3180763291654), powerIntervalFromScaled (176198797980061877/250000000000000000:ℚ) (5989554614227,5994068445708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20926838709374,20998838422064), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22932053658307,23020747858500)⟩,⟨powerIntervalFromScaled (710911087391781199/1000000000000000000:ℚ) (6065856967803,6070315363380), powerIntervalFromScaled (246320020347586877/250000000000000000:ℚ) (9785076293481,9785388757864)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23902217405198,23999288687437), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25923820541014,26038933219373)⟩,⟨powerIntervalFromScaled (467613173524129061/500000000000000000:ℚ) (9065455540960,9066762878137), powerIntervalFromScaled (611937808189413229/500000000000000000:ℚ) (13438673247259,13444520589542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799), powerIntervalFromScaled (296642737/205579776:ℚ) (21998580684656,22079396318858)⟩,⟨powerIntervalFromScaled (280008711319179061/500000000000000000:ℚ) (4276475369266,4281817735468), powerIntervalFromScaled (413960963163663229/500000000000000000:ℚ) (7583067329051,7586151417056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22932053658307,23020747858500), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25035703427487,25142795600360)⟩,⟨powerIntervalFromScaled (419104986179579061/500000000000000000:ℚ) (7721523078904,7724458058855), powerIntervalFromScaled (567130927238763229/500000000000000000:ℚ) (12023850584785,12027112848615)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25923820541014,26038933219373), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26967602026836,27092323223700)⟩,⟨powerIntervalFromScaled (548519779400662349/500000000000000000:ℚ) (11451008001250,11453291902266), powerIntervalFromScaled (1256114719529895433/1000000000000000000:ℚ) (13959703857504,13966559845341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21998580684656,22079396318858), powerIntervalFromScaled (296642737/201548800:ℚ) (22955408784649,23044302419764)⟩,⟨powerIntervalFromScaled (352257786582762349/500000000000000000:ℚ) (5986073406706,5990589733473), powerIntervalFromScaled (851312639136295433/1000000000000000000:ℚ) (7899004747788,7901743269161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25035703427487,25142795600360), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26124631158139,26241577311521)⟩,⟨powerIntervalFromScaled (504113923724312349/500000000000000000:ℚ) (10120599280920,10120777857100), powerIntervalFromScaled (1171040128311995433/1000000000000000000:ℚ) (12598474771525,12602758882238)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26967602026836,27092323223700), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28033451371312,28168179937478)⟩,⟨powerIntervalFromScaled (115855261656001787/100000000000000000:ℚ) (12402418822445,12406349855194), powerIntervalFromScaled (1323387072777719423/1000000000000000000:ℚ) (15066882806470,15075976110139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22955408784649,23044302419764), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945)⟩,⟨powerIntervalFromScaled (75733329234131787/100000000000000000:ℚ) (6654899328772,6658883599208), powerIntervalFromScaled (909709829424419423/1000000000000000000:ℚ) (8705384366203,8707158420833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26124631158139,26241577311521), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27238392755250,27365637997294)⟩,⟨powerIntervalFromScaled (107425552969031787/100000000000000000:ℚ) (11104762216884,11106475119651), powerIntervalFromScaled (1243132878759319423/1000000000000000000:ℚ) (13749144595532,13755589454134)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28033451371312,28168179937478), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29121428337053,29266568265462)⟩,⟨powerIntervalFromScaled (1219735015787216649/1000000000000000000:ℚ) (13372210953116,13377931752000), powerIntervalFromScaled (1390374160834980397/1000000000000000000:ℚ) (16195574512456,16207072179891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24934592326351,25040780652187)⟩,⟨powerIntervalFromScaled (809795690009616649/1000000000000000000:ℚ) (7341070525129,7344406273857), powerIntervalFromScaled (967795399507480397/1000000000000000000:ℚ) (9531719480808,9532391375327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27238392755250,27365637997294), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28377060662065,28515056323060)⟩,⟨powerIntervalFromScaled (1140229154181016649/1000000000000000000:ℚ) (12116505720674,12119930063250), powerIntervalFromScaled (1315222966594780397/1000000000000000000:ℚ) (14931096123009,14939908397375)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29121428337053,29266568265462), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29673733106563,29824231802238)⟩,⟨powerIntervalFromScaled (652437023461929051/500000000000000000:ℚ) (14759531485124,14767991289310), powerIntervalFromScaled (1400729417008707861/1000000000000000000:ℚ) (16372343448688,16384228395542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24934592326351,25040780652187), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25443085873180,25553839034277)⟩,⟨powerIntervalFromScaled (443095222926829051/500000000000000000:ℚ) (8377627508399,8379807407489), powerIntervalFromScaled (973690140212607861/1000000000000000000:ℚ) (9616899664286,9617451806087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28377060662065,28515056323060), powerIntervalFromScaled (337086078367/205579776000:ℚ) (28955756797770,29099298837920)⟩,⟨powerIntervalFromScaled (615218639712529051/500000000000000000:ℚ) (13544210188833,13550259467181), powerIntervalFromScaled (1328236120576907861/1000000000000000000:ℚ) (15147716845498,15156978304498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29673733106563,29824231802238), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30231591785743,30387552145382)⟩,⟨powerIntervalFromScaled (333951141227005457/250000000000000000:ℚ) (15274156622898,15283682383419), powerIntervalFromScaled (716694921809911727/500000000000000000:ℚ) (16933830687061,16946964315371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25443085873180,25553839034277), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102)⟩,⟨powerIntervalFromScaled (228184960392430457/250000000000000000:ℚ) (8747898917368,8749618986448), powerIntervalFromScaled (500941806445911727/500000000000000000:ℚ) (10027568570175,10027609203962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (28955756797770,29099298837920), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29540706147052,29689909693408)⟩,⟨powerIntervalFromScaled (316001733507180457/250000000000000000:ℚ) (14088205768498,14095314969862), powerIntervalFromScaled (681812799211211727/500000000000000000:ℚ) (15741786174249,15752302752525)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30231591785743,30387552145382), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30795011596299,30956537141102)⟩,⟨powerIntervalFromScaled (341661741222949561/250000000000000000:ℚ) (15792838813707,15803464814495), powerIntervalFromScaled (73298471816101021/50000000000000000:ℚ) (17499861001463,17514281216043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26476564516830,26596741393625)⟩,⟨powerIntervalFromScaled (234798797726024561/250000000000000000:ℚ) (9121876060642,9123108342572), powerIntervalFromScaled (51499493078716021/50000000000000000:ℚ) (10441770181486,10442434594184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29540706147052,29689909693408), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30131917441585,30286898375224)⟩,⟨powerIntervalFromScaled (324389600255674561/250000000000000000:ℚ) (14638631726254,14646844913180), powerIntervalFromScaled (69950277986711021/50000000000000000:ℚ) (16342874308333,16354694495481)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30795011596299,30956537141102), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31363999707179,31531194578957)⟩,⟨powerIntervalFromScaled (698699898003502347/500000000000000000:ℚ) (16315439081998,16327199049507), powerIntervalFromScaled (1498466588534572187/1000000000000000000:ℚ) (18070291108593,18086035237857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26476564516830,26596741393625), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27001564898343,27126601966269)⟩,⟨powerIntervalFromScaled (482777544030052347/500000000000000000:ℚ) (9499409683497,9500126709847), powerIntervalFromScaled (1058007327265772187/1000000000000000000:ℚ) (10859904975194,10861223660494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30131917441585,30286898375224), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30729399344589,30890274295575)⟩,⟨powerIntervalFromScaled (665545190267802347/500000000000000000:ℚ) (15195361550686,15204722421013), powerIntervalFromScaled (1434374560196372187/1000000000000000000:ℚ) (16950852449296,16964024365590)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31363999707179,31531194578957), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31938563235410,32111532192752)⟩,⟨powerIntervalFromScaled (714030821390914107/500000000000000000:ℚ) (16841821603820,16854748708656), powerIntervalFromScaled (1530879733224063229/1000000000000000000:ℚ) (18644980824028,18662085621122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27001564898343,27126601966269), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27532082743540,27662079758002)⟩,⟨powerIntervalFromScaled (495909080949114107/500000000000000000:ℚ) (9880354981380,9880529771877), powerIntervalFromScaled (1085934489749063229/1000000000000000000:ℚ) (11281825546433,11283828488683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30729399344589,30890274295575), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31333160451987,31500046794408)⟩,⟨powerIntervalFromScaled (682300803261414107/500000000000000000:ℚ) (15758272260083,15768824146775), powerIntervalFromScaled (1469731193389663229/1000000000000000000:ℚ) (17565595224461,17580166620255)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31938563235410,32111532192752), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32518709246905,32697557661398)⟩,⟨powerIntervalFromScaled (1458631123602794543/1000000000000000000:ℚ) (17371853550483,17385980409131), powerIntervalFromScaled (97700458822593839/62500000000000000:ℚ) (19223792912526,19242294556580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27532082743540,27662079758002), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394)⟩,⟨powerIntervalFromScaled (1017983074415794543/1000000000000000000:ℚ) (10264177376650,10264571314934), powerIntervalFromScaled (69610616616318839/62500000000000000:ℚ) (11707388488225,11710105162964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31333160451987,31500046794408), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31943209293531,32116225140616)⟩,⟨powerIntervalFromScaled (1398090845260494543/1000000000000000000:ℚ) (16327244194549,16339030065652), powerIntervalFromScaled (94067130567706339/62500000000000000:ℚ) (18186980491256,18202998746537)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32518709246905,32697557661398), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32810877878194,32992705726150)⟩,⟨powerIntervalFromScaled (751478964753763069/500000000000000000:ℚ) (18149582949121,18165513229698), powerIntervalFromScaled (391447657732499853/250000000000000000:ℚ) (19270286708063,19288901681720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394), powerIntervalFromScaled (889928211/548212736:ℚ) (28338221135384,28475846519895)⟩,⟨powerIntervalFromScaled (528949779779363069/500000000000000000:ℚ) (10858286712272,10859602819061), powerIntervalFromScaled (278526177576124853/250000000000000000:ℚ) (11712538061181,11715263513885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31943209293531,32116225140616), powerIntervalFromScaled (9451011543/5482127360:ℚ) (32250594262333,32426719383874)⟩,⟨powerIntervalFromScaled (722703967085063069/500000000000000000:ℚ) (17141944309990,17155547784317), powerIntervalFromScaled (377297999175599853/250000000000000000:ℚ) (18259823434622,18276013372556)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32810877878194,32992705726150), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33104444757257,33289278609764)⟩,⟨powerIntervalFromScaled (303664750480126679/200000000000000000:ℚ) (18421686180499,18438259143075), powerIntervalFromScaled (395433812595793549/250000000000000000:ℚ) (19558041547684,19577361596775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (28338221135384,28475846519895), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28609700747788,28749919495648)⟩,⟨powerIntervalFromScaled (214211615623926679/200000000000000000:ℚ) (11056440819471,11058075289307), powerIntervalFromScaled (281949834742893549/250000000000000000:ℚ) (11923760414545,11926848776870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/5482127360:ℚ) (32250594262333,32426719383874), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32559554333901,32738818533209)⟩,⟨powerIntervalFromScaled (292459078162906679/200000000000000000:ℚ) (17435734816063,17450007898731), powerIntervalFromScaled (381672310681918549/250000000000000000:ℚ) (18570362815864,18587289449390)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33104444757257,33289278609764), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33399410753309,33587277257039)⟩,⟨powerIntervalFromScaled (766832951867352563/500000000000000000:ℚ) (18694645174126,18711868797881), powerIntervalFromScaled (399414368488308821/250000000000000000:ℚ) (19846735447555,19866769150625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28609700747788,28749919495648), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28882565305574,29025402836005)⟩,⟨powerIntervalFromScaled (542095751393902563/500000000000000000:ℚ) (11255344094791,11257303396836), powerIntervalFromScaled (285367507962458821/250000000000000000:ℚ) (12135801259954,12139259487318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32559554333901,32738818533209), powerIntervalFromScaled (715126540087/411159552000:ℚ) (32870090556330,33052523727765)⟩,⟨powerIntervalFromScaled (739588430699552563/500000000000000000:ℚ) (17730995352233,17745948751830), powerIntervalFromScaled (386045530256458821/250000000000000000:ℚ) (18882476182961,18900150966196)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33399410753309,33587277257039), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33695776732513,33886702609499)⟩,⟨powerIntervalFromScaled (96811513828532539/62500000000000000:ℚ) (18968444281992,18986326477012), powerIntervalFromScaled (403389281210062749/250000000000000000:ℚ) (20136352329860,20157108194773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28882565305574,29025402836005), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605)⟩,⟨powerIntervalFromScaled (68581229780188789/62500000000000000:ℚ) (11454980360071,11457270902418), powerIntervalFromScaled (288779154412712749/250000000000000000:ℚ) (12348644051837,12352479036975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (32870090556330,33052523727765), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33182203973779,33367836102461)⟩,⟨powerIntervalFromScaled (93503262597413789/62500000000000000:ℚ) (18027712031904,18043356411109), powerIntervalFromScaled (390417618534112749/250000000000000000:ℚ) (19196149398361,19214583739392)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33695776732513,33886702609499), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33993543558008,34187555605419)⟩,⟨powerIntervalFromScaled (156427854453809113/100000000000000000:ℚ) (19243068012264,19261616619667), powerIntervalFromScaled (325886805646388707/200000000000000000:ℚ) (20426876271894,20448362735934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29432452923828,29580604593409)⟩,⟨powerIntervalFromScaled (111038244391019113/100000000000000000:ℚ) (11655333642306,11657961772079), powerIntervalFromScaled (233747785406188707/200000000000000000:ℚ) (12562272446395,12566491019431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33182203973779,33367836102461), powerIntervalFromScaled (721427214449/411159552000:ℚ) (33495895626502,33684756788025)⟩,⟨powerIntervalFromScaled (151292126866469113/100000000000000000:ℚ) (18325871135345,18342217110952), powerIntervalFromScaled (315830829298508707/200000000000000000:ℚ) (19511368489271,19530573750154)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33993543558008,34187555605419), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34292712089928,34489837179843)⟩,⟨powerIntervalFromScaled (394887178735025863/250000000000000000:ℚ) (19518501025848,19537723817912), powerIntervalFromScaled (822644005631487537/500000000000000000:ℚ) (20718291502680,20740516932649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29432452923828,29580604593409), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29709477809015,29860324992723)⟩,⟨powerIntervalFromScaled (280859912880525863/250000000000000000:ℚ) (11856388167939,11859360171389), powerIntervalFromScaled (591168396275487537/500000000000000000:ℚ) (12776670296094,12781279224618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (33495895626502,33684756788025), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33811166550886,34003286911025)⟩,⟨powerIntervalFromScaled (382445980447375863/250000000000000000:ℚ) (18625459105309,18642517248252), powerIntervalFromScaled (798316492190587537/500000000000000000:ℚ) (19828119643385,19848107140148)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34292712089928,34489837179843), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34593283185428,34793548264619)⟩,⟨powerIntervalFromScaled (1594794575575704043/1000000000000000000:ℚ) (19794728133056,19814632813348), powerIntervalFromScaled (1661118902976610457/1000000000000000000:ℚ) (21010582399719,21033555092046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29709477809015,29860324992723), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29987891289082,30141459721233)⟩,⟨powerIntervalFromScaled (1136471147484404043/1000000000000000000:ℚ) (12058128357400,12061450460009), powerIntervalFromScaled (1195910048638010457/1000000000000000000:ℚ) (12991821644399,12996827633549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33811166550886,34003286911025), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34128017779477,34323427593905)⟩,⟨powerIntervalFromScaled (1546640021671504043/1000000000000000000:ℚ) (18926462542828,18944243378210), powerIntervalFromScaled (1614106835905210457/1000000000000000000:ℚ) (20146389204786,20167170207431)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34593283185428,34793548264619), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34895257698704,35098689788412)⟩,⟨powerIntervalFromScaled (805007985637999/500000000000000:ℚ) (20071734290395,20092328493904), powerIntervalFromScaled (1676926534285645897/1000000000000000000:ℚ) (21303733485823,21327461666671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29987891289082,30141459721233), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031)⟩,⟨powerIntervalFromScaled (574738390820699/500000000000000:ℚ) (12260538819887,12264217186473), powerIntervalFromScaled (1209458531547545897/1000000000000000000:ℚ) (13207710720717,13213120413266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34128017779477,34323427593905), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34446450341010,34645179955016)⟩,⟨powerIntervalFromScaled (781744715340449/500000000000000:ℚ) (19228868203152,19247382210274), powerIntervalFromScaled (1631575550946045897/1000000000000000000:ℚ) (20466163669991,20487749402503)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34895257698704,35098689788412), powerIntervalFromScaled (123043081471/68526592000:ℚ) (35198636481016,35405262676734)⟩,⟨powerIntervalFromScaled (203151593569495373/125000000000000000:ℚ) (20349504597461,20370795890733), powerIntervalFromScaled (846355368967969913/500000000000000000:ℚ) (21597729426083,21622221251456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30548887646291,30707976090643)⟩,⟨powerIntervalFromScaled (145307050685295373/125000000000000000:ℚ) (12463604348347,12467645083173), powerIntervalFromScaled (611491039663419913/500000000000000000:ℚ) (13424321935556,13430141912000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34446450341010,34645179955016), powerIntervalFromScaled (734028563173/411159552000:ℚ) (34766465260444,34968545108652)⟩,⟨powerIntervalFromScaled (197541501598320373/125000000000000000:ℚ) (19532662991847,19551920604241), powerIntervalFromScaled (824519490563869913/500000000000000000:ℚ) (20787429684151,20809831324507)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (35198636481016,35405262676734), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35503420380710,35713267851966)⟩,⟨powerIntervalFromScaled (1640384755581678061/1000000000000000000:ℚ) (20628024293944,20650020175214), powerIntervalFromScaled (21355891855885441/12500000000000000:ℚ) (21892555024927,21917818580782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30548887646291,30707976090643), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30831472321376,30993359685061)⟩,⟨powerIntervalFromScaled (1175409872109178061/1000000000000000000:ℚ) (12667309914672,12671719061562), powerIntervalFromScaled (15456006647254191/12500000000000000:ℚ) (13641639875886,13647876654538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (34766465260444,34968545108652), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35088063558988,35293524165078)⟩,⟨powerIntervalFromScaled (1597167633524478061/1000000000000000000:ℚ) (19837833961050,19857845566515), powerIntervalFromScaled (20831212247275441/12500000000000000:ℚ) (21110174037394,21133402717569)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35503420380710,35713267851966), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35809610243240,36022706233383)⟩,⟨powerIntervalFromScaled (1655531842138580233/1000000000000000000:ℚ) (20907278756729,20929986656060), powerIntervalFromScaled (431052050548970571/250000000000000000:ℚ) (22188195223270,22214238525631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30831472321376,30993359685061), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31115449187281,31280161515767)⟩,⟨powerIntervalFromScaled (1188337036205180233/1000000000000000000:ℚ) (12871640665103,12876424207553), powerIntervalFromScaled (312488432608570571/250000000000000000:ℚ) (13859649300669,13866309337754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35088063558988,35293524165078), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35411246254134,35620118230563)⟩,⟨powerIntervalFromScaled (1613996159966380233/1000000000000000000:ℚ) (20144368305848,20165144246482), powerIntervalFromScaled (420987350478470571/250000000000000000:ℚ) (21434383661283,21458450467271)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35809610243240,36022706233383), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36117206911187,36333578737170)⟩,⟨powerIntervalFromScaled (1670653859599946507/1000000000000000000:ℚ) (21187253497086,21210680776504), powerIntervalFromScaled (1739921137144690079/1000000000000000000:ℚ) (22484635095757,22511466090830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31115449187281,31280161515767), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760)⟩,⟨powerIntervalFromScaled (1201237754004046507/1000000000000000000:ℚ) (13076581915794,13081745777094), powerIntervalFromScaled (1263401518503690079/1000000000000000000:ℚ) (14078335136578,14085424826331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35411246254134,35620118230563), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35736014359684,35948328407413)⟩,⟨powerIntervalFromScaled (1630817460689346507/1000000000000000000:ℚ) (20452253360792,20473803933034), powerIntervalFromScaled (1701396104168990079/1000000000000000000:ℚ) (21760045625430,21784961597254)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36117206911187,36333578737170), powerIntervalFromScaled (375062099153/205579776000:ℚ) (36426211224284,36645886276455)⟩,⟨powerIntervalFromScaled (67430026435888743/40000000000000000:ℚ) (21467934157965,21492088111603), powerIntervalFromScaled (70224399721877217/40000000000000000:ℚ) (22781859848119,22809486412406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31687583051595,31858023754588)⟩,⟨powerIntervalFromScaled (48564475330424743/40000000000000000:ℚ) (13282119148574,13287669191928), powerIntervalFromScaled (51072949634409217/40000000000000000:ℚ) (14297682473887,14305208148658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35736014359684,35948328407413), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36062368885778,36278155794001)⟩,⟨powerIntervalFromScaled (65905256229876743/40000000000000000:ℚ) (20761476596549,20783812051215), powerIntervalFromScaled (68753477792061217/40000000000000000:ℚ) (22087147134209,22112923265940)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (219/256:ℚ) (7137743923516,7148895051191)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (36426211224284,36645886276455), powerIntervalFromScaled (250535803997/137053184000:ℚ) (36581241509406,36802578468928)⟩,⟨powerIntervalFromScaled (1708757376400642121/1000000000000000000:ℚ) (21897917278584,21923194925077), powerIntervalFromScaled (109723092628490191/62500000000000000:ℚ) (22781090779641,22808715277976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31687583051595,31858023754588), powerIntervalFromScaled (5636212003/3289276416:ℚ) (31831488024947,32003377220298)⟩,⟨powerIntervalFromScaled (1234894559131742121/1000000000000000000:ℚ) (13616049343135,13622236773959), powerIntervalFromScaled (79728084824552691/62500000000000000:ℚ) (14278447768340,14285935011680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36062368885778,36278155794001), powerIntervalFromScaled (59856406439/32892764160:ℚ) (36226141371204,36443676283120)⟩,⟨powerIntervalFromScaled (1672373142550042121/1000000000000000000:ℚ) (21219159492486,21242669100546), powerIntervalFromScaled (107479953967190191/62500000000000000:ℚ) (22102983807702,22128801766514)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7137743923516,7148895051191), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (36581241509406,36802578468928), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36736624019434,36959629761321)⟩,⟨powerIntervalFromScaled (1716325129002563649/1000000000000000000:ℚ) (22039943102925,22065594661043), powerIntervalFromScaled (440839182905281049/250000000000000000:ℚ) (22929076313871,22957099050372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3289276416:ℚ) (31831488024947,32003377220298), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31975741822013,32149086088370)⟩,⟨powerIntervalFromScaled (1241349780556663649/1000000000000000000:ℚ) (13720302788862,13726691700843), powerIntervalFromScaled (320575591081506049/250000000000000000:ℚ) (14387522589088,14395228271277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/32892764160:ℚ) (36226141371204,36443676283120), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36390310838926,36609601484796)⟩,⟨powerIntervalFromScaled (1680815115182363649/1000000000000000000:ℚ) (21376043610983,21399959062895), powerIntervalFromScaled (432088475992156049/250000000000000000:ℚ) (22266286982605,22292537224570)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (221/256:ℚ) (7279289404673,7289998903626)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36736624019434,36959629761321), powerIntervalFromScaled (44386696433/24185856000:ℚ) (36892358858543,37117040266923)⟩,⟨powerIntervalFromScaled (861943257790199803/500000000000000000:ℚ) (22182139307342,22208166578731), powerIntervalFromScaled (1771137851722943287/1000000000000000000:ℚ) (23077247877920,23105670765469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31975741822013,32149086088370), powerIntervalFromScaled (47166195183/27410636800:ℚ) (32120344552849,32295150478413)⟩,⟨powerIntervalFromScaled (623899147919149803/500000000000000000:ℚ) (13824698829113,13831290668478), powerIntervalFromScaled (1288948872871943287/1000000000000000000:ℚ) (14496752796740,14504678451154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36390310838926,36609601484796), powerIntervalFromScaled (500903611779/274106368000:ℚ) (36554877414193,36775931535234)⟩,⟨powerIntervalFromScaled (844627598764799803/500000000000000000:ℚ) (21533257699097,21557581552972), powerIntervalFromScaled (1737026978554043287/1000000000000000000:ℚ) (22429940472839,22456625698511)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7279289404673,7289998903626), powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600)⟩ ![
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (36892358858543,37117040266923), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37048446130732,37274810098835)⟩,⟨powerIntervalFromScaled (4328603795625599/2500000000000000:ℚ) (22324504140390,22350908918228), powerIntervalFromScaled (1778912823007930463/1000000000000000000:ℚ) (23225603674173,23254428617017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47166195183/27410636800:ℚ) (32120344552849,32295150478413), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32265296327316,32441570509825)⟩,⟨powerIntervalFromScaled (3135600219202099/2500000000000000:ℚ) (13929235704780,13936031910255), powerIntervalFromScaled (1295588864106930463/1000000000000000000:ℚ) (14606136589753,14614283742108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (500903611779/274106368000:ℚ) (36554877414193,36775931535234), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36719841222034,36942666570396)⟩,⟨powerIntervalFromScaled (4244233434538099/2500000000000000:ℚ) (21690800236316,21715535044556), powerIntervalFromScaled (1745698470164030463/1000000000000000000:ℚ) (22593942730329,22621065634546)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600), powerIntervalFromScaled (223/256:ℚ) (7422328628449,7432578934404)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37048446130732,37274810098835), powerIntervalFromScaled (757540266731/411159552000:ℚ) (37204885939828,37432939369974)⟩,⟨powerIntervalFromScaled (434747529804848831/250000000000000000:ℚ) (22467035858262,22493819927270), powerIntervalFromScaled (1786681626221257311/1000000000000000000:ℚ) (23374141912635,23403370806394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32265296327316,32441570509825), powerIntervalFromScaled (142091871023/82231910400:ℚ) (32410597255078,32588346301794)⟩,⟨powerIntervalFromScaled (315168784719448831/250000000000000000:ℚ) (14033911666184,14040913669002), powerIntervalFromScaled (1302222319403257311/1000000000000000000:ℚ) (14715672175950,14724042344309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36719841222034,36942666570396), powerIntervalFromScaled (1509011509699/822319104000:ℚ) (36885202387253,37109806726009)⟩,⟨powerIntervalFromScaled (426532407087398831/250000000000000000:ℚ) (21848669709909,21873818019210), powerIntervalFromScaled (1754368361824757311/1000000000000000000:ℚ) (22758292214729,22785855486618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7422328628449,7432578934404), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (37204885939828,37432939369974), powerIntervalFromScaled (23719483763/12848736000:ℚ) (37361678389484,37591428193069)⟩,⟨powerIntervalFromScaled (349306460157157127/200000000000000000:ℚ) (22609732724720,22636897861168), powerIntervalFromScaled (1794444242205334719/1000000000000000000:ℚ) (23522860810855,23552495542530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142091871023/82231910400:ℚ) (32410597255078,32588346301794), powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299)⟩,⟨powerIntervalFromScaled (253420686462157127/200000000000000000:ℚ) (14138724972955,14145934196867), powerIntervalFromScaled (1308849220228334719/1000000000000000000:ℚ) (14825357772418,14833952467197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1509011509699/822319104000:ℚ) (36885202387253,37109806726009), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37050961034433,37277352137557)⟩,⟨powerIntervalFromScaled (342912789105657127/200000000000000000:ℚ) (22006864614830,22032428966183), powerIntervalFromScaled (1763036636654134719/1000000000000000000:ℚ) (22922987393329,22950993716302)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (225/256:ℚ) (7566863749576,7576637139745)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (37361678389484,37591428193069), powerIntervalFromScaled (253502231367/137053184000:ℚ) (37518823583182,37750276680663)⟩,⟨powerIntervalFromScaled (350813609067299219/200000000000000000:ℚ) (22752593011012,22780140982728), powerIntervalFromScaled (1802200651898772417/1000000000000000000:ℚ) (23671758593848,23701801041828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299), powerIntervalFromScaled (142685156497/82231910400:ℚ) (32702247008171,32882965643109)⟩,⟨powerIntervalFromScaled (254704990189699219/200000000000000000:ℚ) (14243673893922,14251091755205), powerIntervalFromScaled (1315469548143372417/1000000000000000000:ℚ) (14935191605385,14944012329362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37050961034433,37277352137557), powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37217117287937,37445302940290)⟩,⟨powerIntervalFromScaled (344599261966279219/200000000000000000:ℚ) (22165383453621,22191366382317), powerIntervalFromScaled (1771703277861472417/1000000000000000000:ℚ) (23088026740967,23116478792731)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7566863749576,7576637139745), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (37518823583182,37750276680663), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37676321624229,37909484945117)⟩,⟨powerIntervalFromScaled (1761597335347853433/1000000000000000000:ℚ) (22895614995816,22923547562199), powerIntervalFromScaled (226243854541970507/125000000000000000:ℚ) (23820833494034,23851285528104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142685156497/82231910400:ℚ) (32702247008171,32882965643109), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32848596051860,33030809429788)⟩,⟨powerIntervalFromScaled (1279939677846753433/1000000000000000000:ℚ) (14348756707024,14356384614485), powerIntervalFromScaled (165260410600358007/125000000000000000:ℚ) (15045171910131,15054220158452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37217117287937,37445302940290), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37383671271907,37613659269221)⟩,⟨powerIntervalFromScaled (1731426705823353433/1000000000000000000:ℚ) (22324224736348,22350628771980), powerIntervalFromScaled (222546033593270507/125000000000000000:ℚ) (23253408739947,23282309192495)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (227/256:ℚ) (7712896906617,7722175500708)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37676321624229,37909484945117), powerIntervalFromScaled (763473121471/411159552000:ℚ) (37834172615766,38069053098606)⟩,⟨powerIntervalFromScaled (442280038345889887/250000000000000000:ℚ) (23038796965153,23067115877178), powerIntervalFromScaled (454423694161309033/250000000000000000:ℚ) (23970083751167,24000947232515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32848596051860,33030809429788), powerIntervalFromScaled (47759480657/27410636800:ℚ) (32995294685562,33179009451690)⟩,⟨powerIntervalFromScaled (321586899036664887/250000000000000000:ℚ) (14453971699183,14461811054172), powerIntervalFromScaled (332172602988409033/250000000000000000:ℚ) (15155296930876,15164574191061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37383671271907,37613659269221), powerIntervalFromScaled (507204286141/274106368000:ℚ) (37550623110265,37782421259125)⟩,⟨powerIntervalFromScaled (434963779537839887/250000000000000000:ℚ) (22483386980494,22510214646960), powerIntervalFromScaled (447257898174284033/250000000000000000:ℚ) (23419131879951,23448483399574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7712896906617,7722175500708), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (37834172615766,38069053098606), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37992376660758,38228981253122)⟩,⟨powerIntervalFromScaled (355327296418982979/200000000000000000:ℚ) (23182137212338,23210844212565), powerIntervalFromScaled (1825432454049907527/1000000000000000000:ℚ) (24119507612266,24150784393494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47759480657/27410636800:ℚ) (32995294685562,33179009451690), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33142343017974,33327565826966)⟩,⟨powerIntervalFromScaled (258549737814902979/200000000000000000:ℚ) (14559317166213,14567369362630), powerIntervalFromScaled (1335290911434307527/1000000000000000000:ℚ) (15265564920687,15275072672639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (37550623110265,37782421259125), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37717972926716,37951589044545)⟩,⟨powerIntervalFromScaled (349656306308962979/200000000000000000:ℚ) (22642868710884,22670122526391), powerIntervalFromScaled (1797693233192207527/1000000000000000000:ℚ) (23585194657968,23614999905249)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (229/256:ℚ) (7860430222225,7869195983442)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37992376660758,38228981253122), powerIntervalFromScaled (766439548841/411159552000:ℚ) (38150933862005,38389269520475)⟩,⟨powerIntervalFromScaled (892073152109514551/500000000000000000:ℚ) (23325634037888,23354730860475), powerIntervalFromScaled (1833163849865261819/1000000000000000000:ℚ) (24269103331545,24300795256672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33142343017974,33327565826966), powerIntervalFromScaled (28774345489/16446382080:ℚ) (33289741157603,33476478673559)⟩,⟨powerIntervalFromScaled (649571469970314551/500000000000000000:ℚ) (14664791412719,14673057837022), powerIntervalFromScaled (1341884765173661819/1000000000000000000:ℚ) (15375974141365,15385713857377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37717972926716,37951589044545), powerIntervalFromScaled (305582706557/164463820800:ℚ) (37885720844748,38121162759790)⟩,⟨powerIntervalFromScaled (878352965407414551/500000000000000000:ℚ) (22802668459607,22830350936672), powerIntervalFromScaled (1806353173796761819/1000000000000000000:ℚ) (23751595578201,23781857208022)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7860430222225,7869195983442), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (38150933862005,38389269520475), powerIntervalFromScaled (383961381263/205579776000:ℚ) (38309844322134,38549918012294)⟩,⟨powerIntervalFromScaled (447912400644811089/250000000000000000:ℚ) (23469285749486,23498774120195), powerIntervalFromScaled (73635557819972359/40000000000000000:ℚ) (24418869170356,24450978074830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28774345489/16446382080:ℚ) (33289741157603,33476478673559), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33437489212765,33625748109209)⟩,⟨powerIntervalFromScaled (326382583034761089/250000000000000000:ℚ) (14770392752000,14778874783212), powerIntervalFromScaled (53938878207632359/40000000000000000:ℚ) (15486522863366,15496496008129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (37885720844748,38121162759790), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38053866987631,38291142538935)⟩,⟨powerIntervalFromScaled (441282075213386089/250000000000000000:ℚ) (22962784765940,22990898411395), powerIntervalFromScaled (72600455926536359/40000000000000000:ℚ) (23918333151995,23949053813534)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (231/256:ℚ) (8009465803398,8017700539424)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (38309844322134,38549918012294), powerIntervalFromScaled (256468658737/137053184000:ℚ) (38469108143606,38710926840024)⟩,⟨powerIntervalFromScaled (56223323752596717/31250000000000000:ℚ) (23613090661884,23642972298090), powerIntervalFromScaled (1848607722450932123/1000000000000000000:ℚ) (24568803397114,24601331107819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33437489212765,33625748109209), powerIntervalFromScaled (144465012919/82231910400:ℚ) (33585587291586,33775374251452)⟩,⟨powerIntervalFromScaled (1281162938619331/976562500000000:ℚ) (14876119505943,14884818515666), powerIntervalFromScaled (1355052463593732123/1000000000000000000:ℚ) (15597209365692,15607417396302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38053866987631,38291142538935), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38222411478420,38461528515823)⟩,⟨powerIntervalFromScaled (27711697291137421/15625000000000000:ℚ) (23123216176253,23151763491245), powerIntervalFromScaled (1823667890030832123/1000000000000000000:ℚ) (24085405897754,24116588234494)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8009465803398,8017700539424), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (38469108143606,38710926840024), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38628725428711,38872296114932)⟩,⟨powerIntervalFromScaled (903318279861334473/500000000000000000:ℚ) (23757047096866,23787323707568), powerIntervalFromScaled (928160081154905469/500000000000000000:ℚ) (24718904287241,24751852622504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144465012919/82231910400:ℚ) (33585587291586,33775374251452), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621)⟩,⟨powerIntervalFromScaled (659142237260334473/500000000000000000:ℚ) (14981970004941,14990887357357), powerIntervalFromScaled (680813136289355469/500000000000000000:ℚ) (15708031935803,15718476301767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38222411478420,38461528515823), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38391354439953,38632320824067)⟩,⟨powerIntervalFromScaled (890983446602034473/500000000000000000:ℚ) (23283961243947,23312944723946), powerIntervalFromScaled (916161316611655469/500000000000000000:ℚ) (24252812340873,24284458990595)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (233/256:ℚ) (8160005741736,8167691105698)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38628725428711,38872296114932), powerIntervalFromScaled (772372403581/411159552000:ℚ) (38788696279575,39034025948103)⟩,⟨powerIntervalFromScaled (907060092286321119/500000000000000000:ℚ) (23901153383154,23931826668985), powerIntervalFromScaled (14562705052772609/7812500000000000:ℚ) (24869170123093,24902540892691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621), powerIntervalFromScaled (48352766131/27410636800:ℚ) (33882833951772,34075697124847)⟩,⟨powerIntervalFromScaled (662325595951071119/500000000000000000:ℚ) (15087942587787,15097079639672), powerIntervalFromScaled (10689010659603859/7812500000000000:ℚ) (15818988869521,15829671012765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38391354439953,38632320824067), powerIntervalFromScaled (513504960503/274106368000:ℚ) (38560695994857,38803519597049)⟩,⟨powerIntervalFromScaled (895191542848421119/500000000000000000:ℚ) (23445018529360,23474440664160), powerIntervalFromScaled (28765243932023343/15625000000000000:ℚ) (24420551013649,24452664608440)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8160005741736,8167691105698), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (38788696279575,39034025948103), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38949020798154,39196116450443)⟩,⟨powerIntervalFromScaled (182159721779120403/100000000000000000:ℚ) (24045407856386,24076479509617), powerIntervalFromScaled (233965744694309127/125000000000000000:ℚ) (25019599193913,25053394199085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48352766131/27410636800:ℚ) (33882833951772,34075697124847), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34031982748447,34226394090060)⟩,⟨powerIntervalFromScaled (133101098501090403/100000000000000000:ℚ) (15194035601591,15203393702324), powerIntervalFromScaled (171844215189521627/125000000000000000:ℚ) (15930078470948,15940999825828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (38560695994857,38803519597049), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38730436265543,38975124967921)⟩,⟨powerIntervalFromScaled (179879718931940403/100000000000000000:ℚ) (23606386599722,23636249873441), powerIntervalFromScaled (231203351162784127/125000000000000000:ℚ) (24588620455221,24621203621474)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (235/256:ℚ) (8312052113681,8319169605103)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38949020798154,39196116450443), powerIntervalFromScaled (775338830951/411159552000:ℚ) (39109699086240,39358567732681)⟩,⟨powerIntervalFromScaled (1829067642617539793/1000000000000000000:ℚ) (24189808859011,24221280563566), powerIntervalFromScaled (469854819141144749/250000000000000000:ℚ) (25170189795754,25204410829205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34031982748447,34226394090060), powerIntervalFromScaled (145651583867/82231910400:ℚ) (34181481999407,34377448229987)⟩,⟨powerIntervalFromScaled (1337363837646839793/1000000000000000000:ℚ) (15300247401684,15309827893252), powerIntervalFromScaled (345326831573794749/250000000000000000:ℚ) (16041299052359,16052461045664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38730436265543,38975124967921), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (38900575374212,39147137069608)⟩,⟨powerIntervalFromScaled (1807209189356439793/1000000000000000000:ℚ) (23768064029048,23798370920135), powerIntervalFromScaled (464569052564319749/250000000000000000:ℚ) (24757019211485,24790074569902)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8312052113681,8319169605103), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (39109699086240,39358567732681), powerIntervalFromScaled (194205511159/102789888000:ℚ) (39270731245458,39521379905366)⟩,⟨powerIntervalFromScaled (183653144237231849/100000000000000000:ℚ) (24334354740256,24366228171721), powerIntervalFromScaled (1887106185728907311/1000000000000000000:ℚ) (25320940231435,25355589077346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (145651583867/82231910400:ℚ) (34181481999407,34377448229987), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158)⟩,⟨powerIntervalFromScaled (134370973368901849/100000000000000000:ℚ) (15406576351534,15416380568543), powerIntervalFromScaled (1387854161308107311/1000000000000000000:ℚ) (16152648934140,16164052985103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (38900575374212,39147137069608), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39071113442849,39319556034805)⟩,⟨powerIntervalFromScaled (181561907116951849/100000000000000000:ℚ) (23930049398084,23960802379322), powerIntervalFromScaled (1866923798672807311/1000000000000000000:ℚ) (24925745835032,24959276000625)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (237/256:ℚ) (8465606980755,8472137946502)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (39270731245458,39521379905366), powerIntervalFromScaled (259435086107/137053184000:ℚ) (39432117377268,39684553078870)⟩,⟨powerIntervalFromScaled (921994300228357981/500000000000000000:ℚ) (24479043856064,24511320681690), powerIntervalFromScaled (947393333538713199/500000000000000000:ℚ) (25471848810465,25506927244501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158), powerIntervalFromScaled (8602639373/4837171200:ℚ) (34481532292749,34680628499901)⟩,⟨powerIntervalFromScaled (675024328547407981/500000000000000000:ℚ) (15513020822655,15523050092340), powerIntervalFromScaled (697197104590263199/500000000000000000:ℚ) (16264126444678,16275773964982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39071113442849,39319556034805), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39242050593233,39492381995983)⟩,⟨powerIntervalFromScaled (912013410097907981/500000000000000000:ℚ) (24092341294230,24123542832738), powerIntervalFromScaled (937784779394363199/500000000000000000:ℚ) (25094798885072,25128806467165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8465606980755,8472137946502), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (39432117377268,39684553078870), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39593857582967,39848087363389)⟩,⟨powerIntervalFromScaled (18514391003512617/10000000000000000:ℚ) (24623874569017,24656556447739), powerIntervalFromScaled (380492140545227881/200000000000000000:ℚ) (25622913848997,25658423638315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (34481532292749,34680628499901), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34632083548954,34832754862349)⟩,⟨powerIntervalFromScaled (13563805918993617/10000000000000000:ℚ) (15619579194525,15629834836755), powerIntervalFromScaled (280185490524427881/200000000000000000:ℚ) (16375729920297,16387622314083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39242050593233,39492381995983), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39413386946928,39665615085386)⟩,⟨powerIntervalFromScaled (18324324219477617/10000000000000000:ℚ) (24254938311474,24286590868710), powerIntervalFromScaled (376842694985167881/200000000000000000:ℚ) (25264176927366,25298664529599)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (239/256:ℚ) (8620672389796,8626598024996)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39593857582967,39848087363389), powerIntervalFromScaled (781271685691/411159552000:ℚ) (39755951963685,40011982868940)⟩,⟨powerIntervalFromScaled (464720731403981519/250000000000000000:ℚ) (24768845248301,24801933830740), powerIntervalFromScaled (191012827487576927/100000000000000000:ℚ) (25774133669760,25810076573019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34632083548954,34832754862349), powerIntervalFromScaled (9789210321/5482127360:ℚ) (34782985687090,34985238864435)⟩,⟨powerIntervalFromScaled (340676380553656519/250000000000000000:ℚ) (15726249854497,15736733181788), powerIntervalFromScaled (140745387442526927/100000000000000000:ℚ) (16487457705158,16499596369035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39413386946928,39665615085386), powerIntervalFromScaled (103961126973/54821273600:ℚ) (39585122625293,39839255435031)⟩,⟨powerIntervalFromScaled (460208965503006519/250000000000000000:ℚ) (24417839050315,24449945082080), powerIntervalFromScaled (189285553148486927/100000000000000000:ℚ) (25433878534152,25468848754480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8620672389796,8626598024996), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (39755951963685,40011982868940), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39918400620391,40176239705368)⟩,⟨powerIntervalFromScaled (1866320059888592653/1000000000000000000:ℚ) (24913954269632,24947451198105), powerIntervalFromScaled (479447341452973719/250000000000000000:ℚ) (25925506602018,25961884369383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (34782985687090,34985238864435), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894)⟩,⟨powerIntervalFromScaled (1369023432229092653/1000000000000000000:ℚ) (15833031197722,15843743515245), powerIntervalFromScaled (353493364366123719/250000000000000000:ℚ) (16599308151188,16611694474238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (39585122625293,39839255435031), powerIntervalFromScaled (97660452611/51394944000:ℚ) (39757257749476,40013303176713)⟩,⟨powerIntervalFromScaled (1849237126049392653/1000000000000000000:ℚ) (24581042117704,24613604074147), powerIntervalFromScaled (475373928236598719/250000000000000000:ℚ) (25603902284091,25639357714788)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (241/256:ℚ) (8777250373182,8782551722141)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39918400620391,40176239705368), powerIntervalFromScaled (784238113061/411159552000:ℚ) (40081203653892,40340857982340)⟩,⟨powerIntervalFromScaled (1873750486884981571/1000000000000000000:ℚ) (25059200015203,25093106923738), powerIntervalFromScaled (1925443957903223361/1000000000000000000:ℚ) (26077030981495,26113845354650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894), powerIntervalFromScaled (147431440289/82231910400:ℚ) (35085843034778,35291280250267)⟩,⟨powerIntervalFromScaled (1375334306206781571/1000000000000000000:ℚ) (15939921627065,15950864232654), powerIntervalFromScaled (1420486184695923361/1000000000000000000:ℚ) (16711279617996,16723914981785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (39757257749476,40013303176713), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39929792440417,40187758442002)⟩,⟨powerIntervalFromScaled (1857636199793481571/1000000000000000000:ℚ) (24744546126970,24777566452588), powerIntervalFromScaled (1910134003869423361/1000000000000000000:ℚ) (25774246762185,25810189989847)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8777250373182,8782551722141), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (40081203653892,40340857982340), powerIntervalFromScaled (392860663373/205579776000:ℚ) (40244361164829,40505837809351)⟩,⟨powerIntervalFromScaled (940587095198992851/500000000000000000:ℚ) (25204580873640,25238899387978), powerIntervalFromScaled (966546016800869521/500000000000000000:ℚ) (26228705150336,26265957862489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (35085843034778,35291280250267), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35237798456686,35444837864900)⟩,⟨powerIntervalFromScaled (690819064243292851/500000000000000000:ℚ) (16046919553022,16058093737182), powerIntervalFromScaled (713496019578319521/500000000000000000:ℚ) (16823370472801,16836256251382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39929792440417,40187758442002), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40102726818849,40362621362248)⟩,⟨powerIntervalFromScaled (933016534525242851/500000000000000000:ℚ) (24908349697755,24941830831399), powerIntervalFromScaled (959385194445719521/500000000000000000:ℚ) (25944910559726,25981344165272)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (243/256:ℚ) (8935342949056,8940000906158)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (40244361164829,40505837809351), powerIntervalFromScaled (262401513477/137053184000:ℚ) (40407873253686,40671179295720)⟩,⟨powerIntervalFromScaled (944295577148184249/500000000000000000:ℚ) (25350095239924,25384826977534), powerIntervalFromScaled (77629343017647029/40000000000000000:ℚ) (26380527457038,26418220232930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35237798456686,35444837864900), powerIntervalFromScaled (148024725763/82231910400:ℚ) (35390105185238,35598753580940)⟩,⟨powerIntervalFromScaled (693967441741034249/500000000000000000:ℚ) (16154023393649,16165430439568), powerIntervalFromScaled (57339640158527029/40000000000000000:ℚ) (16935579090335,16948716650262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40102726818849,40362621362248), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40276061005299,40537892068576)⟩,⟨powerIntervalFromScaled (937213859849184249/500000000000000000:ℚ) (25072451455952,25106395830828), powerIntervalFromScaled (77096194109071029/40000000000000000:ℚ) (26115892274217,26152818832892)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8935342949056,8940000906158), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (40407873253686,40671179295720), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40571740020782,40836882550595)⟩,⟨powerIntervalFromScaled (379200272505042583/200000000000000000:ℚ) (25495741515365,25530888085451), powerIntervalFromScaled (60886517688668873/31250000000000000:ℚ) (26532496256416,26570630812330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (35390105185238,35598753580940), powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345)⟩,⟨powerIntervalFromScaled (278844911136082583/200000000000000000:ℚ) (16261231574482,16272872758037), powerIntervalFromScaled (44999470697262623/31250000000000000:ℚ) (17047903852800,17061294553132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40276061005299,40537892068576), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40449795120090,40713570691891)⟩,⟨powerIntervalFromScaled (376564027537302583/200000000000000000:ℚ) (25236850033640,25271260077316), powerIntervalFromScaled (60501168130218873/31250000000000000:ℚ) (26287190509325,26324612590701)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40571740020782,40836882550595), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40900537990174,41169374801584)⟩,⟨powerIntervalFromScaled (29599676462147687/15625000000000000:ℚ) (25463837480145,25498893075265), powerIntervalFromScaled (1972639699949726617/1000000000000000000:ℚ) (27017425253025,27056978075124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35849134267111,36062650486106)⟩,⟨powerIntervalFromScaled (5435475094200203/3906250000000000:ℚ) (16214450400540,16225989287585), powerIntervalFromScaled (1461967268401926617/1000000000000000000:ℚ) (17430011446203,17444271413995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40449795120090,40713570691891), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40798463614953,41066152212005)⟩,⟨powerIntervalFromScaled (29409137554816437/15625000000000000:ℚ) (25224392618523,25258767320344), powerIntervalFromScaled (1962317440991826617/1000000000000000000:ℚ) (26810850421506,26849797492179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40900537990174,41169374801584), powerIntervalFromScaled (99327576107/51394944000:ℚ) (41230755872368,41503315432053)⟩,⟨powerIntervalFromScaled (1909081180037057883/1000000000000000000:ℚ) (25753466273067,25789349904681), powerIntervalFromScaled (1987949199419631389/1000000000000000000:ℚ) (27324729773117,27365188031144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35849134267111,36062650486106), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974)⟩,⟨powerIntervalFromScaled (1403940807730757883/1000000000000000000:ℚ) (16427286579674,16439292475252), powerIntervalFromScaled (1474988426111731389/1000000000000000000:ℚ) (17657592446715,17672376034685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40798463614953,41066152212005), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41148733261930,41420366965444)⟩,⟨powerIntervalFromScaled (1898873742514957883/1000000000000000000:ℚ) (25552268583387,25587576486146), powerIntervalFromScaled (1979654352758731389/1000000000000000000:ℚ) (27158092443414,27198059087654)⟩⟩])

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (41230755872368,41503315432053), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41562394464187,41838705308999)⟩,⟨powerIntervalFromScaled (1923755687363549687/1000000000000000000:ℚ) (26043587270381,26080305166030), powerIntervalFromScaled (1001616131181122269/500000000000000000:ℚ) (27632598410777,27673968882935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36466097729457,36686200064682)⟩,⟨powerIntervalFromScaled (1416371312302249687/1000000000000000000:ℚ) (16640506076694,16652983900729), powerIntervalFromScaled (743990868965272269/500000000000000000:ℚ) (17885615819966,17900928385938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41148733261930,41420366965444), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41500605016270,41776215991576)⟩,⟨powerIntervalFromScaled (1915553426319749687/1000000000000000000:ℚ) (25881298438429,25917549069386), powerIntervalFromScaled (998491665309972269/500000000000000000:ℚ) (27506585325825,27547581806112)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41562394464187,41838705308999), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41895454559929,42175545296710)⟩,⟨powerIntervalFromScaled (484600672763114691/250000000000000000:ℚ) (26334188011190,26371746333026), powerIntervalFromScaled (504622188263197323/250000000000000000:ℚ) (27941018263152,27983307660118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36466097729457,36686200064682), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925)⟩,⟨powerIntervalFromScaled (357193254394864691/250000000000000000:ℚ) (16854096674070,16867051288737), powerIntervalFromScaled (375236768168572323/250000000000000000:ℚ) (18114068935925,18129915777888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41500605016270,41776215991576), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41854079830006,42133700326314)⟩,⟨powerIntervalFromScaled (483055936565189691/250000000000000000:ℚ) (26211471552294,26248674393937), powerIntervalFromScaled (503576064003297323/250000000000000000:ℚ) (27856318156970,27898354690352)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41895454559929,42175545296710), powerIntervalFromScaled (401759945483/205579776000:ℚ) (42229936951385,42513836256773)⟩,⟨powerIntervalFromScaled (390604413546166087/200000000000000000:ℚ) (26625256129496,26663660974438), powerIntervalFromScaled (2033718536996216579/1000000000000000000:ℚ) (28249976522243,28293191487299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925), powerIntervalFromScaled (296642737/161239040:ℚ) (37088695547396,37315493890383)⟩,⟨powerIntervalFromScaled (288229160882786087/200000000000000000:ℚ) (17068046265480,17081482475360), powerIntervalFromScaled (1513884300357216579/1000000000000000000:ℚ) (18342939275132,18359325631370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41854079830006,42133700326314), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42209158651977,42492821002133)⟩,⟨powerIntervalFromScaled (389776918947706087/200000000000000000:ℚ) (26542777385454,26580941875552), powerIntervalFromScaled (2031617011532216579/1000000000000000000:ℚ) (28207280116434,28250366874563)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (42229936951385,42513836256773), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42565842427854,42853579048101)⟩,⟨powerIntervalFromScaled (983806847569137231/500000000000000000:ℚ) (26916779352662,26956036752547), powerIntervalFromScaled (512230370227091537/250000000000000000:ℚ) (28559460473415,28603607582591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37088695547396,37315493890383), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (726744777369687231/500000000000000000:ℚ) (17282342853657,17296265405882), powerIntervalFromScaled (381698323043091537/250000000000000000:ℚ) (18572214426611,18589145475838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42209158651977,42492821002133), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42565842427854,42853579048101)⟩,⟨powerIntervalFromScaled (982767932598737231/500000000000000000:ℚ) (26875205488400,26914341020064), powerIntervalFromScaled (512230370227091537/250000000000000000:ℚ) (28559460473415,28603607582591)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T2Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T2Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T2Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T2Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T2Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T2Pack4Fast.wy smallRowParametersB5T2Pack4Fast.wz smallRowParametersB5T2Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T3Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(5552116273129/8000000000000:ℚ),(3848644273129/8000000000000:ℚ),(107219/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (559686231/4282912000:ℚ) (123311567627,125846680398)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132843300531299853/250000000000000000:ℚ) (3959848357021,3965243448410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20742336927,21344188104), powerIntervalFromScaled (2414697937/12848736000:ℚ) (270299470694,274855967927)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (131008619281349853/250000000000000000:ℚ) (3879980685135,3885383312537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (232871063/1606092000:ℚ) (154349572374,157359142223)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132843300531299853/250000000000000000:ℚ) (3959848357021,3965243448410)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (123311567627,125846680398), powerIntervalFromScaled (6508454567/25697472000:ℚ) (514930893418,522051170052)⟩,⟨powerIntervalFromScaled (467949683056594543/1000000000000000000:ℚ) (3287028099804,3292407499158), powerIntervalFromScaled (706766177526080397/1000000000000000000:ℚ) (6014111277624,6018607422889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/12848736000:ℚ) (270299470694,274855967927), powerIntervalFromScaled (1595946611/5139494400:ℚ) (799708288437,809115680128)⟩,⟨powerIntervalFromScaled (439243232048994543/1000000000000000000:ℚ) (2995859170080,3001171150390), powerIntervalFromScaled (692067387219380397/1000000000000000000:ℚ) (5831748621712,5836372553523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (154349572374,157359142223), powerIntervalFromScaled (882523/3212184:ℚ) (613874134886,621856357874)⟩,⟨powerIntervalFromScaled (457969164274394543/1000000000000000000:ℚ) (3184825559792,3190185794261), powerIntervalFromScaled (703662377051380397/1000000000000000000:ℚ) (5975455227610,5979979146978)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (514930893418,522051170052), powerIntervalFromScaled (1077816421/3426329600:ℚ) (822367277101,831933599034)⟩,⟨powerIntervalFromScaled (63397905397301787/100000000000000000:ℚ) (5128811383774,5133847017958), powerIntervalFromScaled (750769307818095433/1000000000000000000:ℚ) (6570562656516,6574619672559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/5139494400:ℚ) (799708288437,809115680128), powerIntervalFromScaled (19109803291/51394944000:ℚ) (1180117824415,1191851127810)⟩,⟨powerIntervalFromScaled (59798730109541787/100000000000000000:ℚ) (4707905722583,4713121223677), powerIntervalFromScaled (722291568316195433/1000000000000000000:ℚ) (6208653885567,6213004761073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (613874134886,621856357874), powerIntervalFromScaled (1090913437/3212184000:ℚ) (970371724796,980907905249)⟩,⟨powerIntervalFromScaled (61908162335151787/100000000000000000:ℚ) (4953206986046,4958324081910), powerIntervalFromScaled (740874983671295433/1000000000000000000:ℚ) (6444083771439,6448246897269)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (822367277101,831933599034), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1208008488140,1219887164904)⟩,⟨powerIntervalFromScaled (339197945019029061/500000000000000000:ℚ) (5663739955268,5668474207723), powerIntervalFromScaled (396562783365713229/500000000000000000:ℚ) (7120725626256,7124280339912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/51394944000:ℚ) (1180117824415,1191851127810), powerIntervalFromScaled (927505853/2141456000:ℚ) (1640862566348,1654649957005)⟩,⟨powerIntervalFromScaled (317459805413979061/500000000000000000:ℚ) (5139963280507,5144993439890), powerIntervalFromScaled (378675256000013229/500000000000000000:ℚ) (6655121022482,6659105099616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (970371724796,980907905249), powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457)⟩,⟨powerIntervalFromScaled (328771095541379061/500000000000000000:ℚ) (5410494229746,5415380866582), powerIntervalFromScaled (389162560980963229/500000000000000000:ℚ) (6926889826889,6930628894305)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1208008488140,1219887164904), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1430877808115,1443815818332)⟩,⟨powerIntervalFromScaled (729225634621181199/1000000000000000000:ℚ) (6296174801743,6300457386397), powerIntervalFromScaled (787395028568941439/1000000000000000000:ℚ) (7045473546841,7049100763220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1640862566348,1654649957005), powerIntervalFromScaled (381364945/822319104:ℚ) (1901992689376,1916663354269)⟩,⟨powerIntervalFromScaled (681940881027481199/1000000000000000000:ℚ) (5707154403869,5711860841590), powerIntervalFromScaled (744109620748141439/1000000000000000000:ℚ) (6485346153141,6489475058993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457), powerIntervalFromScaled (561399637/1284873600:ℚ) (1672204233932,1686107272127)⟩,⟨powerIntervalFromScaled (704996489241681199/1000000000000000000:ℚ) (5992061130510,5996573163513), powerIntervalFromScaled (766640527148941439/1000000000000000000:ℚ) (6775065979927,6778943892684)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1430877808115,1443815818332), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1674124557465,1688034592187)⟩,⟨powerIntervalFromScaled (737723026195039571/1000000000000000000:ℚ) (6403956607632,6408152639863), powerIntervalFromScaled (198874378682211877/250000000000000000:ℚ) (7151947671147,7155471960012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381364945/822319104:ℚ) (1901992689376,1916663354269), powerIntervalFromScaled (25410477653/51394944000:ℚ) (2183934717425,2199372182874)⟩,⟨powerIntervalFromScaled (686589267126339571/1000000000000000000:ℚ) (5764241013833,5768910139668), powerIntervalFromScaled (187096506650686877/250000000000000000:ℚ) (6540025927219,6544108892157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1672204233932,1686107272127), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1951946113853,1966766015698)⟩,⟨powerIntervalFromScaled (709849883843939571/1000000000000000000:ℚ) (6052595340024,6057063472273), powerIntervalFromScaled (192841218036786877/250000000000000000:ℚ) (6836323120637,6840145607734)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1674124557465,1688034592187), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1937987282889,1952766086655)⟩,⟨powerIntervalFromScaled (185434729818849551/250000000000000000:ℚ) (6455096310133,6459250340830), powerIntervalFromScaled (159828988684207413/200000000000000000:ℚ) (7200043439714,7203520469648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25410477653/51394944000:ℚ) (2183934717425,2199372182874), powerIntervalFromScaled (1058260637/2015488000:ℚ) (2486902961284,2502976172074)⟩,⟨powerIntervalFromScaled (171679477683374551/250000000000000000:ℚ) (5765823443247,5770491522937), powerIntervalFromScaled (149632785485007413/200000000000000000:ℚ) (6537182495077,6541267865609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1951946113853,1966766015698), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2255045436932,2270648700578)⟩,⟨powerIntervalFromScaled (177487664470774551/250000000000000000:ℚ) (6053854295065,6058321504823), powerIntervalFromScaled (154272557556447413/200000000000000000:ℚ) (6836296055620,6840118567384)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1937987282889,1952766086655), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2222690853061,2238219990644)⟩,⟨powerIntervalFromScaled (370638691179687971/500000000000000000:ℚ) (6449212382262,6453371275865), powerIntervalFromScaled (39917098766511061/50000000000000000:ℚ) (7189446549622,7192934032695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1058260637/2015488000:ℚ) (2486902961284,2502976172074), powerIntervalFromScaled (14280407417/25697472000:ℚ) (2811100835759,2827664778669)⟩,⟨powerIntervalFromScaled (341166451778437971/500000000000000000:ℚ) (5711961846020,5716665173814), powerIntervalFromScaled (37172520374536061/50000000000000000:ℚ) (6476930171693,6481066088517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2255045436932,2270648700578), powerIntervalFromScaled (429021187/803046000:ℚ) (2581753441237,2597989439562)⟩,⟨powerIntervalFromScaled (352650218733787971/500000000000000000:ℚ) (5995846467305,6000355781329), powerIntervalFromScaled (38331807996296061/50000000000000000:ℚ) (6775009434350,6778887397894)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2222690853061,2238219990644), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2528448068549,2544594609230)⟩,⟨powerIntervalFromScaled (736345194077706601/1000000000000000000:ℚ) (6386440617094,6390650897735), powerIntervalFromScaled (793096548673319341/1000000000000000000:ℚ) (7120343928992,7123899013356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/25697472000:ℚ) (2811100835759,2827664778669), powerIntervalFromScaled (60271966849/102789888000:ℚ) (3156722004871,3173618272233)⟩,⟨powerIntervalFromScaled (673442827777406601/1000000000000000000:ℚ) (5603257838649,5608030025100), powerIntervalFromScaled (734255550403519341/1000000000000000000:ℚ) (6359904651700,6364136383601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2581753441237,2597989439562), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2932308057124,2949009801110)⟩,⟨powerIntervalFromScaled (695903674889706601/1000000000000000000:ℚ) (5879172014153,5883763510485), powerIntervalFromScaled (757190289855719341/1000000000000000000:ℚ) (6653058340384,6657044215614)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2528448068549,2544594609230), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2855460996574,2872078129195)⟩,⟨powerIntervalFromScaled (726951948904031053/1000000000000000000:ℚ) (6267433781590,6271738990544), powerIntervalFromScaled (31336800929723221/40000000000000000:ℚ) (6993424030610,6997100705161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/102789888000:ℚ) (3156722004871,3173618272233), powerIntervalFromScaled (2114076801/3426329600:ℚ) (3523951351173,3541008653119)⟩,⟨powerIntervalFromScaled (660058896511631053/1000000000000000000:ℚ) (5440861372096,5445730639290), powerIntervalFromScaled (28823705184435221/40000000000000000:ℚ) (6187269489959,6191636776826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2932308057124,2949009801110), powerIntervalFromScaled (384895037/642436800:ℚ) (3306935361051,3323920186797)⟩,⟨powerIntervalFromScaled (681767743143831053/1000000000000000000:ℚ) (5705031592280,5709739401351), powerIntervalFromScaled (29721360975423221/40000000000000000:ℚ) (6471616119336,6475756454786)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2855460996574,2872078129195), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3574015139525,3591080232161)⟩,⟨powerIntervalFromScaled (84510898210357743/125000000000000000:ℚ) (5635522590598,5640274659476), powerIntervalFromScaled (196420998675395163/250000000000000000:ℚ) (7023053908326,7026702497622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2114076801/3426329600:ℚ) (3523951351173,3541008653119), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4323935052193,4340751326313)⟩,⟨powerIntervalFromScaled (75140009533457743/125000000000000000:ℚ) (4744085460968,4749287605767), powerIntervalFromScaled (179708739810420163/250000000000000000:ℚ) (6165170510992,6169554643576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3306935361051,3323920186797), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240)⟩,⟨powerIntervalFromScaled (77571856471870243/125000000000000000:ℚ) (4970720784297,4975830160977), powerIntervalFromScaled (185134139563470163/250000000000000000:ℚ) (6439771509112,6443938188863)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3574015139525,3591080232161), powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001)⟩,⟨powerIntervalFromScaled (84015577936703061/250000000000000000:ℚ) (2023717815637,2028475295334), powerIntervalFromScaled (385144243023862769/500000000000000000:ℚ) (6822351013596,6826186213916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4323935052193,4340751326313), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (347648247390462769/500000000000000000:ℚ) (5871658060326,5876254733440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (357381989085562769/500000000000000000:ℚ) (6114083071519,6118505701257)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12549962062604,12563227230478)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (112903050065721939/250000000000000000:ℚ) (3120265555240,3125611208284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (5005348887/4282912000:ℚ) (13981207686349,14003017742945)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12549962062604,12563227230478), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19265460630053,19324308078707)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (187070225557420163/250000000000000000:ℚ) (6538680019993,6542764123819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (13981207686349,14003017742945), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21056072770349,21129122142503)⟩,⟨powerIntervalFromScaled (16347985089281199/1000000000000000000:ℚ) (24127780013,24342453036), powerIntervalFromScaled (232190577152320163/250000000000000000:ℚ) (8973801963487,8975230125729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314)⟩,⟨powerIntervalFromScaled (53423058728781199/1000000000000000000:ℚ) (136764908741,137630371517), powerIntervalFromScaled (255563736922595163/250000000000000000:ℚ) (10327252285629,10327741772526)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19265460630053,19324308078707), powerIntervalFromScaled (24291105191/17131648000:ℚ) (21185732493461,21259838720037)⟩,⟨powerIntervalFromScaled (235775334766879061/500000000000000000:ℚ) (3324153684090,3329538880788), powerIntervalFromScaled (372983083222613229/500000000000000000:ℚ) (6509066759403,6513175818459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21056072770349,21129122142503), powerIntervalFromScaled (75815872549/51394944000:ℚ) (23067760927227,23157615519590)⟩,⟨powerIntervalFromScaled (325305941781679061/500000000000000000:ℚ) (5327151044263,5332084061713), powerIntervalFromScaled (467871923200263229/500000000000000000:ℚ) (9072805936013,9074103524216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24164125214926,24263489983832)⟩,⟨powerIntervalFromScaled (371670295539379061/500000000000000000:ℚ) (6475528515064,6479665597985), powerIntervalFromScaled (523165646412363229/500000000000000000:ℚ) (10685019809227,10686061903464)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (24291105191/17131648000:ℚ) (21185732493461,21259838720037), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23203896576726,23294918987084)⟩,⟨powerIntervalFromScaled (58036566322251787/100000000000000000:ℚ) (4506045040920,4511327474227), powerIntervalFromScaled (876374295868295433/1000000000000000000:ℚ) (8242019651576,8244362002889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75815872549/51394944000:ℚ) (23067760927227,23157615519590), powerIntervalFromScaled (2632206991/1713164800:ℚ) (25177924443613,25286291192787)⟩,⟨powerIntervalFromScaled (76856850659911787/100000000000000000:ℚ) (6800043542608,6803898953370), powerIntervalFromScaled (1075511516438595433/1000000000000000000:ℚ) (11123761514763,11125505341240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24164125214926,24263489983832), powerIntervalFromScaled (252516587/160609200:ℚ) (26455556876097,26575540285078)⟩,⟨powerIntervalFromScaled (87820493536901787/100000000000000000:ℚ) (8267256189845,8269568555349), powerIntervalFromScaled (1204436425667695433/1000000000000000000:ℚ) (13127554393625,13132813585302)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23203896576726,23294918987084), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25320576464382,25430225439720)⟩,⟨powerIntervalFromScaled (172205227981080457/250000000000000000:ℚ) (5791711747064,5796362621543), powerIntervalFromScaled (1006739878260780397/1000000000000000000:ℚ) (10098755572057,10098901645545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2632206991/1713164800:ℚ) (25177924443613,25286291192787), powerIntervalFromScaled (82116546911/51394944000:ℚ) (27387166676437,27515804030067)⟩,⟨powerIntervalFromScaled (221555924653255457/250000000000000000:ℚ) (8378088080425,8380267422250), powerIntervalFromScaled (1215297737295480397/1000000000000000000:ℚ) (13301102434630,13306688383230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26455556876097,26575540285078), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28858356713282,29000961413825)⟩,⟨powerIntervalFromScaled (253496735465355457/250000000000000000:ℚ) (10205284643206,10205589883954), powerIntervalFromScaled (1363813475671280397/1000000000000000000:ℚ) (15744959248520,15755482620622)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25320576464382,25430225439720), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26416048754163,26535668529111)⟩,⟨powerIntervalFromScaled (424978141407652347/500000000000000000:ℚ) (7880572929040,7883332127727), powerIntervalFromScaled (51194128756146021/50000000000000000:ℚ) (10351316621902,10351842712350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82116546911/51394944000:ℚ) (27387166676437,27515804030067), powerIntervalFromScaled (55794477001/34263296000:ℚ) (28529125315527,28668573082923)⟩,⟨powerIntervalFromScaled (528307652010402347/500000000000000000:ℚ) (10839007931621,10840293347295), powerIntervalFromScaled (61858651525206021/50000000000000000:ℚ) (13652818488345,13659076845641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28858356713282,29000961413825), powerIntervalFromScaled (10725834791/6424368000:ℚ) (30101732366876,30256416999398)⟩,⟨powerIntervalFromScaled (601867153852652347/500000000000000000:ℚ) (13116360407962,13121598639236), powerIntervalFromScaled (69797871107581021/50000000000000000:ℚ) (16290807887960,16302513848583)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26416048754163,26535668529111), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27536374138809,27666411471553)⟩,⟨powerIntervalFromScaled (906379675478094543/1000000000000000000:ℚ) (8658734398732,8660567339382), powerIntervalFromScaled (1086367661104163229/1000000000000000000:ℚ) (11288409835826,11290423642914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55794477001/34263296000:ℚ) (28529125315527,28668573082923), powerIntervalFromScaled (21316721023/12848736000:ℚ) (29696070848279,29846787298993)⟩,⟨powerIntervalFromScaled (1117687331614494543/1000000000000000000:ℚ) (11767680022923,11770499679605), powerIntervalFromScaled (1304405243848163229/1000000000000000000:ℚ) (14751774523543,14760218460719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (30101732366876,30256416999398), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31373202397905,31540489365017)⟩,⟨powerIntervalFromScaled (1274948036749394543/1000000000000000000:ℚ) (14266965062631,14274429381446), powerIntervalFromScaled (1473775450450563229/1000000000000000000:ℚ) (17636352882531,17651087418395)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27536374138809,27666411471553), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28681624747558,28822532595456)⟩,⟨powerIntervalFromScaled (60167534987907539/62500000000000000:ℚ) (9458004254164,9458778881687), powerIntervalFromScaled (287193329465149853/250000000000000000:ℚ) (12249563355827,12253222277346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21316721023/12848736000:ℚ) (29696070848279,29846787298993), powerIntervalFromScaled (34736821073/20557977600:ℚ) (30888073262400,31050522708055)⟩,⟨powerIntervalFromScaled (73665639422095039/62500000000000000:ℚ) (12718430803075,12722933166021), powerIntervalFromScaled (342893082280124853/250000000000000000:ℚ) (15876175738903,15886980880657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31373202397905,31540489365017), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32672848018691,32853266756380)⟩,⟨powerIntervalFromScaled (84147711607257539/62500000000000000:ℚ) (15451108782426,15461007021602), powerIntervalFromScaled (387961683488249853/250000000000000000:ℚ) (19019748273169,19037754521341)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28681624747558,28822532595456), powerIntervalFromScaled (85474664297/51394944000:ℚ) (29851871545821,30004108980123)⟩,⟨powerIntervalFromScaled (509425063744499/500000000000000:ℚ) (10276969664085,10277382934606), powerIntervalFromScaled (242217873140468707/200000000000000000:ℚ) (13233773168255,13239231950199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34736821073/20557977600:ℚ) (30888073262400,31050522708055), powerIntervalFromScaled (29472407091/17131648000:ℚ) (32105201455003,32279854168971)⟩,⟨powerIntervalFromScaled (619747489486599/500000000000000:ℚ) (13690321518172,13696652368013), powerIntervalFromScaled (287732776917428707/200000000000000000:ℚ) (17025060590718,17038399721719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32672848018691,32853266756380), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34000749136281,34194836017420)⟩,⟨powerIntervalFromScaled (708986227301149/500000000000000:ℚ) (16668033545478,16680572592160), powerIntervalFromScaled (326032413886408707/200000000000000000:ℚ) (20440229903073,20461750095576)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (29851871545821,30004108980123), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31047184375297,31211216498583)⟩,⟨powerIntervalFromScaled (1074879989858046507/1000000000000000000:ℚ) (11114207134342,11115935403897), powerIntervalFromScaled (636653060060419913/500000000000000000:ℚ) (14240093431475,14247504155997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29472407091/17131648000:ℚ) (32105201455003,32279854168971), powerIntervalFromScaled (179984779727/102789888000:ℚ) (33347523268935,33534855408489)⟩,⟨powerIntervalFromScaled (1300212980776246507/1000000000000000000:ℚ) (14682465435823,14690767867359), powerIntervalFromScaled (752835005555719913/500000000000000000:ℚ) (18197516237269,18213559297537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34000749136281,34194836017420), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35356984397258,35565282638176)⟩,⟨powerIntervalFromScaled (1489767748904046507/1000000000000000000:ℚ) (17917031348823,17932417131218), powerIntervalFromScaled (854356367040069913/500000000000000000:ℚ) (21897080327889,21922355774960)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31047184375297,31211216498583), powerIntervalFromScaled (351349668731/205579776000:ℚ) (31654262079402,31824367823499)⟩,⟨powerIntervalFromScaled (1162919415591663649/1000000000000000000:ℚ) (12470867595478,12474921382333), powerIntervalFromScaled (50938325910053217/40000000000000000:ℚ) (14242580844322,14249996526741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179984779727/102789888000:ℚ) (33347523268935,33534855408489), powerIntervalFromScaled (24207993109/13705318400:ℚ) (33978152705037,34172004934371)⟩,⟨powerIntervalFromScaled (1392953304955463649/1000000000000000000:ℚ) (16239544869900,16251138606365), powerIntervalFromScaled (60328874353541217/40000000000000000:ℚ) (18242654069700,18258803502686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35356984397258,35565282638176), powerIntervalFromScaled (4665436703/2569747200:ℚ) (36045751574418,36261361315098)⟩,⟨powerIntervalFromScaled (1593899417787763649/1000000000000000000:ℚ) (19778475591692,19798339993055), powerIntervalFromScaled (68686299876449217/40000000000000000:ℚ) (22055582078994,22081274892578)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (31654262079402,31824367823499), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32267631991992,32443929858184)⟩,⟨powerIntervalFromScaled (238293982948637127/200000000000000000:ℚ) (12921315449807,12926190737113), powerIntervalFromScaled (1303826810849043287/1000000000000000000:ℚ) (14742205369710,14750629741293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24207993109/13705318400:ℚ) (33978152705037,34172004934371), powerIntervalFromScaled (45783779227/25697472000:ℚ) (34615105527269,34815599058075)⟩,⟨powerIntervalFromScaled (284771795461337127/200000000000000000:ℚ) (16769360632622,16782125613390), powerIntervalFromScaled (1540993730838143287/1000000000000000000:ℚ) (18825465332390,18843002886134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (36045751574418,36261361315098), powerIntervalFromScaled (367743343/200761500:ℚ) (36741631230233,36964690800189)⟩,⟨powerIntervalFromScaled (326123772848957127/200000000000000000:ℚ) (20448609780291,20470151145176), powerIntervalFromScaled (1755902905049543287/1000000000000000000:ℚ) (22787420790603,22815062294407)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32267631991992,32443929858184), powerIntervalFromScaled (119216781031/68526592000:ℚ) (32887302543846,33069911765240)⟩,⟨powerIntervalFromScaled (243996483943502979/200000000000000000:ℚ) (13376179194149,13381907534866), powerIntervalFromScaled (1334164160356472417/1000000000000000000:ℚ) (15246723508550,15256191793084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45783779227/25697472000:ℚ) (34615105527269,34815599058075), powerIntervalFromScaled (369420570997/205579776000:ℚ) (35258389934555,35465646693144)⟩,⟨powerIntervalFromScaled (290945954649042979/200000000000000000:ℚ) (17303920695167,17317892435966), powerIntervalFromScaled (1573737653146872417/1000000000000000000:ℚ) (19413539046267,19432504239389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36741631230233,36964690800189), powerIntervalFromScaled (23743964389/12848736000:ℚ) (37444632859587,37675281418755)⟩,⟨powerIntervalFromScaled (333476468708322979/200000000000000000:ℚ) (21126583552819,21149854478220), powerIntervalFromScaled (1794701125707972417/1000000000000000000:ℚ) (23527787374607,23557435574141)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (32887302543846,33069911765240), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33513282102297,33702322639124)⟩,⟨powerIntervalFromScaled (624227999873334473/500000000000000000:ℚ) (13835360567598,13841973197070), powerIntervalFromScaled (1364469161730161819/1000000000000000000:ℚ) (15756034769671,15766581862814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (369420570997/205579776000:ℚ) (35258389934555,35465646693144), powerIntervalFromScaled (62095151363/34263296000:ℚ) (35908014066090,36122156688951)⟩,⟨powerIntervalFromScaled (742782369408784473/500000000000000000:ℚ) (17843129145064,17858342821940), powerIntervalFromScaled (1606452566712861819/1000000000000000000:ℚ) (20006776606709,20027208608478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (37444632859587,37675281418755), powerIntervalFromScaled (11976177413/6424368000:ℚ) (38154765886168,38393143419593)⟩,⟨powerIntervalFromScaled (852094515660384473/500000000000000000:ℚ) (21812322817706,21837375775465), powerIntervalFromScaled (1833551239777061819/1000000000000000000:ℚ) (24276606683671,24308319467306)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33513282102297,33702322639124), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34145578972264,34341171507248)⟩,⟨powerIntervalFromScaled (127688974397801849/100000000000000000:ℚ) (14298763752661,14306291588988), powerIntervalFromScaled (43585650083418561/31250000000000000:ℚ) (16270041024389,16281701493820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62095151363/34263296000:ℚ) (35908014066090,36122156688951), powerIntervalFromScaled (22101249727/12092928000:ℚ) (36563986002286,36785137831700)⟩,⟨powerIntervalFromScaled (151636294035731849/100000000000000000:ℚ) (18386892176251,18403382626199), powerIntervalFromScaled (51223044847331061/31250000000000000:ℚ) (20605081472224,20627019102904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (38154765886168,38393143419593), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38872039663623,39118286976214)⟩,⟨powerIntervalFromScaled (174103812236511849/100000000000000000:ℚ) (22505755467796,22532642804414), powerIntervalFromScaled (58514135923937311/31250000000000000:ℚ) (25033805510414,25067640648932)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34145578972264,34341171507248), powerIntervalFromScaled (30591779553/17131648000:ℚ) (34784201397251,34986467331049)⟩,⟨powerIntervalFromScaled (1305282760746492653/1000000000000000000:ℚ) (14766295244067,14774768888555), powerIntervalFromScaled (712489046147663199/500000000000000000:ℚ) (16788646384148,16801454469803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22101249727/12092928000:ℚ) (36563986002286,36785137831700), powerIntervalFromScaled (18943579127/10278988800:ℚ) (37226313765682,37454598845409)⟩,⟨powerIntervalFromScaled (1547123463748692653/1000000000000000000:ℚ) (18935117987907,18952919709540), powerIntervalFromScaled (835895621865663199/500000000000000000:ℚ) (21208359068203,21231840799455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38872039663623,39118286976214), powerIntervalFromScaled (243691357/128487360:ℚ) (39596463476677,39850722188050)⟩,⟨powerIntervalFromScaled (1777928829882392653/1000000000000000000:ℚ) (23206811279541,23235585216045), powerIntervalFromScaled (955701788997713199/500000000000000000:ℚ) (25799312491518,25835327637707)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (34784201397251,34986467331049), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35429157560332,35638219007044)⟩,⟨powerIntervalFromScaled (266726835376342583/200000000000000000:ℚ) (15237863727800,15247313465474), powerIntervalFromScaled (1455180060373623361/1000000000000000000:ℚ) (17311757087439,17325746701807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18943579127/10278988800:ℚ) (37226313765682,37454598845409), powerIntervalFromScaled (127340639907/68526592000:ℚ) (37895005321842,38130548392866)⟩,⟨powerIntervalFromScaled (315569082744962583/200000000000000000:ℚ) (19487716690373,19506863844642), powerIntervalFromScaled (1704412998955823361/1000000000000000000:ℚ) (21816516697302,21841580652622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39596463476677,39850722188050), powerIntervalFromScaled (24577526137/12848736000:ℚ) (40328046542233,40590459081620)⟩,⟨powerIntervalFromScaled (362972076964862583/200000000000000000:ℚ) (23915421819342,23946134451177), powerIntervalFromScaled (1950404067831223361/1000000000000000000:ℚ) (26573058018460,26611310706759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35429157560332,35638219007044), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36080455585105,36296435367843)⟩,⟨powerIntervalFromScaled (1361943137052857883/1000000000000000000:ℚ) (15713379969410,15723835769591), powerIntervalFromScaled (1485345756575626617/1000000000000000000:ℚ) (17839281395072,17854486123552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127340639907/68526592000:ℚ) (37895005321842,38130548392866), powerIntervalFromScaled (192586128451/102789888000:ℚ) (38570068580227,38812995076557)⟩,⟨powerIntervalFromScaled (1608527913203857883/1000000000000000000:ℚ) (20044600217636,20065126628579), powerIntervalFromScaled (1737001727447026617/1000000000000000000:ℚ) (22429463455847,22456147411062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (40328046542233,40590459081620), powerIntervalFromScaled (12392958287/6424368000:ℚ) (41066798010439,41337507611677)⟩,⟨powerIntervalFromScaled (1851832035242957883/1000000000000000000:ℚ) (24631520356453,24664223653420), powerIntervalFromScaled (1989452980959026617/1000000000000000000:ℚ) (27354974154355,27395521800534)⟩⟩])

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36080455585105,36296435367843), powerIntervalFromScaled (7383379729/4030976000:ℚ) (36738103536626,36961125183151)⟩,⟨powerIntervalFromScaled (347552200786064691/250000000000000000:ℚ) (16192756710646,16204248227579), powerIntervalFromScaled (757737124888722269/500000000000000000:ℚ) (18371129493040,18387582594359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192586128451/102789888000:ℚ) (38570068580227,38812995076557), powerIntervalFromScaled (388322594083/205579776000:ℚ) (39251511395049,39501947439587)⟩,⟨powerIntervalFromScaled (409792525664114691/250000000000000000:ℚ) (20605682245711,20627621401242), powerIntervalFromScaled (884778237710522269/500000000000000000:ℚ) (23047110155795,23075451539588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (41066798010439,41337507611677), powerIntervalFromScaled (24994307011/12848736000:ℚ) (41812726965731,42091877662325)⟩,⟨powerIntervalFromScaled (472210761419414691/250000000000000000:ℚ) (25355041781815,25389787588037), powerIntervalFromScaled (1014274748847422269/500000000000000000:ℚ) (28144994556315,28187894457202)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (36738103536626,36961125183151), powerIntervalFromScaled (756255069539/411159552000:ℚ) (37069311239462,37295900359819)⟩,⟨powerIntervalFromScaled (287457393080106087/200000000000000000:ℚ) (17001227801931,17014513177912), powerIntervalFromScaled (1511924947300816579/1000000000000000000:ℚ) (18308218284257,18324522520567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (388322594083/205579776000:ℚ) (39251511395049,39501947439587), powerIntervalFromScaled (779795525347/411159552000:ℚ) (39594627575663,39848865904554)⟩,⟨powerIntervalFromScaled (337725550248566087/200000000000000000:ℚ) (21521557668049,21545851069747), powerIntervalFromScaled (1767221501774316579/1000000000000000000:ℚ) (23002633240429,23030854448163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (41812726965731,42091877662325), powerIntervalFromScaled (50197004459/25697472000:ℚ) (42188385822204,42471811327601)⟩,⟨powerIntervalFromScaled (388949861662206087/200000000000000000:ℚ) (26460423191364,26498348067052), powerIntervalFromScaled (2029516044079016579/1000000000000000000:ℚ) (28164615481657,28207574223562)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (37069311239462,37295900359819), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (725775561972987231/500000000000000000:ℚ) (17248634293040,17262480083217), powerIntervalFromScaled (381698323043091537/250000000000000000:ℚ) (18572214426611,18589145475838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (779795525347/411159552000:ℚ) (39594627575663,39848865904554), powerIntervalFromScaled (2038921517/1070728000:ℚ) (39939341566102,40197413966560)⟩,⟨powerIntervalFromScaled (852041378783037231/500000000000000000:ℚ) (21810332890281,21835380630291), powerIntervalFromScaled (445826243188566537/250000000000000000:ℚ) (23309544037942,23338597085557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (42188385822204,42471811327601), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42565842427854,42853579048101)⟩,⟨powerIntervalFromScaled (981729291110087231/500000000000000000:ℚ) (26833662901724,26872676751684), powerIntervalFromScaled (512230370227091537/250000000000000000:ℚ) (28559460473415,28603607582591)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T3Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T3Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (4253796047/12848736000:ℚ) (918373019195,928581342929)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20742336927,21344188104), powerIntervalFromScaled (1851033307/6424368000:ℚ) (680300919764,688819161694)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (129956456155574853/250000000000000000:ℚ) (3834411444292,3839817292046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (739617643/2141456000:ℚ) (1006291746996,1017046781540)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (918373019195,928581342929), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1692250917338,1706226491188)⟩,⟨powerIntervalFromScaled (349532150942994543/1000000000000000000:ℚ) (2143658310165,2148515931606), powerIntervalFromScaled (627260032369280397/1000000000000000000:ℚ) (5049370111601,5054443710608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (680300919764,688819161694), powerIntervalFromScaled (5185280299/12848736000:ℚ) (1408541208034,1421380780794)⟩,⟨powerIntervalFromScaled (378016721982394543/1000000000000000000:ℚ) (2404387744214,2409429691874), powerIntervalFromScaled (651067242312380397/1000000000000000000:ℚ) (5332614525705,5337544561058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1006291746996,1017046781540), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1875953668803,1890544135918)⟩,⟨powerIntervalFromScaled (331100386469994543/1000000000000000000:ℚ) (1980090881451,1984809373778), powerIntervalFromScaled (618468159589180397/1000000000000000000:ℚ) (4946017473262,4951137711576)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1692250917338,1706226491188), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2175081590333,2190497669175)⟩,⟨powerIntervalFromScaled (49812264695891787/100000000000000000:ℚ) (3602155587467,3607565275322), powerIntervalFromScaled (633037305426095433/1000000000000000000:ℚ) (5117653064698,5122694141184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/12848736000:ℚ) (1408541208034,1421380780794), powerIntervalFromScaled (11853774283/25697472000:ℚ) (1880040061618,1894643224889)⟩,⟨powerIntervalFromScaled (52770809138751787/100000000000000000:ℚ) (3919896216765,3925295376824), powerIntervalFromScaled (661408276356495433/1000000000000000000:ℚ) (5457165502311,5462025340933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1875953668803,1890544135918), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2420592247309,2436541723298)⟩,⟨powerIntervalFromScaled (47351824154661787/100000000000000000:ℚ) (3344494874466,3349882988649), powerIntervalFromScaled (614667030279595433/1000000000000000000:ℚ) (4901543987570,4906683322619)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2175081590333,2190497669175), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2441020521180,2457009003471)⟩,⟨powerIntervalFromScaled (277341853090679061/500000000000000000:ℚ) (4216933589319,4222288580605), powerIntervalFromScaled (155637750792421557/250000000000000000:ℚ) (4993928843376,4999027851529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11853774283/25697472000:ℚ) (1880040061618,1894643224889), powerIntervalFromScaled (25190762251/51394944000:ℚ) (2143350367159,2158688413779)⟩,⟨powerIntervalFromScaled (292257882575279061/500000000000000000:ℚ) (4553332435351,4558600359467), powerIntervalFromScaled (163013789010296557/250000000000000000:ℚ) (5344473814516,5349397348508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2420592247309,2436541723298), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2721004413621,2737450283674)⟩,⟨powerIntervalFromScaled (263319789080529061/500000000000000000:ℚ) (3908272950531,3913673182183), powerIntervalFromScaled (149499984368021557/250000000000000000:ℚ) (4708051480646,4713266928749)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2441020521180,2457009003471), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2723498425201,2739947747736)⟩,⟨powerIntervalFromScaled (564239291507320279/1000000000000000000:ℚ) (4323792782657,4329124246271), powerIntervalFromScaled (315630121161763229/500000000000000000:ℚ) (5096618539088,5101669777596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25190762251/51394944000:ℚ) (2143350367159,2158688413779), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (594110436115920279/1000000000000000000:ℚ) (4663254586023,4668486007254), powerIntervalFromScaled (330513628862813229/500000000000000000:ℚ) (5452560205628,5457422714722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2721004413621,2737450283674), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360)⟩,⟨powerIntervalFromScaled (532516980844920279/1000000000000000000:ℚ) (3972342609390,3977736306507), powerIntervalFromScaled (301630926539713229/500000000000000000:ℚ) (4768870925118,4774063685825)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2723498425201,2739947747736), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3022650047394,3039439341981)⟩,⟨powerIntervalFromScaled (569663282256281199/1000000000000000000:ℚ) (4384825223115,4390141501532), powerIntervalFromScaled (635846034862841439/1000000000000000000:ℚ) (5150955122799,5155979851174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (28157189621/51394944000:ℚ) (2725993663904,2742446430023)⟩,⟨powerIntervalFromScaled (599362573452081199/1000000000000000000:ℚ) (4723777615572,4728987307426), powerIntervalFromScaled (665668096533841439/1000000000000000000:ℚ) (5508737044046,5513566589096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3378833091353,3395849029083)⟩,⟨powerIntervalFromScaled (534022313546081199/1000000000000000000:ℚ) (3988805386415,3994197158249), powerIntervalFromScaled (604159290314141439/1000000000000000000:ℚ) (4779268595999,4784457363608)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3022650047394,3039439341981), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3338604645242,3355604058073)⟩,⟨powerIntervalFromScaled (570966079606439571/1000000000000000000:ℚ) (4399525104977,4404837538798), powerIntervalFromScaled (159080072700236877/250000000000000000:ℚ) (5156584961925,5161606895280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28157189621/51394944000:ℚ) (2725993663904,2742446430023), powerIntervalFromScaled (14820201653/25697472000:ℚ) (3045661382633,3062470963011)⟩,⟨powerIntervalFromScaled (600279389112639571/1000000000000000000:ℚ) (4734367918028,4739573690151), powerIntervalFromScaled (166496482287486877/250000000000000000:ℚ) (5512591056131,5517418308738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3378833091353,3395849029083), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3736556093913,3753624325770)⟩,⟨powerIntervalFromScaled (531164052836739571/1000000000000000000:ℚ) (3957565032536,3962960372473), powerIntervalFromScaled (150175496601261877/250000000000000000:ℚ) (4739251949631,4744455902322)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3338604645242,3355604058073), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3671486455873,3688557441995)⟩,⟨powerIntervalFromScaled (142039945935349551/250000000000000000:ℚ) (4367880191407,4373200811756), powerIntervalFromScaled (126539386928667413/200000000000000000:ℚ) (5113622075906,5118665109663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14820201653/25697472000:ℚ) (3045661382633,3062470963011), powerIntervalFromScaled (10374538997/17131648000:ℚ) (3384437328817,3401455391990)⟩,⟨powerIntervalFromScaled (149217497185474551/250000000000000000:ℚ) (4695023414686,4700243573022), powerIntervalFromScaled (132398252180847413/200000000000000000:ℚ) (5464214309607,5469070049783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3736556093913,3753624325770), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4113678998354,4130630712863)⟩,⟨powerIntervalFromScaled (130988114163649551/250000000000000000:ℚ) (3879090975599,3884493673434), powerIntervalFromScaled (118580357955247413/200000000000000000:ℚ) (4649361853101,4654598099872)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3671486455873,3688557441995), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4021415104510,4038410700343)⟩,⟨powerIntervalFromScaled (280629155694737971/500000000000000000:ℚ) (4290365714036,4295704959100), powerIntervalFromScaled (31249602901591061/50000000000000000:ℚ) (5022644094015,5027730054003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10374538997/17131648000:ℚ) (3384437328817,3401455391990), powerIntervalFromScaled (8151707669/12848736000:ℚ) (3742471421629,3759539141603)⟩,⟨powerIntervalFromScaled (294572733631737971/500000000000000000:ℚ) (4606269076296,4611519902211), powerIntervalFromScaled (32684848536871061/50000000000000000:ℚ) (5364201265360,5369113899007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4113678998354,4130630712863), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4510340511883,4526997068519)⟩,⟨powerIntervalFromScaled (256199837285937971/500000000000000000:ℚ) (3754422914674,3759832484649), powerIntervalFromScaled (29038640189186061/50000000000000000:ℚ) (4510677174999,4515958219119)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4021415104510,4038410700343), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4772870471602,4789241969510)⟩,⟨powerIntervalFromScaled (511880458049706601/1000000000000000000:ℚ) (3748850382670,3754260119250), powerIntervalFromScaled (25364932785879221/40000000000000000:ℚ) (5130521398706,5135556195702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/12848736000:ℚ) (3742471421629,3759539141603), powerIntervalFromScaled (5928876341/8565824000:ℚ) (4516884758474,4533535051549)⟩,⟨powerIntervalFromScaled (537451149845806601/1000000000000000000:ℚ) (4026384761662,4031771765231), powerIntervalFromScaled (26480707517403221/40000000000000000:ℚ) (5464533904599,5469389458634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4510340511883,4526997068519), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5362809640061,5378302118328)⟩,⟨powerIntervalFromScaled (452974443167906601/1000000000000000000:ℚ) (3134064850962,3139413784332), powerIntervalFromScaled (23409231156387221/40000000000000000:ℚ) (4561495309969,4566760656233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4772870471602,4789241969510), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5593848176014,5608912707222)⟩,⟨powerIntervalFromScaled (59287992272095243/125000000000000000:ℚ) (3352628577417,3358017807238), powerIntervalFromScaled (148485761799695163/250000000000000000:ℚ) (4661329756461,4666561849901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/8565824000:ℚ) (4516884758474,4533535051549), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467)⟩,⟨powerIntervalFromScaled (62081012069032743/125000000000000000:ℚ) (3586543583311,3591952755180), powerIntervalFromScaled (154885404627895163/250000000000000000:ℚ) (4958600091950,4963714820489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5362809640061,5378302118328), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206)⟩,⟨powerIntervalFromScaled (50543364984795243/125000000000000000:ℚ) (2653683277442,2658862447671), powerIntervalFromScaled (133737282588220163/250000000000000000:ℚ) (3998952082112,4004342617551)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5593848176014,5608912707222), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (284152591199412769/500000000000000000:ℚ) (4369517982718,4374838187617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (295345436754012769/500000000000000000:ℚ) (4623982652428,4629227556869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249096004963612769/500000000000000000:ℚ) (3602890507367,3608300217057)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14727903995837,14754448996486)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1738774498243/5000000000000:ℚ) (2127707782648,2132552667999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15109053785832,15138084632858)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1930592316429/5000000000000:ℚ) (2480262105243,2485349669216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16685879442258,16725660735963)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5448760735963/10000000000000:ℚ) (4108142718348,4113517573987)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14727903995837,14754448996486), powerIntervalFromScaled (15788353/12092928:ℚ) (17741140106101,17788510285957)⟩,⟨powerIntervalFromScaled (208215054584406601/1000000000000000000:ℚ) (1003554640461,1006951335598), powerIntervalFromScaled (148675280738670163/250000000000000000:ℚ) (4670048995554,4675278034644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15109053785832,15138084632858), powerIntervalFromScaled (17050989779/12848736000:ℚ) (18374340267253,18426406446542)⟩,⟨powerIntervalFromScaled (246330033583906601/1000000000000000000:ℚ) (1283814236855,1287693320513), powerIntervalFromScaled (164622684753295163/250000000000000000:ℚ) (5421933289374,5426813412520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16685879442258,16725660735963), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20121088374985,20186628979197)⟩,⟨powerIntervalFromScaled (404012599226506601/1000000000000000000:ℚ) (2650469271173,2655646898712), powerIntervalFromScaled (208628248069670163/250000000000000000:ℚ) (7671677882274,7674666965683)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17741140106101,17788510285957), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19360661687166,19420245181728)⟩,⟨powerIntervalFromScaled (113937384637749551/250000000000000000:ℚ) (3162235829384,3167591182600), powerIntervalFromScaled (33939261089596061/50000000000000000:ℚ) (5668502838894,5673234063672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17050989779/12848736000:ℚ) (18374340267253,18426406446542), powerIntervalFromScaled (11861731081/8565824000:ℚ) (20135605467826,20201261124542)⟩,⟨powerIntervalFromScaled (129767388666549551/250000000000000000:ℚ) (3826241054027,3831647395307), powerIntervalFromScaled (37844340803666061/50000000000000000:ℚ) (6649152008995,6653141286909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20121088374985,20186628979197), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21968144641191,22048706479006)⟩,⟨powerIntervalFromScaled (173436091359849551/250000000000000000:ℚ) (5852464077209,5857073909975), powerIntervalFromScaled (47081567575986061/50000000000000000:ℚ) (9156563169038,9157749052849)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19360661687166,19420245181728), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21056072770349,21129122142503)⟩,⟨powerIntervalFromScaled (554293385170981199/1000000000000000000:ℚ) (4212586742958,4217942607763), powerIntervalFromScaled (199029377447661877/250000000000000000:ℚ) (7160115836553,7163632132763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11861731081/8565824000:ℚ) (20135605467826,20201261124542), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314)⟩,⟨powerIntervalFromScaled (631787763236981199/1000000000000000000:ℚ) (5102859764207,5107908000790), powerIntervalFromScaled (222402537217936877/250000000000000000:ℚ) (8425034649761,8427156994360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21968144641191,22048706479006), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23902217405198,23999288687437)⟩,⟨powerIntervalFromScaled (815041680573481199/1000000000000000000:ℚ) (7410851426601,7414115792798), powerIntervalFromScaled (270783541071011877/250000000000000000:ℚ) (11239289398767,11241222288128)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21056072770349,21129122142503), powerIntervalFromScaled (29622717659/20557977600:ℚ) (21932376776837,22012640610711)⟩,⟨powerIntervalFromScaled (688461343315820279/1000000000000000000:ℚ) (5787282787158,5791936617169), powerIntervalFromScaled (410623177756313229/500000000000000000:ℚ) (7493654521750,7496832933504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314), powerIntervalFromScaled (25206675847/17131648000:ℚ) (22939837287508,23028597941552)⟩,⟨powerIntervalFromScaled (781190050831220279/1000000000000000000:ℚ) (6964278024728,6967982146051), powerIntervalFromScaled (461421044298363229/500000000000000000:ℚ) (8890119042725,8891656322847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23902217405198,23999288687437), powerIntervalFromScaled (4621328501/3023232000:ℚ) (24902046219734,25007944020091)⟩,⟨powerIntervalFromScaled (973075806800720279/1000000000000000000:ℚ) (9608011198454,9608575888243), powerIntervalFromScaled (560388348225313229/500000000000000000:ℚ) (11815295780864,11818197090420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (21932376776837,22012640610711), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22827819216927,22915624696491)⟩,⟨powerIntervalFromScaled (369121142106079061/500000000000000000:ℚ) (6410561738408,6414752379407), powerIntervalFromScaled (219060407963021557/250000000000000000:ℚ) (8240191745151,8242536263963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25206675847/17131648000:ℚ) (22939837287508,23028597941552), powerIntervalFromScaled (2267742389/1511616000:ℚ) (23918134925317,24015345212028)⟩,⟨powerIntervalFromScaled (419494167639629061/500000000000000000:ℚ) (7732030548569,7734954063011), powerIntervalFromScaled (246553420851446557/250000000000000000:ℚ) (9798663621565,9798956535735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (24902046219734,25007944020091), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25923820541014,26038933219373)⟩,⟨powerIntervalFromScaled (517604614250929061/500000000000000000:ℚ) (10519270058470,10520053903754), powerIntervalFromScaled (297143121035071557/250000000000000000:ℚ) (12875371812528,12880162236266)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22827819216927,22915624696491), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23742453598843,23838132456398)⟩,⟨powerIntervalFromScaled (393719713196312349/500000000000000000:ℚ) (7046055592415,7049682252526), powerIntervalFromScaled (930695642799695433/1000000000000000000:ℚ) (9001183703125,9002575911864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267742389/1511616000:ℚ) (23918134925317,24015345212028), powerIntervalFromScaled (78586454911/51394944000:ℚ) (24918316430881,25024359443671)⟩,⟨powerIntervalFromScaled (448235498615812349/500000000000000000:ℚ) (8520401851464,8522407231857), powerIntervalFromScaled (1049318341526995433/1000000000000000000:ℚ) (10729674645981,10730786965988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25923820541014,26038933219373), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26967602026836,27092323223700)⟩,⟨powerIntervalFromScaled (548519779400662349/500000000000000000:ℚ) (11451008001250,11453291902266), powerIntervalFromScaled (1256114719529895433/1000000000000000000:ℚ) (13959703857504,13966559845341)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23742453598843,23838132456398), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24676332598512,24780221054479)⟩,⟨powerIntervalFromScaled (83603777376071787/100000000000000000:ℚ) (7692223603944,7695190443840), powerIntervalFromScaled (984591184477819423/1000000000000000000:ℚ) (9775054159286,9775381026339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78586454911/51394944000:ℚ) (24918316430881,25024359443671), powerIntervalFromScaled (6672472383/4282912000:ℚ) (25940444443296,26055708627604)⟩,⟨powerIntervalFromScaled (95362405696451787/100000000000000000:ℚ) (9327928268199,9328882114815), powerIntervalFromScaled (1112139941790319423/1000000000000000000:ℚ) (11682332122029,11685006133355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26967602026836,27092323223700), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28033451371312,28168179937478)⟩,⟨powerIntervalFromScaled (115855261656001787/100000000000000000:ℚ) (12402418822445,12406349855194), powerIntervalFromScaled (1323387072777719423/1000000000000000000:ℚ) (15066882806470,15075976110139)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24676332598512,24780221054479), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25150505070487,25258625794851)⟩,⟨powerIntervalFromScaled (226760692523935821/250000000000000000:ℚ) (8668016915228,8669838167942), powerIntervalFromScaled (989579913773880397/1000000000000000000:ℚ) (9847704263237,9847926385241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6672472383/4282912000:ℚ) (25940444443296,26055708627604), powerIntervalFromScaled (161622550877/102789888000:ℚ) (26459757690714,26579779780425)⟩,⟨powerIntervalFromScaled (258363488643535821/250000000000000000:ℚ) (10493186600898,10493930155517), powerIntervalFromScaled (1121695312331280397/1000000000000000000:ℚ) (11829465954244,11832391617901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28033451371312,28168179937478), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28574670201901,28714553631293)⟩,⟨powerIntervalFromScaled (310688661843935821/250000000000000000:ℚ) (13743025060444,13749458041061), powerIntervalFromScaled (1335172697418080397/1000000000000000000:ℚ) (15263587812697,15273091421557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25150505070487,25258625794851), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25629508087230,25741946791796)⟩,⟨powerIntervalFromScaled (931440385704716649/1000000000000000000:ℚ) (9011738532402,9013116849490), powerIntervalFromScaled (253881914277794163/250000000000000000:ℚ) (10227978126271,10228317486189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161622550877/102789888000:ℚ) (26459757690714,26579779780425), powerIntervalFromScaled (81552882281/51394944000:ℚ) (26984580604588,27109459685319)⟩,⟨powerIntervalFromScaled (1062365647727416649/1000000000000000000:ℚ) (10925414351411,10926837716123), powerIntervalFromScaled (288069736615869163/250000000000000000:ℚ) (12304289142301,12308045164525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28574670201901,28714553631293), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29121428337053,29266568265462)⟩,⟨powerIntervalFromScaled (1273856898846116649/1000000000000000000:ℚ) (14249105697034,14256534387797), powerIntervalFromScaled (341997451119444163/250000000000000000:ℚ) (15815545830433,15826220578050)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25629508087230,25741946791796), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26113348011241,26230190952704)⟩,⟨powerIntervalFromScaled (477841010970779051/500000000000000000:ℚ) (9357436004534,9358349427443), powerIntervalFromScaled (1041325332055307861/1000000000000000000:ℚ) (10610315571205,10611240798611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81552882281/51394944000:ℚ) (26984580604588,27109459685319), powerIntervalFromScaled (54862992749/34263296000:ℚ) (27514920739941,27644756546278)⟩,⟨powerIntervalFromScaled (545594636838679051/500000000000000000:ℚ) (11361781299928,11363916560746), powerIntervalFromScaled (1182781891412707861/1000000000000000000:ℚ) (12783707564897,12788329396632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29121428337053,29266568265462), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29673733106563,29824231802238)⟩,⟨powerIntervalFromScaled (652437023461929051/500000000000000000:ℚ) (14759531485124,14767991289310), powerIntervalFromScaled (1400729417008707861/1000000000000000000:ℚ) (16372343448688,16384228395542)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26113348011241,26230190952704), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26602031157946,26723365134456)⟩,⟨powerIntervalFromScaled (244941513843955457/250000000000000000:ℚ) (9704949225016,9705376416335), powerIntervalFromScaled (533485571263611727/500000000000000000:ℚ) (10994774303629,10996309131770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54862992749/34263296000:ℚ) (27514920739941,27644756546278), powerIntervalFromScaled (41518047983/25697472000:ℚ) (28050785593625,28185678504867)⟩,⟨powerIntervalFromScaled (279980832061455457/250000000000000000:ℚ) (11802136906741,11805015622742), powerIntervalFromScaled (606601239784161727/500000000000000000:ℚ) (13267567125009,13273089671556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29673733106563,29824231802238), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30231591785743,30387552145382)⟩,⟨powerIntervalFromScaled (333951141227005457/250000000000000000:ℚ) (15274156622898,15283682383419), powerIntervalFromScaled (716694921809911727/500000000000000000:ℚ) (16933830687061,16946964315371)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26602031157946,26723365134456), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27095563796443,27221476144228)⟩,⟨powerIntervalFromScaled (250922725528024561/250000000000000000:ℚ) (10054042633772,10054122393293), powerIntervalFromScaled (54623166831731021/50000000000000000:ℚ) (11381194087244,11383361599613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41518047983/25697472000:ℚ) (28050785593625,28185678504867), powerIntervalFromScaled (167555405617/102789888000:ℚ) (28592182605281,28732233641247)⟩,⟨powerIntervalFromScaled (287141586419999561/250000000000000000:ℚ) (12246334761631,12249987965857), powerIntervalFromScaled (62176954316826021/50000000000000000:ℚ) (13755717727090,13762175348581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30231591785743,30387552145382), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30795011596299,30956537141102)⟩,⟨powerIntervalFromScaled (341661741222949561/250000000000000000:ℚ) (15792838813707,15803464814495), powerIntervalFromScaled (73298471816101021/50000000000000000:ℚ) (17499861001463,17514281216043)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27095563796443,27221476144228), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27593952150243,27724530740271)⟩,⟨powerIntervalFromScaled (513727508010702347/500000000000000000:ℚ) (10404196960714,10404803775339), powerIntervalFromScaled (1117800204665972187/1000000000000000000:ℚ) (11769418641326,11772241274451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167555405617/102789888000:ℚ) (28592182605281,28732233641247), powerIntervalFromScaled (28173103217/17131648000:ℚ) (29139119158284,29284429975187)⟩,⟨powerIntervalFromScaled (588558448452602347/500000000000000000:ℚ) (12694232338700,12698690539270), powerIntervalFromScaled (1273790128157572187/1000000000000000000:ℚ) (14248013047509,14255439559593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30795011596299,30956537141102), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31363999707179,31531194578957)⟩,⟨powerIntervalFromScaled (698699898003502347/500000000000000000:ℚ) (16315439081998,16327199049507), powerIntervalFromScaled (1498466588534572187/1000000000000000000:ℚ) (18070291108593,18086035237857)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27593952150243,27724530740271), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28097202397978,28232535632675)⟩,⟨powerIntervalFromScaled (525528443544114107/500000000000000000:ℚ) (10755692122962,10756845485359), powerIntervalFromScaled (1142980077216363229/1000000000000000000:ℚ) (12159295435452,12162794981869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28173103217/17131648000:ℚ) (29139119158284,29284429975187), powerIntervalFromScaled (170521832987/102789888000:ℚ) (29691602580661,29842275467040)⟩,⟨powerIntervalFromScaled (602786793946164107/500000000000000000:ℚ) (13145690772949,13150983954326), powerIntervalFromScaled (1303954060652863229/1000000000000000000:ℚ) (14744310324700,14752738999399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31363999707179,31531194578957), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31938563235410,32111532192752)⟩,⟨powerIntervalFromScaled (714030821390914107/500000000000000000:ℚ) (16841821603820,16854748708656), powerIntervalFromScaled (1530879733224063229/1000000000000000000:ℚ) (18644980824028,18662085621122)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28097202397978,28232535632675), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28350652650796,28488396523931)⟩,⟨powerIntervalFromScaled (1088019843670939271/1000000000000000000:ℚ) (11313534492082,11315589809750), powerIntervalFromScaled (71393201713425089/62500000000000000:ℚ) (12148576120768,12152056806886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170521832987/102789888000:ℚ) (29691602580661,29842275467040), powerIntervalFromScaled (114175626553/68526592000:ℚ) (29969926642961,30123319118785)⟩,⟨powerIntervalFromScaled (1247459861939239271/1000000000000000000:ℚ) (13819213644980,13825794793106), powerIntervalFromScaled (81611467931262589/62500000000000000:ℚ) (14774583041233,14783073650808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31938563235410,32111532192752), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32227937991105,32403833467407)⟩,⟨powerIntervalFromScaled (1472155927414139271/1000000000000000000:ℚ) (17608007167644,17622676298765), powerIntervalFromScaled (95864682610150089/62500000000000000:ℚ) (18697659317481,18714890159130)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28350652650796,28488396523931), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28605320674104,28745497484116)⟩,⟨powerIntervalFromScaled (1099840065141394543/1000000000000000000:ℚ) (11493798540837,11496154089544), powerIntervalFromScaled (230923555338895281/200000000000000000:ℚ) (12340843138467,12344664218966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114175626553/68526592000:ℚ) (29969926642961,30123319118785), powerIntervalFromScaled (10750315417/6424368000:ℚ) (30249640145988,30405778018703)⟩,⟨powerIntervalFromScaled (1261767464357894543/1000000000000000000:ℚ) (14051704619121,14058741718367), powerIntervalFromScaled (264129166030635281/200000000000000000:ℚ) (15021246660133,15030245311308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32227937991105,32403833467407), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32518709246905,32697557661398)⟩,⟨powerIntervalFromScaled (1487568599172294543/1000000000000000000:ℚ) (17878351287762,17893646934740), powerIntervalFromScaled (309964758884535281/200000000000000000:ℚ) (18983487165109,19001405712661)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28605320674104,28745497484116), powerIntervalFromScaled (673147362391/411159552000:ℚ) (28861207227920,29003839338777)⟩,⟨powerIntervalFromScaled (555809536113713069/500000000000000000:ℚ) (11674328522835,11676988923142), powerIntervalFromScaled (291725998048174853/250000000000000000:ℚ) (12533429025443,12537595492838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/6424368000:ℚ) (30249640145988,30405778018703), powerIntervalFromScaled (345493307029/205579776000:ℚ) (30530743990575,30689653145550)⟩,⟨powerIntervalFromScaled (638025509707913069/500000000000000000:ℚ) (14285025492433,14292525873937), powerIntervalFromScaled (333871343217499853/250000000000000000:ℚ) (15268817429235,15278331997744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32518709246905,32697557661398), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32810877878194,32992705726150)⟩,⟨powerIntervalFromScaled (751478964753763069/500000000000000000:ℚ) (18149582949121,18165513229698), powerIntervalFromScaled (391447657732499853/250000000000000000:ℚ) (19270286708063,19288901681720)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (28861207227920,29003839338777), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29118313069583,29263422910585)⟩,⟨powerIntervalFromScaled (224671337474646679/200000000000000000:ℚ) (11855107256717,11858077053358), powerIntervalFromScaled (294787420116318549/250000000000000000:ℚ) (12726316067811,12730832836094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345493307029/205579776000:ℚ) (30530743990575,30689653145550), powerIntervalFromScaled (57829420119/34263296000:ℚ) (30813239074257,30974945474544)⟩,⟨powerIntervalFromScaled (258062072727746679/200000000000000000:ℚ) (14519160081328,14527131010785), powerIntervalFromScaled (337575484215293549/250000000000000000:ℚ) (15517278763681,15527317058274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32810877878194,32992705726150), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33104444757257,33289278609764)⟩,⟨powerIntervalFromScaled (303664750480126679/200000000000000000:ℚ) (18421686180499,18438259143075), powerIntervalFromScaled (395433812595793549/250000000000000000:ℚ) (19558041547684,19577361596775)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29118313069583,29263422910585), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29376638953775,29524249019361)⟩,⟨powerIntervalFromScaled (567526367483652563/500000000000000000:ℚ) (12036117758627,12039401420754), powerIntervalFromScaled (297838662546358821/250000000000000000:ℚ) (12919486747376,12924358652233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57829420119/34263296000:ℚ) (30813239074257,30974945474544), powerIntervalFromScaled (348459734399/205579776000:ℚ) (31097126291302,31261655977391)⟩,⟨powerIntervalFromScaled (652272667717352563/500000000000000000:ℚ) (14754092387336,14762541065116), powerIntervalFromScaled (341273836497108821/250000000000000000:ℚ) (15766614261625,15777184024160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33104444757257,33289278609764), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33399410753309,33587277257039)⟩,⟨powerIntervalFromScaled (766832951867352563/500000000000000000:ℚ) (18694645174126,18711868797881), powerIntervalFromScaled (399414368488308821/250000000000000000:ℚ) (19846735447555,19866769150625)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29376638953775,29524249019361), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29636185632544,29786318482095)⟩,⟨powerIntervalFromScaled (71669190081445039/62500000000000000:ℚ) (12217343237645,12220945159074), powerIntervalFromScaled (300879678024962749/250000000000000000:ℚ) (13112923737168,13118155536205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348459734399/205579776000:ℚ) (31097126291302,31261655977391), powerIntervalFromScaled (87485737021/51394944000:ℚ) (31382406532734,31549785622316)⟩,⟨powerIntervalFromScaled (82422235940988789/62500000000000000:ℚ) (14989806592445,14998740153701), powerIntervalFromScaled (344966356530487749/250000000000000000:ℚ) (16016807699686,16027916605216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33399410753309,33587277257039), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33695776732513,33886702609499)⟩,⟨powerIntervalFromScaled (96811513828532539/62500000000000000:ℚ) (18968444281992,18986326477012), powerIntervalFromScaled (403389281210062749/250000000000000000:ℚ) (20136352329860,20157108194773)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29636185632544,29786318482095), powerIntervalFromScaled (684277432627/411159552000:ℚ) (29896953855320,30049632112968)⟩,⟨powerIntervalFromScaled (115831943454119113/100000000000000000:ℚ) (12398767091388,12402691590849), powerIntervalFromScaled (243128335797368707/200000000000000000:ℚ) (13306609897169,13312206270138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87485737021/51394944000:ℚ) (31382406532734,31549785622316), powerIntervalFromScaled (117142053923/68526592000:ℚ) (31669080686357,31839335374086)⟩,⟨powerIntervalFromScaled (133294152456019113/100000000000000000:ℚ) (15226287054609,15235712569394), powerIntervalFromScaled (278922401019728707/200000000000000000:ℚ) (16267843028573,16279498685437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33695776732513,33886702609499), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33993543558008,34187555605419)⟩,⟨powerIntervalFromScaled (156427854453809113/100000000000000000:ℚ) (19243068012264,19261616619667), powerIntervalFromScaled (325886805646388707/200000000000000000:ℚ) (20426876271894,20448362735934)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (29896953855320,30049632112968), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30158944368939,30314190723375)⟩,⟨powerIntervalFromScaled (292472436167825863/250000000000000000:ℚ) (12580372901786,12584624223178), powerIntervalFromScaled (613861682808087537/500000000000000000:ℚ) (13500528270199,13506493819230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117142053923/68526592000:ℚ) (31669080686357,31839335374086), powerIntervalFromScaled (176454687727/102789888000:ℚ) (31957149636786,32130306194041)⟩,⟨powerIntervalFromScaled (336775606943750863/250000000000000000:ℚ) (15463518303424,15473442776809), powerIntervalFromScaled (704667456341387537/500000000000000000:ℚ) (16519704368891,16531914318807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33993543558008,34187555605419), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34292712089928,34489837179843)⟩,⟨powerIntervalFromScaled (394887178735025863/250000000000000000:ℚ) (19518501025848,19537723817912), powerIntervalFromScaled (822644005631487537/500000000000000000:ℚ) (20718291502680,20740516932649)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30158944368939,30314190723375), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30422157917657,30579995121943)⟩,⟨powerIntervalFromScaled (1181417803476804043/1000000000000000000:ℚ) (12762144431020,12766726743665), powerIntervalFromScaled (1239763588709010457/1000000000000000000:ℚ) (13694662077950,13701001327789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176454687727/102789888000:ℚ) (31957149636786,32130306194041), powerIntervalFromScaled (354392589139/205579776000:ℚ) (32246614265465,32422699040118)⟩,⟨powerIntervalFromScaled (1361238330261504043/1000000000000000000:ℚ) (15701485035987,15711915408186), powerIntervalFromScaled (1424033980526510457/1000000000000000000:ℚ) (16772376007088,16785147725254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34292712089928,34489837179843), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34593283185428,34793548264619)⟩,⟨powerIntervalFromScaled (1594794575575704043/1000000000000000000:ℚ) (19794728133056,19814632813348), powerIntervalFromScaled (1661118902976610457/1000000000000000000:ℚ) (21010582399719,21033555092046)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30422157917657,30579995121943), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30686595243174,30847046114553)⟩,⟨powerIntervalFromScaled (596451722249449/500000000000000:ℚ) (12944065617602,12948983016503), powerIntervalFromScaled (1251762166899745897/1000000000000000000:ℚ) (13888994717178,13895712115418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354392589139/205579776000:ℚ) (32246614265465,32422699040118), powerIntervalFromScaled (14828158451/8565824000:ℚ) (32537475450696,32716514866880)⟩,⟨powerIntervalFromScaled (687674539639849/500000000000000:ℚ) (15940172112893,15951115259380), powerIntervalFromScaled (1438709042132445897/1000000000000000000:ℚ) (17025842391568,17039183286760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34593283185428,34793548264619), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34895257698704,35098689788412)⟩,⟨powerIntervalFromScaled (805007985637999/500000000000000:ℚ) (20071734290395,20092328493904), powerIntervalFromScaled (1676926534285645897/1000000000000000000:ℚ) (21303733485823,21327461666671)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30686595243174,30847046114553), powerIntervalFromScaled (695407502863/411159552000:ℚ) (30952257084651,31115344504361)⟩,⟨powerIntervalFromScaled (150543312875370373/125000000000000000:ℚ) (13126120572619,13131377078722), powerIntervalFromScaled (631859460349319913/500000000000000000:ℚ) (14083509756026,14090609673353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14828158451/8565824000:ℚ) (32537475450696,32716514866880), powerIntervalFromScaled (357359016509/205579776000:ℚ) (32829734067661,33011754625536)⟩,⟨powerIntervalFromScaled (173679315469395373/125000000000000000:ℚ) (16179564554393,16191027286033), powerIntervalFromScaled (726679966408069913/500000000000000000:ℚ) (17280088128927,17294005543603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34895257698704,35098689788412), powerIntervalFromScaled (123043081471/68526592000:ℚ) (35198636481016,35405262676734)⟩,⟨powerIntervalFromScaled (203151593569495373/125000000000000000:ℚ) (20349504597461,20370795890733), powerIntervalFromScaled (846355368967969913/500000000000000000:ℚ) (21597729426083,21622221251456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (30952257084651,31115344504361), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31219144178731,31384891091815)⟩,⟨powerIntervalFromScaled (1215746815945178061/1000000000000000000:ℚ) (13308293576102,13313893136561), powerIntervalFromScaled (15945420905696691/12500000000000000:ℚ) (14278190930492,14285677660922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357359016509/205579776000:ℚ) (32829734067661,33011754625536), powerIntervalFromScaled (10554183241/6046464000:ℚ) (33123390988449,33308419263975)⟩,⟨powerIntervalFromScaled (1403494514246178061/1000000000000000000:ℚ) (16419647536692,16431636599865), powerIntervalFromScaled (18349831120896691/12500000000000000:ℚ) (17535097980365,17549599190767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (35198636481016,35405262676734), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35503420380710,35713267851966)⟩,⟨powerIntervalFromScaled (1640384755581678061/1000000000000000000:ℚ) (20628024293944,20650020175214), powerIntervalFromScaled (21355891855885441/12500000000000000:ℚ) (21892555024927,21917818580782)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31219144178731,31384891091815), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31487257259553,31655686674679)⟩,⟨powerIntervalFromScaled (1227104221940680233/1000000000000000000:ℚ) (13490569073541,13496515561980), powerIntervalFromScaled (321876561581370571/250000000000000000:ℚ) (14473022141009,14480899902138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10554183241/6046464000:ℚ) (33123390988449,33308419263975), powerIntervalFromScaled (120108481293/68526592000:ℚ) (33418447082076,33606509726783)⟩,⟨powerIntervalFromScaled (1417528902912480233/1000000000000000000:ℚ) (16660406388387,16672928465119), powerIntervalFromScaled (370647137883970571/250000000000000000:ℚ) (17790856858175,17805949074441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35503420380710,35713267851966), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35809610243240,36022706233383)⟩,⟨powerIntervalFromScaled (1655531842138580233/1000000000000000000:ℚ) (20907278756729,20929986656060), powerIntervalFromScaled (431052050548970571/250000000000000000:ℚ) (22188195223270,22214238525631)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31487257259553,31655686674679), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31756597058774,31927732048051)⟩,⟨powerIntervalFromScaled (1238418561231246507/1000000000000000000:ℚ) (13672931672500,13679228889282), powerIntervalFromScaled (1299336468232790079/1000000000000000000:ℚ) (14667987449165,14676260382418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120108481293/68526592000:ℚ) (33418447082076,33606509726783), powerIntervalFromScaled (90452164391/51394944000:ℚ) (33714903214510,33906026955276)⟩,⟨powerIntervalFromScaled (1431537543483546507/1000000000000000000:ℚ) (16901826587014,16914888295108), powerIntervalFromScaled (1497165958955290079/1000000000000000000:ℚ) (18047349822413,18063040188683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35809610243240,36022706233383), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36117206911187,36333578737170)⟩,⟨powerIntervalFromScaled (1670653859599946507/1000000000000000000:ℚ) (21187253497086,21210680776504), powerIntervalFromScaled (1739921137144690079/1000000000000000000:ℚ) (22484635095757,22511466090830)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31756597058774,31927732048051), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32027164305589,32201028004381)⟩,⟨powerIntervalFromScaled (49987587026236743/40000000000000000:ℚ) (13855366139389,13862017811885), powerIntervalFromScaled (52444966633581217/40000000000000000:ℚ) (14863071074527,14871743245401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90452164391/51394944000:ℚ) (33714903214510,33906026955276), powerIntervalFromScaled (363291871249/205579776000:ℚ) (34012760248697,34206971887518)⟩,⟨powerIntervalFromScaled (57820811649180743/40000000000000000:ℚ) (17143893755748,17157501648918), powerIntervalFromScaled (60468742166129217/40000000000000000:ℚ) (18304562077640,18320857672168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36117206911187,36333578737170), powerIntervalFromScaled (375062099153/205579776000:ℚ) (36426211224284,36645886276455)⟩,⟨powerIntervalFromScaled (67430026435888743/40000000000000000:ℚ) (21467934157965,21492088111603), powerIntervalFromScaled (70224399721877217/40000000000000000:ℚ) (22781859848119,22809486412406)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32027164305589,32201028004381), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32298959726742,32475575333492)⟩,⟨powerIntervalFromScaled (1260917408620863649/1000000000000000000:ℚ) (14037857396320,14044867179183), powerIntervalFromScaled (82679323032015191/62500000000000000:ℚ) (15058257391575,15067332789899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363291871249/205579776000:ℚ) (34012760248697,34206971887518), powerIntervalFromScaled (60795847489/34263296000:ℚ) (34312019044577,34509345458349)⟩,⟨powerIntervalFromScaled (1459477002931663649/1000000000000000000:ℚ) (17386593660203,17400754228206), powerIntervalFromScaled (95390386312371441/62500000000000000:ℚ) (18562478969803,18579386805073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (36426211224284,36645886276455), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36736624019434,36959629761321)⟩,⟨powerIntervalFromScaled (1700822100490363649/1000000000000000000:ℚ) (21749306511372,21774194365605), powerIntervalFromScaled (110704663205946441/62500000000000000:ℚ) (23079854814571,23108284754990)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32298959726742,32475575333492), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32571984046553,32751374822599)⟩,⟨powerIntervalFromScaled (3180254012675349/2500000000000000:ℚ) (14220390518083,14227761993519), powerIntervalFromScaled (1334571307290543287/1000000000000000000:ℚ) (15253530926747,15263013466932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60795847489/34263296000:ℚ) (34312019044577,34509345458349), powerIntervalFromScaled (366258298619/205579776000:ℚ) (34612680459115,34813148599409)⟩,⟨powerIntervalFromScaled (3683518842134099/2500000000000000:ℚ) (17629912205331,17644631874108), powerIntervalFromScaled (1540748684971543287/1000000000000000000:ℚ) (18821085983214,18838613006055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36736624019434,36959629761321), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37048446130732,37274810098835)⟩,⟨powerIntervalFromScaled (4289670085848349/2500000000000000:ℚ) (22031356455824,22056985369413), powerIntervalFromScaled (1786914834914143287/1000000000000000000:ℚ) (23378605455326,23407846509330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32571984046553,32751374822599), powerIntervalFromScaled (44680320361/25697472000:ℚ) (32846237986928,33028427256326)⟩,⟨powerIntervalFromScaled (256648422291657127/200000000000000000:ℚ) (14402950729235,14410687407277), powerIntervalFromScaled (1346230414856457311/1000000000000000000:ℚ) (15448876355579,15458769876879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366258298619/205579776000:ℚ) (34612680459115,34813148599409), powerIntervalFromScaled (22983844519/12848736000:ℚ) (34914745346317,35118382239160)⟩,⟨powerIntervalFromScaled (297462350542897127/200000000000000000:ℚ) (17873835432463,17889120564272), powerIntervalFromScaled (1555225913139857311/1000000000000000000:ℚ) (19080368737640,19098521829339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37048446130732,37274810098835), powerIntervalFromScaled (23719483763/12848736000:ℚ) (37361678389484,37591428193069)⟩,⟨powerIntervalFromScaled (346177663975237127/200000000000000000:ℚ) (22314070013890,22340447078125), powerIntervalFromScaled (1802530508530757311/1000000000000000000:ℚ) (23678097354184,23708157189882)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (32846237986928,33028427256326), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33121722267379,33306733416726)⟩,⟨powerIntervalFromScaled (1294338775722453433/1000000000000000000:ℚ) (14585523401272,14593628720059), powerIntervalFromScaled (1357846325505072417/1000000000000000000:ℚ) (15644278499960,15654586766725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/12848736000:ℚ) (34914745346317,35118382239160), powerIntervalFromScaled (123074908663/68526592000:ℚ) (35218214557254,35425047302913)⟩,⟨powerIntervalFromScaled (1501189511661353433/1000000000000000000:ℚ) (18118349516415,18134206409974), powerIntervalFromScaled (1569677714123772417/1000000000000000000:ℚ) (19340312985489,19359098961917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (37361678389484,37591428193069), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37676321624229,37909484945117)⟩,⟨powerIntervalFromScaled (1745882815978053433/1000000000000000000:ℚ) (22597433329811,22624565568653), powerIntervalFromScaled (1818121478344172417/1000000000000000000:ℚ) (23978316216180,24009202432459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33121722267379,33306733416726), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33398437605043,33586294083302)⟩,⟨powerIntervalFromScaled (261078289451242979/200000000000000000:ℚ) (14768094049912,14776571375965), powerIntervalFromScaled (342354718778709033/250000000000000000:ℚ) (15839722325448,15850449027388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123074908663/68526592000:ℚ) (35218214557254,35425047302913), powerIntervalFromScaled (185353969837/102789888000:ℚ) (35523088940086,35733144712848)⟩,⟨powerIntervalFromScaled (303008135248742979/200000000000000000:ℚ) (18363440762721,18379875653344), powerIntervalFromScaled (396025984517359033/250000000000000000:ℚ) (19600904609078,19620330220805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37676321624229,37909484945117), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37992376660758,38228981253122)⟩,⟨powerIntervalFromScaled (352170276588242979/200000000000000000:ℚ) (22881432667193,22909327037420), powerIntervalFromScaled (458421898024209033/250000000000000000:ℚ) (24279247865309,24310967991959)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33398437605043,33586294083302), powerIntervalFromScaled (723232678453/411159552000:ℚ) (33676384714697,33867110033018)⟩,⟨powerIntervalFromScaled (329099994220761089/250000000000000000:ℚ) (14950648332455,14959500960959), powerIntervalFromScaled (1380947901119561819/1000000000000000000:ℚ) (16035192938696,16046341691145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185353969837/102789888000:ℚ) (35523088940086,35733144712848), powerIntervalFromScaled (372191153359/205579776000:ℚ) (35829369340082,36042675388039)⟩,⟨powerIntervalFromScaled (382216277596836089/250000000000000000:ℚ) (18609095604934,18626114664678), powerIntervalFromScaled (1598504436621661819/1000000000000000000:ℚ) (19862129618012,19882201550432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37992376660758,38228981253122), powerIntervalFromScaled (383961381263/205579776000:ℚ) (38309844322134,38549918012294)⟩,⟨powerIntervalFromScaled (443948470613636089/250000000000000000:ℚ) (23166054406760,23194717798110), powerIntervalFromScaled (1849228699047161819/1000000000000000000:ℚ) (24580878242340,24613439740176)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (33676384714697,33867110033018), powerIntervalFromScaled (10676694059/6046464000:ℚ) (33955564308775,34149182040325)⟩,⟨powerIntervalFromScaled (663682108415884473/500000000000000000:ℚ) (15133172045247,15142403200329), powerIntervalFromScaled (1392433242481032123/1000000000000000000:ℚ) (16230675584966,16242249929140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372191153359/205579776000:ℚ) (35829369340082,36042675388039), powerIntervalFromScaled (31139530587/17131648000:ℚ) (36137056599637,36353640244475)⟩,⟨powerIntervalFromScaled (771331339685134473/500000000000000000:ℚ) (18855300602041,18872909939844), powerIntervalFromScaled (1612879062896032123/1000000000000000000:ℚ) (20123974146633,20144699020087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (38309844322134,38549918012294), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38628725428711,38872296114932)⟩,⟨powerIntervalFromScaled (895355088787734473/500000000000000000:ℚ) (23451285044194,23480724279518), powerIntervalFromScaled (1864744649941732123/1000000000000000000:ℚ) (24883193402666,24916603663657)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (33955564308775,34149182040325), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34235977097385,34432510877173)⟩,⟨powerIntervalFromScaled (133828402071120403/100000000000000000:ℚ) (15315651121208,15325263956222), powerIntervalFromScaled (21935542807217093/15625000000000000:ℚ) (16426155645704,16438159048972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31139530587/17131648000:ℚ) (36137056599637,36353640244475), powerIntervalFromScaled (375157580729/205579776000:ℚ) (36446151558304,36666040195086)⟩,⟨powerIntervalFromScaled (155643324979740403/100000000000000000:ℚ) (19102042435930,19120248097760), powerIntervalFromScaled (50850864732912311/31250000000000000:ℚ) (20386424451564,20407808821464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38628725428711,38872296114932), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38949020798154,39196116450443)⟩,⟨powerIntervalFromScaled (180560013270480403/100000000000000000:ℚ) (23737111188024,23767333023424), powerIntervalFromScaled (7344669128862867/3906250000000000:ℚ) (25186179514237,25220445861634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34235977097385,34432510877173), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34517623788325,34717097313032)⟩,⟨powerIntervalFromScaled (134915924348681849/100000000000000000:ℚ) (15498071627458,15508069225266), powerIntervalFromScaled (353818058649919749/250000000000000000:ℚ) (16621618636211,16634054492361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375157580729/205579776000:ℚ) (36446151558304,36666040195086), powerIntervalFromScaled (188320397207/102789888000:ℚ) (36756655052802,36979876149761)⟩,⟨powerIntervalFromScaled (157017668957871849/100000000000000000:ℚ) (19349307908992,19368115877985), powerIntervalFromScaled (410387529568144749/250000000000000000:ℚ) (20649466909316,20671517266274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38949020798154,39196116450443), powerIntervalFromScaled (194205511159/102789888000:ℚ) (39270731245458,39521379905366)⟩,⟨powerIntervalFromScaled (182046361356371849/100000000000000000:ℚ) (24023519557590,24054530682575), powerIntervalFromScaled (473925123458269749/250000000000000000:ℚ) (25489822855557,25524952544017)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34517623788325,34717097313032), powerIntervalFromScaled (734362748689/411159552000:ℚ) (34800505087101,35002942114908)⟩,⟨powerIntervalFromScaled (13599897414569617/10000000000000000:ℚ) (15680419763008,15690805136268), powerIntervalFromScaled (713312785340613199/500000000000000000:ℚ) (16817050203380,16829921832885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188320397207/102789888000:ℚ) (36756655052802,36979876149761), powerIntervalFromScaled (126041336033/68526592000:ℚ) (37068567917047,37295149015374)⟩,⟨powerIntervalFromScaled (15838928679046617/10000000000000000:ℚ) (19597083941732,19616500138346), powerIntervalFromScaled (827923130363913199/500000000000000000:ℚ) (20913088013990,20935810783942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (39270731245458,39521379905366), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39593857582967,39848087363389)⟩,⟨powerIntervalFromScaled (18353004871702617/10000000000000000:ℚ) (24310496981061,24342304018692), powerIntervalFromScaled (955570047764663199/500000000000000000:ℚ) (25794109813720,25830110029442)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (34800505087101,35002942114908), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35084621696940,35290046047359)⟩,⟨powerIntervalFromScaled (1370775372230192653/1000000000000000000:ℚ) (15862681856529,15873457947978), powerIntervalFromScaled (143793459271766927/100000000000000000:ℚ) (17012436123501,17025746773794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126041336033/68526592000:ℚ) (37068567917047,37295149015374), powerIntervalFromScaled (47450902723/25697472000:ℚ) (37381890982166,37611859695803)⟩,⟨powerIntervalFromScaled (1597581655224792653/1000000000000000000:ℚ) (19845357570518,19865387852675), powerIntervalFromScaled (167011595756206927/100000000000000000:ℚ) (21177274375035,21200675919375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39593857582967,39848087363389), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39918400620391,40176239705368)⟩,⟨powerIntervalFromScaled (1850110621816792653/1000000000000000000:ℚ) (24598030393508,24630639900547), powerIntervalFromScaled (192655395851856927/100000000000000000:ℚ) (26099026882523,26135904743372)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35084621696940,35290046047359), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35369974318811,35578409872516)⟩,⟨powerIntervalFromScaled (690757997351392851/500000000000000000:ℚ) (16044844364186,16056014046927), powerIntervalFromScaled (1449199146920823361/1000000000000000000:ℚ) (17207762300153,17221515145894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47450902723/25697472000:ℚ) (37381890982166,37611859695803), powerIntervalFromScaled (381090435469/205579776000:ℚ) (37696625076521,37930009091954)⟩,⟨powerIntervalFromScaled (805621461612692851/500000000000000000:ℚ) (20094115945358,20114766108592), powerIntervalFromScaled (1684359068864623361/1000000000000000000:ℚ) (21442012715092,21466099330797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39918400620391,40176239705368), powerIntervalFromScaled (392860663373/205579776000:ℚ) (40244361164829,40505837809351)⟩,⟨powerIntervalFromScaled (932446943523942851/500000000000000000:ℚ) (24886106835036,24919525302099), powerIntervalFromScaled (1941941940604323361/1000000000000000000:ℚ) (26404560660628,26442323216271)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35369974318811,35578409872516), powerIntervalFromScaled (371355150683/205579776000:ℚ) (35656563651433,35868034350095)⟩,⟨powerIntervalFromScaled (278442293807542583/200000000000000000:ℚ) (16226893867556,16238459945349), powerIntervalFromScaled (58416763235147029/40000000000000000:ℚ) (17403014762128,17417212905479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381090435469/205579776000:ℚ) (37696625076521,37930009091954), powerIntervalFromScaled (63762274859/34263296000:ℚ) (38012771025726,38249598101778)⟩,⟨powerIntervalFromScaled (324975308961742583/200000000000000000:ℚ) (20343346327776,20364622105383), powerIntervalFromScaled (67943018241879029/40000000000000000:ℚ) (21707289867882,21732067787647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (40244361164829,40505837809351), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40571740020782,40836882550595)⟩,⟨powerIntervalFromScaled (375930030727902583/200000000000000000:ℚ) (25174713448983,25208947300688), powerIntervalFromScaled (78292156037147029/40000000000000000:ℚ) (26710697849771,26749352081809)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (35656563651433,35868034350095), powerIntervalFromScaled (29819712757/16446382080:ℚ) (35944390391298,36158920237417)⟩,⟨powerIntervalFromScaled (43839426770079749/31250000000000000:ℚ) (16408817071582,16420782279131), powerIntervalFromScaled (1471594243533026617/1000000000000000000:ℚ) (17598179661454,17612826132354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63762274859/34263296000:ℚ) (38012771025726,38249598101778), powerIntervalFromScaled (22591580167/12092928000:ℚ) (38330329652670,38570627620299)⟩,⟨powerIntervalFromScaled (25601287407372687/15625000000000000:ℚ) (20593036088730,20614943151919), powerIntervalFromScaled (1712764981821226617/1000000000000000000:ℚ) (21973092776189,21998568168556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40571740020782,40836882550595), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40900537990174,41169374801584)⟩,⟨powerIntervalFromScaled (29599676462147687/15625000000000000:ℚ) (25463837480145,25498893075265), powerIntervalFromScaled (1972639699949726617/1000000000000000000:ℚ) (27017425253025,27056978075124)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (35944390391298,36158920237417), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36233455232684,36451068289424)⟩,⟨powerIntervalFromScaled (1413466420149457883/1000000000000000000:ℚ) (16590600802617,16602967805860), powerIntervalFromScaled (1482724485156731389/1000000000000000000:ℚ) (17793243271455,17808341027893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22591580167/12092928000:ℚ) (38330329652670,38570627620299), powerIntervalFromScaled (96385019131/51394944000:ℚ) (38649301777532,38893098539627)⟩,⟨powerIntervalFromScaled (1652060346286657883/1000000000000000000:ℚ) (20843172706610,20865716664650), powerIntervalFromScaled (1726927510177031389/1000000000000000000:ℚ) (22239408489872,22265587459367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40900537990174,41169374801584), powerIntervalFromScaled (99327576107/51394944000:ℚ) (41230755872368,41503315432053)⟩,⟨powerIntervalFromScaled (1909081180037057883/1000000000000000000:ℚ) (25753466273067,25789349904681), powerIntervalFromScaled (1987949199419631389/1000000000000000000:ℚ) (27324729773117,27365188031144)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36233455232684,36451068289424), powerIntervalFromScaled (751057854043/411159552000:ℚ) (36523758867668,36744479258693)⟩,⟨powerIntervalFromScaled (1424025623395149687/1000000000000000000:ℚ) (16772232006519,16785003402920), powerIntervalFromScaled (746904828665822269/500000000000000000:ℚ) (17988191984876,18003743913170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96385019131/51394944000:ℚ) (38649301777532,38893098539627), powerIntervalFromScaled (129007763403/68526592000:ℚ) (38969688217806,39217011748986)⟩,⟨powerIntervalFromScaled (1665610277879949687/1000000000000000000:ℚ) (21093743765292,21116930165663), powerIntervalFromScaled (870531453180472269/500000000000000000:ℚ) (22506224163966,22533112751229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (41230755872368,41503315432053), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41562394464187,41838705308999)⟩,⟨powerIntervalFromScaled (1923755687363549687/1000000000000000000:ℚ) (26043587270381,26080305166030), powerIntervalFromScaled (1001616131181122269/500000000000000000:ℚ) (27632598410777,27673968882935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (36523758867668,36744479258693), powerIntervalFromScaled (376920185801/205579776000:ℚ) (36815301986143,37039153895454)⟩,⟨powerIntervalFromScaled (358634782850139691/250000000000000000:ℚ) (16953697746793,16966876065632), powerIntervalFromScaled (376212403231797323/250000000000000000:ℚ) (18183012312062,18199021227136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129007763403/68526592000:ℚ) (38969688217806,39217011748986), powerIntervalFromScaled (194253251947/102789888000:ℚ) (39291489788315,39542368134730)⟩,⟨powerIntervalFromScaled (419783016603589691/250000000000000000:ℚ) (21344736952245,21368571280794), powerIntervalFromScaled (438792759213697323/250000000000000000:ℚ) (22773527056813,22801131238738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41562394464187,41838705308999), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41895454559929,42175545296710)⟩,⟨powerIntervalFromScaled (484600672763114691/250000000000000000:ℚ) (26334188011190,26371746333026), powerIntervalFromScaled (504622188263197323/250000000000000000:ℚ) (27941018263152,27983307660118)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (36815301986143,37039153895454), powerIntervalFromScaled (756622889161/411159552000:ℚ) (37108085275836,37335092947609)⟩,⟨powerIntervalFromScaled (289001362070446087/200000000000000000:ℚ) (17134985202799,17148572905467), powerIntervalFromScaled (1515844206079816579/1000000000000000000:ℚ) (18377690879202,18394159524865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194253251947/102789888000:ℚ) (39291489788315,39542368134730), powerIntervalFromScaled (389989717579/205579776000:ℚ) (39614707301233,39869168580362)⟩,⟨powerIntervalFromScaled (338525118113886087/200000000000000000:ℚ) (21596140056704,21620627737793), powerIntervalFromScaled (1769251769355116579/1000000000000000000:ℚ) (23041304528262,23069630218130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41895454559929,42175545296710), powerIntervalFromScaled (401759945483/205579776000:ℚ) (42229936951385,42513836256773)⟩,⟨powerIntervalFromScaled (390604413546166087/200000000000000000:ℚ) (26625256129496,26663660974438), powerIntervalFromScaled (2033718536996216579/1000000000000000000:ℚ) (28249976522243,28293191487299)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (37108085275836,37335092947609), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (727714263791687231/500000000000000000:ℚ) (17316081668016,17330081148306), powerIntervalFromScaled (381698323043091537/250000000000000000:ℚ) (18572214426611,18589145475838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (389989717579/205579776000:ℚ) (39614707301233,39869168580362), powerIntervalFromScaled (2038921517/1070728000:ℚ) (39939341566102,40197413966560)⟩,⟨powerIntervalFromScaled (853045365061537231/500000000000000000:ℚ) (21847940967884,21873087364544), powerIntervalFromScaled (445826243188566537/250000000000000000:ℚ) (23309544037942,23338597085557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (42229936951385,42513836256773), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42565842427854,42853579048101)⟩,⟨powerIntervalFromScaled (983806847569137231/500000000000000000:ℚ) (26916779352662,26956036752547), powerIntervalFromScaled (512230370227091537/250000000000000000:ℚ) (28559460473415,28603607582591)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T3Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T3Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T3Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T3Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T3Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T3Pack4Fast.wy smallRowParametersB5T3Pack4Fast.wz smallRowParametersB5T3Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5054792273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4481304273129/8000000000000:ℚ)):ℝ)*|v|^p+(((25747/125000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5552116273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3848644273129/8000000000000:ℚ)):ℝ)*|v|^p+(((107219/500000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB5T2Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB5T3Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
