-- Prove2me | solution 1 for Hlawka310.exclude_310_triple_collision
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:50:55.397634+00:00
-- url     : https://prove2.me/submissions/6a04989f-adeb-46bd-ada0-dbe02884fcd0

import Definitions.hex_2f.hex_03.Def_Hlawka310ClippedReplayCore
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Theorems.hex_d2.hex_a4.Thm_Hlawka310_triple_collision_171_replay
import Theorems.hex_05.hex_24.Thm_Hlawka310_triple_collision_bundle_129_153_107_148
import Theorems.hex_8c.hex_35.Thm_Hlawka310_triple_collision_bundle_4_8
import Theorems.hex_56.hex_40.Thm_Hlawka310_triple_collision_bundle_84_42
import Theorems.hex_30.hex_d5.Thm_Hlawka310_triple_collision_bundle_86_63_6
import Theorems.hex_8f.hex_ee.Thm_Hlawka310_triple_collision_bundle_2_62_106
import Theorems.hex_cc.hex_31.Thm_Hlawka310_triple_collision_bundle_105_3_43_0
import Theorems.hex_c9.hex_6e.Thm_Hlawka310_triple_collision_bundle_5_1_83_85_41_64
import Theorems.hex_a4.hex_26.Thm_Hlawka310_triple_collision_bundle_127_7_130_44_126_150
import Theorems.hex_c6.hex_57.Thm_Hlawka310_triple_collision_bundle_152_174_178_45_65_66
import Theorems.hex_41.hex_2f.Thm_Hlawka310_triple_collision_bundle_87_88_108_109_128_131
import Theorems.hex_f3.hex_80.Thm_Hlawka310_triple_collision_bundle_149_151_154_172_173_175
import Theorems.hex_5c.hex_1a.Thm_Hlawka310_triple_collision_bundle_176_177

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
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


/-- The `p`-norm is invariant under negation. -/
@[simp]
theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i


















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




theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel
theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel
theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel








end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)





end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure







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





theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000











theorem rawFrame_weaken_cap {p k A B : ℝ} {X : Matrix3} (hX : RawFrame p k A X)
    (h : A≤B) : RawFrame p k B X :=
  ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap.trans h,hX.linear_failure⟩



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false




theorem frame310_order {a p : ℝ} (aPositive : 0<a) (h : a≤p) :
    frame310K a≤frame310K p ∧ frame310Q p≤frame310Q a := by
  have inv := one_div_le_one_div_of_le aPositive h
  unfold frame310K frame310Q affineFrameK affineScalarQ
  constructor <;> linarith only [inv]

/-- A left-endpoint replay frame keeps the same ordered chart and its true physical deficit. -/
theorem orderedChart_at_frame310_left {a p d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p (frame310K a) (3*frame310Q a) d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have compared := frame310_order (by linarith only [ha]) hap
  refine ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp chart.raw compared.1) ?_,
    chart.permutation,chart.main,chart.ordered⟩
  linarith only [compared.2]

theorem orderedChart_at_frame310_of_constants {a p k A d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p) (hk : k≤frame310K a) (hA : 3*frame310Q a≤A)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p k A d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have localChart := orderedChart_at_frame310_left ha hap chart
  exact ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp localChart.raw hk) hA,
    localChart.permutation,localChart.main,localChart.ordered⟩


end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.MiddlePrimal
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

private def tripleCollision310Indices : List (Fin 409) :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 41, 42, 43, 44, 45, 62, 63, 64, 65, 66, 83, 84, 85, 86, 87, 88, 105, 106, 107, 108, 109, 126, 127, 128, 129, 130, 131, 148, 149, 150, 151, 152, 153, 154, 171, 172, 173, 174, 175, 176, 177, 178]

private theorem tripleCollision310_mem (i : Fin 409)
    (h01 : (representativePattern i).1 0 0 = (representativePattern i).1 1 0)
    (h02 : (representativePattern i).1 0 0 = (representativePattern i).1 2 0) :
    i ∈ tripleCollision310Indices := by
  have cover : ∀ j : Fin 409,
      (representativePattern j).1 0 0 = (representativePattern j).1 1 0 →
      (representativePattern j).1 0 0 = (representativePattern j).1 2 0 →
      j ∈ tripleCollision310Indices := by decide +kernel
  exact cover i h01 h02

private theorem publicTripleRoot : ∀ p K : ℝ, (31/10:ℝ)≤p → p≤16/5 →
    ∀ i : Fin 409, (HlawkaSchatten.MiddlePrimal.representativePattern i).1 0 0=(HlawkaSchatten.MiddlePrimal.representativePattern i).1 1 0 →
      (HlawkaSchatten.MiddlePrimal.representativePattern i).1 0 0=(HlawkaSchatten.MiddlePrimal.representativePattern i).1 2 0 →
      ∀ X : HlawkaSchatten.DiagonalCutoff4.Matrix3,
        HlawkaSchatten.DiagonalCutoff4.OrderedChart p (HlawkaSchatten.MiddlePrimal.frame310K p) (3*HlawkaSchatten.MiddlePrimal.frame310Q p) (877/1250) X
          (HlawkaSchatten.MiddlePrimal.representativePattern i).1 (HlawkaSchatten.MiddlePrimal.representativePattern i).2 →
        HlawkaSchatten.DiagonalConstruction.tripleDeficit p K X<0 → HlawkaSchatten.MiddlePrimal.SmallRowCutAt p K → False := by
  intro p K hpL hpU i h01 h02 X chart failure cut
  have fixed := orderedChart_at_frame310_of_constants (a := 31/10)
    (k := (((112769/100000:ℚ):ℝ))) (A := (((1204569/500000:ℚ):ℝ))) le_rfl hpL
    (by norm_num [frame310K, affineFrameK]) (by norm_num [frame310Q, affineScalarQ]) chart
  rw [show (877/1250:ℝ) = (((877/1250:ℚ):ℝ)) by norm_num] at fixed
  have hi := tripleCollision310_mem i h01 h02
  simp only [tripleCollision310Indices, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have shape : representativePattern 0 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![true,true,true],![true,true,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_105_3_43_0.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 1 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,true],![true,true,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_5_1_83_85_41_64.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 2 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,true],![true,false,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_2_62_106.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 3 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,true],![true,true,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_105_3_43_0.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 4 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,true],![true,false,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_4_8.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 5 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,true],![false,true,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_5_1_83_85_41_64.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 6 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_86_63_6.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 7 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,true],![false,true,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_127_7_130_44_126_150.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 8 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_4_8.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 41 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![true,true,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_5_1_83_85_41_64.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 42 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_84_42.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 43 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_105_3_43_0.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 44 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_127_7_130_44_126_150.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 45 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_152_174_178_45_65_66.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 62 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![true,false,true],![true,false,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_2_62_106.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 63 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,false,true],![true,false,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_86_63_6.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 64 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,false,true],![true,false,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_5_1_83_85_41_64.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 65 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,false,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_152_174_178_45_65_66.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 66 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,false,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_152_174_178_45_65_66.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 83 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![true,false,false],![true,false,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_5_1_83_85_41_64.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 84 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![true,false,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_84_42.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 85 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,false,false],![true,true,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_5_1_83_85_41_64.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 86 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,false,false],![true,false,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_86_63_6.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 87 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,false,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_87_88_108_109_128_131.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 88 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_87_88_108_109_128_131.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 105 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![false,true,true],![false,true,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_105_3_43_0.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 106 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,true,true],![false,true,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_2_62_106.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 107 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,true,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_129_153_107_148.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 108 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,true,true],![false,true,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_87_88_108_109_128_131.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 109 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,true,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_87_88_108_109_128_131.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 126 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![false,true,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_127_7_130_44_126_150.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 127 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![false,true,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_127_7_130_44_126_150.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 128 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,true,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_87_88_108_109_128_131.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 129 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,true,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_129_153_107_148.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 130 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,true,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_127_7_130_44_126_150.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 131 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_87_88_108_109_128_131.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 148 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![false,false,true],![false,true,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_129_153_107_148.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 149 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![false,false,true],![false,true,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_149_151_154_172_173_175.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 150 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![false,false,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_127_7_130_44_126_150.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 151 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,false,true],![false,true,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_149_151_154_172_173_175.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 152 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,false,true],![false,false,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_152_174_178_45_65_66.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 153 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,false,true],![false,true,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_129_153_107_148.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 154 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,false,true],![false,false,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_149_151_154_172_173_175.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 171 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![false,false,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_171_replay p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 172 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![false,false,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_149_151_154_172_173_175.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 173 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![false,false,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_149_151_154_172_173_175.2.2.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 174 = (![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![false,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_152_174_178_45_65_66.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 175 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,false,false],![false,true,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_149_151_154_172_173_175.2.2.2.2.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 176 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,false,false],![false,false,true]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_176_177.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 177 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,false,false],![false,true,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_176_177.2 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed
  · have shape : representativePattern 178 = (![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,false,false],![false,false,false]]) := by decide +kernel
    apply Hlawka310.triple_collision_bundle_152_174_178_45_65_66.2.2.1 p K hpL hpU X ?_ failure cut
    simpa only [shape] using fixed

end HlawkaSchatten.MiddlePrimal

theorem solution :
  ∀ p K : ℝ, (31/10:ℝ)≤p → p≤16/5 →
    ∀ i : Fin 409, (HlawkaSchatten.MiddlePrimal.representativePattern i).1 0 0=(HlawkaSchatten.MiddlePrimal.representativePattern i).1 1 0 →
      (HlawkaSchatten.MiddlePrimal.representativePattern i).1 0 0=(HlawkaSchatten.MiddlePrimal.representativePattern i).1 2 0 →
      ∀ X : HlawkaSchatten.DiagonalCutoff4.Matrix3,
        HlawkaSchatten.DiagonalCutoff4.OrderedChart p (HlawkaSchatten.MiddlePrimal.frame310K p) (3*HlawkaSchatten.MiddlePrimal.frame310Q p) (877/1250) X
          (HlawkaSchatten.MiddlePrimal.representativePattern i).1 (HlawkaSchatten.MiddlePrimal.representativePattern i).2 →
        HlawkaSchatten.DiagonalConstruction.tripleDeficit p K X<0 → HlawkaSchatten.MiddlePrimal.SmallRowCutAt p K → False := HlawkaSchatten.MiddlePrimal.publicTripleRoot

#print axioms solution
