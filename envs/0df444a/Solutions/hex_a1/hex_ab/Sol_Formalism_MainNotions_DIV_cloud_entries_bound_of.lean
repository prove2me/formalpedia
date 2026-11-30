-- Prove2me | solution 1 for Formalism.MainNotions.DIV.cloud_entries_bound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:49:57.193294+00:00
-- url     : https://prove2.me/submissions/e39b1d15-041d-4967-b67a-6cb4c642150a

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_49.hex_d2.Thm_Formalism_MainNotions_DIV_sgR_cloud
import Theorems.hex_78.hex_ed.Thm_Formalism_MainNotions_DIV_kapW_big
import Theorems.hex_03.hex_c6.Thm_Formalism_MainNotions_DIV_r_cast
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (hK : DV.KapDef D) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
include P hK h1 h2
namespace Formalism.MainNotions.DIV
theorem _root_.solution (Cn : ℝ) (hCn : 1 ≤ Cn) (τ : D.what₂.Tau) (i : Fin D.R.r) (hi : i.1 < D.R.k - 1) :
    -(Cn * ((D.R.r : ℝ) + D.R.t)) ≤ (DV.kapW D j τ i : ℝ) - DV.wSz D j τ ∧
      (DV.kapW D j τ i : ℝ) - DV.wSz D j τ ≤ L.Sc + Cn * ((D.R.r : ℝ) + D.R.t) := by
  have hp : (D.R.sigW j).1 = D.R.k + j - 1 := rfl
  rw [kapW_big D hK j h1 h2 τ i (by omega), sgR_cloud D τ i.1 hi]
  obtain ⟨v0, v1⟩ := L.cloud_v τ ⟨i.1, hi⟩
  have c1 : (i.1 : ℝ) + 2 ≤ D.R.k := by exact_mod_cast (by omega : i.1 + 2 ≤ D.R.k)
  have c2 : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have c3 : (j : ℝ) ≤ D.R.m := by exact_mod_cast h2
  have c4 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have c5 : (0 : ℝ) ≤ (D.R.t : ℝ) := Nat.cast_nonneg _
  have hX : (D.R.r : ℝ) + D.R.t ≤ Cn * ((D.R.r : ℝ) + D.R.t) :=
    le_mul_of_one_le_left (by positivity) hCn
  rw [r_cast] at hX ⊢
  constructor <;> linarith
end Formalism.MainNotions.DIV
