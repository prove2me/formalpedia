-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.isPatternGroup_cellUnipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:43:21.59813+00:00
-- url     : https://prove2.me/submissions/fce8fc46-761d-41d5-a473-8cf7c4fc61a0

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_85.hex_d7.Thm_GroundTheory_Automorphic_Parabolic_isPatternGroup_unipotentRadical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set MeasureTheory Cartan
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution :
    IsPatternGroup (F := F) (T := fun i j => γ i < γ j ∧ ¬ β (w j) < β (w i))
      (cellUnipotent F β γ w) := by
  intro g
  constructor
  · rintro ⟨hN, hP⟩ i j hij
    by_cases h : γ i < γ j
    · have hβ : β (w j) < β (w i) := by
        by_contra hβ
        exact hij ⟨h, hβ⟩
      rw [hP hβ, one_apply_ne]
      rintro rfl
      exact lt_irrefl _ hβ
    · exact (isPatternGroup_unipotentRadical g).1 hN i j h
  · intro h
    refine ⟨(isPatternGroup_unipotentRadical g).2 fun i j hij => h i j fun hT => hij hT.1,
      fun i j hij => ?_⟩
    show (g : Matrix (Fin n) (Fin n) F) i j = 0
    rw [h i j fun hT => hT.2 hij, one_apply_ne]
    rintro rfl
    exact lt_irrefl _ hij
end GroundTheory.Automorphic.Parabolic
