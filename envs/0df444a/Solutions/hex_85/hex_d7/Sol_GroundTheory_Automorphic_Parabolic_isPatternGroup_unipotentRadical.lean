-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.isPatternGroup_unipotentRadical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:58:00.958125+00:00
-- url     : https://prove2.me/submissions/0fb2f8f9-88e9-45ad-b146-fbc1b8710197

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_09.hex_78.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical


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
    IsPatternGroup (F := F) (T := fun i j => γ i < γ j) (unipotentRadical F n γ) := by
  intro g
  rw [mem_unipotentRadical]
  constructor
  · rintro ⟨hP, h1⟩ i j hij
    rcases lt_trichotomy (γ i) (γ j) with h | h | h
    · exact absurd h hij
    · exact h1 i j h
    · rw [hP h, one_apply_ne]
      rintro rfl
      exact lt_irrefl _ h
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hij => h i j (by omega)⟩
    show (g : Matrix (Fin n) (Fin n) F) i j = 0
    rw [h i j (by omega), one_apply_ne]
    rintro rfl
    exact lt_irrefl _ hij
end GroundTheory.Automorphic.Parabolic
