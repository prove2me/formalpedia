-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.patCoord_patUnip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:19:30.497625+00:00
-- url     : https://prove2.me/submissions/10e4c2b9-bd39-41d0-abff-a59f0e9f4885

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Theorems.hex_15.hex_48.Thm_GroundTheory_Automorphic_Parabolic_ne_of_pat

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
variable (γ : Fin n → ℕ) (T : Fin n → Fin n → Prop) [DecidableRel T]
variable {γ T}
variable (hT : ∀ i j, T i j → γ i < γ j)
include hT
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (X : PatIdx T → F) : patCoord T (patUnip F hT X) = X := by
  funext p
  show (1 + patMat F T X) p.1.1 p.1.2 = X p
  rw [Matrix.add_apply, one_apply_ne (ne_of_pat hT p.2), patMat_apply_of_mem T p.2, zero_add]
end GroundTheory.Automorphic.Parabolic
