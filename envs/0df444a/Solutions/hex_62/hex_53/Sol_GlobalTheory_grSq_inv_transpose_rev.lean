-- Prove2me | solution 1 for GlobalTheory.grSq_inv_transpose_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:06:39.19274+00:00
-- url     : https://prove2.me/submissions/de44bba5-dae5-41f3-aad5-9fab65d3de07

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_6c.hex_52.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TendstoCutWt
import Definitions.hex_46.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSqInverseTransposeRev
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_57.hex_ac.Thm_GlobalTheory_ShFam_MetsTest_grSq_dual_rev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ), M.PosDef → ∀ i : Fin n,
    GlobalTheory.GradedNorm.grSq ((M⁻¹)ᵀ.submatrix Fin.rev Fin.rev) (Fin.rev i) = (GlobalTheory.GradedNorm.grSq M i)⁻¹ := by
  intro n M h i
  have := GlobalTheory.ShFam.MetsTest.grSq_dual_rev h (Fin.rev i)
  rwa [Fin.rev_rev] at this
end GlobalTheory
