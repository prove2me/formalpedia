-- Prove2me | solution 2 for PositivityTheory.RL.Up.Co.exists_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:45:46.208201+00:00
-- url     : https://prove2.me/submissions/61ab6158-a2b6-467c-8358-3f92c5e07445

import Mathlib
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_75.hex_bb.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieB
import Definitions.hex_76.hex_c2.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieD
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_dc.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieE
import Theorems.hex_ed.hex_54.Thm_PositivityTheory_RL_Up_at_pt
import Theorems.hex_5f.hex_ed.Thm_PositivityTheory_RL_Up_evI_pt
import Theorems.hex_5d.hex_2c.Thm_PositivityTheory_RL_Up_Co_pPart_vec
import Theorems.hex_ea.hex_da.Thm_PositivityTheory_RL_Up_Co_qPart_vec
import Theorems.hex_78.hex_93.Thm_PositivityTheory_RL_Up_Co_vec_ext
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical RealInnerProductSpace Real SchwartzMap
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealWeil Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open PositivityTheory.RL.Up.Co
variable {l : Type} [Fintype l] (c : Co F κ l)
namespace PositivityTheory.RL.Up.Co
theorem _root_.solution (w : l ⊕ l → ℝ) : ∃ p : (κ → AF F) × (κ → AF F), At (evI F) p ∧ c.vec p = w := by
  refine ⟨(SeminormBoundRestriction.pt (c.e1.symm (pPart w)) 0, SeminormBoundRestriction.pt (c.e2.symm (qPart w)) 0),
    fun a ha => Prod.ext (at_pt _ a ha) (at_pt _ a ha), vec_ext ?_ ?_⟩
  · rw [pPart_vec, evI_pt, ContinuousLinearEquiv.apply_symm_apply]
  · rw [qPart_vec, evI_pt, LinearEquiv.apply_symm_apply]
end PositivityTheory.RL.Up.Co
