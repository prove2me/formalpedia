-- Prove2me | solution 1 for GlobalTheory.T.compact_part_diagonal_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:40:19.953702+00:00
-- url     : https://prove2.me/submissions/18b2176d-e57e-4f09-98fa-ab9139a8885f

import Mathlib
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactPartDiagonalMap
import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_45.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactPartDiagonalMapStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_b5.Thm_GlobalTheory_CompanionTheory_CptDiag_cptPart_diag
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (Z : Subgroup H), cptPart (Z.map ((MonoidHom.id H).prod (MonoidHom.id H))) = (cptPart Z).map ((MonoidHom.id H).prod (MonoidHom.id H)) := by
  first | exact @GlobalTheory.CompanionTheory.CptDiag.cptPart_diag | exact GlobalTheory.CompanionTheory.CptDiag.cptPart_diag | (intros; apply GlobalTheory.CompanionTheory.CptDiag.cptPart_diag <;> assumption)
end _root_.GlobalTheory.T
