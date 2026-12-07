-- Prove2me | solution 2 for GlobalTheory.ChainOnto.parOfVal_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:21:59.127479+00:00
-- url     : https://prove2.me/submissions/eecee861-d696-4d99-9568-c5dcfa254ec9

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_49.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainEigenPartHasHeckeParametersStatement
import Definitions.hex_6a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StageCuspFormValueMemFullSphericalHeckeEigenpartStatement
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeParametersOfElementFromOneNonzeroValue
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_db.hex_55.Thm_GlobalTheory_T_stageCuspFormValue_mem_fullSphericalHecke_eigenpart
import Theorems.hex_8f.hex_9d.Thm_GlobalTheory_T_thetaChain_eigenPart_has_heckeParameters


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ChainOnto
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → ∀ D : D7, MetEx D → LevFacts D → ParOfVal D := by
  intro hP D hM hL c hc j hj s hs x w B hv hf
  obtain ⟨e, he⟩ := GlobalTheory.T.stageCuspFormValue_mem_fullSphericalHecke_eigenpart hP D hM hL c hc j hj s hs x w B hv hf
  exact (GlobalTheory.T.thetaChain_eigenPart_has_heckeParameters hP D c hc j hj s hs x e he).2 w B hv hf
end GlobalTheory.ChainOnto
