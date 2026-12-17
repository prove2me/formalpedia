-- Prove2me | solution 1 for GlobalTheory.BadPt.FrobSpan.absFrob_rigOfOmega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:36:11.740994+00:00
-- url     : https://prove2.me/submissions/b4dc7520-2f7e-428d-a675-69e7e51b9f1f

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_8f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRangeStatement
import Definitions.hex_32.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaInjectiveSaturationStatement
import Definitions.hex_4d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorExtensionSurjectiveFieldStatement
import Definitions.hex_0b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleWeilPairingIntegralExtension
import Theorems.hex_14.hex_fb.Thm_GlobalTheory_PDivGroup_SemiHom_rig_rigOfOmega
import Theorems.hex_09.hex_b2.Thm_GlobalTheory_PDivGroup_rigExtMap_relFrob_comp_rigOfOmega
import Theorems.hex_08.hex_21.Thm_GlobalTheory_PDivGroup_rigExtMap_relFrob_rig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.BadPt GlobalTheory.BadPt.FrobSpan
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S] {G H L : PDivGroup p R}
namespace GlobalTheory.BadPt.FrobSpan
theorem _root_.solution (h : (p : R) = 0) (w : G.omega) : (absFrob h G).rig (G.rigOfOmega w) = 0 := by
  rw [← rigExtMap_relFrob_rig, SemiHom.rig_rigOfOmega]
  exact LinearMap.congr_fun (rigExtMap_relFrob_comp_rigOfOmega h G) _
end GlobalTheory.BadPt.FrobSpan
