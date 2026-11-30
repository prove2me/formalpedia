-- Prove2me | solution 1 for GlobalTheory.Published.DSExistsRecordModel.isHCParam_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:17:46.460479+00:00
-- url     : https://prove2.me/submissions/1381f1b7-7575-4785-9e6e-5fa0a0f95db6

import Mathlib
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_24.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LowestRankThree_f0832d4281715cd2
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_d0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDefinite_9b8e3915dac6f7ef
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ae.hex_9c.Thm_GlobalTheory_Published_DSExistsModel_integral_of_isDS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta
noncomputable section
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DSExistsRecordModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Published.DSExistsRecordModel
theorem _root_.solution {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : Formalism.IndefR.Mult.DSModel V S)
    (τ : D.what₂.Tau) : Formalism.QuantumDeterminants.IsHCParam (M.lam τ) :=
  ⟨(M.enum τ).1, DSExistsModel.integral_of_isDS (M.ε τ) (M.lam τ) (M.σ τ) (M.ds τ)⟩
end GlobalTheory.Published.DSExistsRecordModel
