-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InvPickKP.invPick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:26:34.861965+00:00
-- url     : https://prove2.me/submissions/ea7e2363-771c-48f2-829f-9c63c5ce7005

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_eb.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEvaluationOfMemAdjoin
import Definitions.hex_5f.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPickReal
import Theorems.hex_62.hex_24.Thm_GlobalTheory_CompanionTheory_InvPickKP_evalCartan_toCartan
import Theorems.hex_d7.hex_98.Thm_GlobalTheory_CompanionTheory_InvPickKP_invKP_toKP
import Theorems.hex_76.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_comm
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_8c.hex_9b.Thm_GlobalTheory_CompanionTheory_RealMult_Lift_AdFam_comm
import Theorems.hex_ae.hex_4c.Thm_GlobalTheory_CompanionTheory_RealMult_Lift_liftInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InvPickKP
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.RealMult (Pair2 Inv2 ev2)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.InvPickKP
theorem _root_.solution : InvPick := by
  intro n lam lev V _ _ E1 E2 hA μ v w hv hw hv0 hx
  obtain ⟨a, ha, hav⟩ := GlobalTheory.CompanionTheory.RealMult.Lift.liftInv n V E1 E2 ⟨hA.gl1, hA.gl2, hA.comm⟩ hA.unitK hA.locFin
    μ v w hv0 hv hw hx
  exact ⟨toKP a, invKP_toKP ha, by rw [evalCartan_toCartan, hav]⟩
end GlobalTheory.CompanionTheory.InvPickKP
