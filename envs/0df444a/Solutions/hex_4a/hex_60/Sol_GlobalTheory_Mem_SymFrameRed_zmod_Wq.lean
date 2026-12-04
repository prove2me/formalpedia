-- Prove2me | solution 1 for GlobalTheory.Mem.SymFrameRed.zmod_Wq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:35.931482+00:00
-- url     : https://prove2.me/submissions/ce649f18-f3b4-4045-89f2-d05b4c366bf4

import Mathlib
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemUnipSymBc
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_5b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFrameReducesToBasisModPlace
import Theorems.hex_7f.hex_e5.Thm_GlobalTheory_Mem_SymFrameRed_g_Wq
import Theorems.hex_07.hex_0e.Thm_P2M_Formalism_L2_SG_Pf_KppRedW_Wq_mul__a41cba08a241


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SymFrameRed
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
  Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.AllRowsRho Formalism.L2.SG.Pf.KppFrameW
variable {D : D7}
namespace GlobalTheory.Mem.SymFrameRed
theorem _root_.solution (X : HidaSetting D) (kv : Σ k : Fin 2, D.nd.PlG k) {c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F}
    (hc : ZMod' X.B.I X.B.g c) : c ∈ Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := by
  obtain ⟨t, ht, rfl⟩ := hc
  exact Wq_mul' (g_Wq X kv) ht
end GlobalTheory.Mem.SymFrameRed
