-- Prove2me | solution 1 for GlobalTheory.Mem.SymFrameRed.scal_of_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:42:08.528504+00:00
-- url     : https://prove2.me/submissions/b317d7da-87b3-4b7a-ba8d-3a4e7207d87f

import Mathlib
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemUnipSymBc
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_5b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFrameReducesToBasisModPlace
import Theorems.hex_4a.hex_d8.Thm_GlobalTheory_Mem_SymFrameRed_wLf_eq
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Mem_SymFrameRed_zmod_Wq
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_fc.hex_6c.Thm_Formalism_L2_SG_Pf_KppRedW_Wq_mul
import Theorems.hex_a7.hex_21.Thm_Formalism_L2_SG_Pf_KppRedW_hhat_Lq_right
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
theorem _root_.solution (X : HidaSetting D) (kv : Σ k : Fin 2, D.nd.PlG k) {s : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F}
    (hs : s ∈ IntAf X.B.I.F X.B.I.E) (h : s • X.z0 ∈ wLf X (D.naut.plGw kv.1 kv.2)) :
    s ∈ Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := by
  rw [wLf_eq] at h
  have hz : X.z0 ∈ X.B.I.Lf := X.vectorsInLattice.2.1
  have h1 := hhat_Lq_right hz h
  rw [DictLat.hhat_smul_right] at h1
  have h2 : hhat X.B.I X.z0 X.z0 + 1 ∈ Wq X.B.I (wB X (D.naut.plGw kv.1 kv.2)) := zmod_Wq X kv X.formsAtZero.1
  have h3 := Wq_mul h2 hs
  have e : s = s * (hhat X.B.I X.z0 X.z0 + 1) - s * hhat X.B.I X.z0 X.z0 := by ring
  rw [e]
  exact sub_mem h3 h1
end GlobalTheory.Mem.SymFrameRed
