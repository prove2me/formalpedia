-- Prove2me | solution 1 for GlobalTheory.HeckeExtend.AtInf.mem_CE_of_atInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:03:18.624486+00:00
-- url     : https://prove2.me/submissions/d195f6e3-c062-4188-937d-014c3c00a4b4

import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTensorCongruenceOfSupportedAtInfinity
import Theorems.hex_d5.hex_bb.Thm_GlobalTheory_HeckeExtend_AtInf_uInf_add_uFin
import Theorems.hex_5c.hex_dc.Thm_GlobalTheory_HeckeExtend_AtInf_evI_uFin
import Theorems.hex_ca.hex_71.Thm_GlobalTheory_HeckeExtend_AtInf_uInf_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
noncomputable section
open GlobalTheory GlobalTheory.HeckeExtend GlobalTheory.HeckeExtend.AtInf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HeckeExtend.AtInf
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ), 0 < N →
    ∀ w : AF F ⊗[F] E, At (evI F) w → w ∈ CE F E N := by
  intro F E _ _ _ _ _ N hN w hw
  have h0 : uFin F • w = 0 := hw (uFin F) evI_uFin
  have : w = uInf F • w := by
    conv_lhs => rw [← one_smul (AF F) w, ← uInf_add_uFin, add_smul, h0, add_zero]
  rw [this]
  exact uInf_smul_mem N hN w
end GlobalTheory.HeckeExtend.AtInf
