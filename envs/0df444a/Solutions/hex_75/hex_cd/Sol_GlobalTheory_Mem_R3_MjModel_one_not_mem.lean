-- Prove2me | solution 1 for GlobalTheory.Mem.R3.MjModel.one_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:23:18.092117+00:00
-- url     : https://prove2.me/submissions/17db8fb8-b7ac-4d2a-98b7-31e7f5a2301c

import Mathlib
import Definitions.hex_14.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MapSeqIndAll
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingOneApplyDivThree
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.MjModel
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace GlobalTheory.Mem.R3.MjModel
theorem _root_.solution : (fun _ => 1 : Fin 1 → ℚ) ∉ (seq1 1).L := by
  show (fun _ => 1 : Fin 1 → ℚ) ∉ twoLat
  intro h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  have h1 : (a : ℚ) * 2 = 1 := congrFun ha 0
  obtain ⟨z, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective a
  rw [Rat.ringOfIntegersEquiv_symm_apply_coe] at h1
  have h2 : z * 2 = 1 := by exact_mod_cast h1
  omega
end GlobalTheory.Mem.R3.MjModel
