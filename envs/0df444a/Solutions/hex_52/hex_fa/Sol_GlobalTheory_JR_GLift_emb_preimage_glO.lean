-- Prove2me | solution 1 for GlobalTheory.JR.GLift.emb_preimage_glO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T18:19:55.769012+00:00
-- url     : https://prove2.me/submissions/22de5cc1-1067-4369-b4ab-f9cdd858c1ea

import Mathlib
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormMulApplyLeOne
import Definitions.hex_81.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PreimageDiagOneGeneralLinearEmbeddingIntegralGLS
import Theorems.hex_e6.hex_7f.Thm_GlobalTheory_JR_GLift_embHom_apply_cc
import Theorems.hex_c1.hex_e7.Thm_GlobalTheory_JR_GLift_embHom_apply_cl
import Theorems.hex_9c.hex_25.Thm_GlobalTheory_JR_GLift_embHom_apply_lc
import Theorems.hex_9f.hex_fe.Thm_GlobalTheory_JR_GLift_embHom_apply_ll
import Theorems.hex_f4.hex_66.Thm_GlobalTheory_JR_GLift_coe_emb
import Theorems.hex_fb.hex_ec.Thm_GlobalTheory_JR_GLift_coe_emb_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.GLift
namespace GlobalTheory.JR.GLift
theorem _root_.solution : ∀ (F : Type) [NormedField F] (r : ℕ),
    ⇑(GlobalTheory.JR.Step.emb r F) ⁻¹' glO (r + 1) F = glO r F := by
  intro F _ r
  ext g
  simp only [Set.mem_preimage, glO, Set.mem_setOf_eq, coe_emb, coe_emb_inv]
  constructor
  · intro h i j
    have := h (Fin.castSucc i) (Fin.castSucc j)
    rwa [embHom_apply_cc, embHom_apply_cc] at this
  · intro h i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [embHom_apply_ll]
    · simp [embHom_apply_lc]
    · simp [embHom_apply_cl]
    · rw [embHom_apply_cc, embHom_apply_cc]; exact h i j
end GlobalTheory.JR.GLift
