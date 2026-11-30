-- Prove2me | solution 1 for LateralTheory.E.LeafInclDescendPf.LeafInclDescend_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:13:44.743837+00:00
-- url     : https://prove2.me/submissions/75810675-0fc2-450f-ac81-b5d234cbb9f1

import Definitions.hex_74.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjGluePf
import Definitions.hex_1a.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclDescendPf
import Theorems.hex_34.hex_ef.Thm_LateralTheory_E_LeafInclDescendPf_bcLift_isPullback
import Theorems.hex_7f.hex_9a.Thm_LateralTheory_E_LeafObjGluePf_fp_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf
open LateralTheory LateralTheory.E LateralTheory.E.LeafInclDescendPf
namespace LateralTheory.E.LeafInclDescendPf
theorem _root_.solution (hP : LeafInclPiece) : LeafInclDescend := by
  intro k _ Ω _ _ X f hf U V R hR ⟨DU, qU, vU, hqU, pU⟩ ⟨DV, qV, vV, hqV, pV⟩ ⟨DW, qW, vW, hqW, pW⟩
  obtain ⟨R1, h1, hR1, H1⟩ := hP k Ω f hf U (U ⊓ V) inf_le_left R hR DU DW qU qW vU vW hqU hqW pU pW
  obtain ⟨R2, h2, hR2, H2⟩ := hP k Ω f hf V (U ⊓ V) inf_le_right R hR DV DW qV qW vV vW hqV hqW pV pW
  have hle : R ≤ R1 ⊔ R2 := h1.trans le_sup_left
  obtain ⟨φU, oU, sU, cU⟩ := H1 (R1 ⊔ R2) hle le_sup_left
  obtain ⟨φV, oV, sV, cV⟩ := H2 (R1 ⊔ R2) hle le_sup_right
  exact ⟨R1 ⊔ R2, hle, hR1.sup hR2, _, _, _, pullback.snd qU (incl hle), pullback.snd qV (incl hle),
    pullback.snd qW (incl hle), bcLift hle pU.w, bcLift hle pV.w, bcLift hle pW.w, φU, φV,
    fp_snd _ _ hqU, fp_snd _ _ hqV, fp_snd _ _ hqW, oU, oV, sU, sV,
    bcLift_isPullback hle pU, bcLift_isPullback hle pV, bcLift_isPullback hle pW, cU, cV⟩
end LateralTheory.E.LeafInclDescendPf
