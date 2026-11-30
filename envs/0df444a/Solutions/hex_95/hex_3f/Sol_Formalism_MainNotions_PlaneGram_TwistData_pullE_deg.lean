-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.TwistData.pullE_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T11:32:07.328277+00:00
-- url     : https://prove2.me/submissions/bca5b8cc-07f5-414c-be19-b75f0edc30f5

import Definitions.hex_4e.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SubstitutionXFirstEmbedding
import Definitions.hex_ca.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_MonomialMemPolKSg
import Theorems.hex_e0.hex_f3.Thm_Formalism_MainNotions_PlaneGram_TwistData_ldeg_pullE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.TwistData
variable {K : Type} [Field K] (D : TwistData K) (j : Fin D.J)
namespace Formalism.MainNotions.PlaneGram.TwistData
theorem _root_.solution (ζ : D.EM) (h : D.PreE j ζ) (k : Fin (D.nB j + D.r)) :
    ldeg (D.pullE j ζ) k = D.dO (D.eA j k) := by
  rw [ldeg_pullE]
  cases k using Fin.addCases with
  | left a =>
    have hseg : D.seg (D.eB j a) = j := (Finset.mem_filter.mp ((D.LLj j).equivFin.symm a).2).2
    rw [first_embedding_castAdd, h.1 _ hseg]
    simp only [eA, dO, Fin.addCases_left, Sum.elim_inl]
  | right m =>
    rw [first_embedding_natAdd, h.2.1]
    simp only [eA, dO, Fin.addCases_right, Sum.elim_inr]
end Formalism.MainNotions.PlaneGram.TwistData
