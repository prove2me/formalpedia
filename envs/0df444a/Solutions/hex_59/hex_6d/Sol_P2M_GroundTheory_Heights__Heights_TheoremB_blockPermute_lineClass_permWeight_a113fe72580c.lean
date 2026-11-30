-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_blockPermute_lineClass_permWeight_a113fe72580c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:11.584532+00:00
-- url     : https://prove2.me/submissions/edf374a6-74db-480d-b628-97bc72bf3f5b

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_77.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PDegAntisym
import Theorems.hex_55.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_blockPermute_lamDotX_permWeight_d952c85db57a
import Theorems.hex_34.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
import Theorems.hex_37.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (d : IndexData) (w : Fin d.f → Equiv.Perm (Fin d.N))
    (u : Idx d → ℚ) :
    RestTerms.blockPermute d.f d.N w (lineClass d (permWeight d w u)) = lineClass d u := by
  simp only [lineClass, map_neg, blockPermute_lamDotX_permWeight]
end GroundTheory.Heights₂.Heights.TheoremB
