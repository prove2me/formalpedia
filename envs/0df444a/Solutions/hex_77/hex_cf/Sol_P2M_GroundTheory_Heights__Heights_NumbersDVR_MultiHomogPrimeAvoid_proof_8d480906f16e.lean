-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeAvoid_proof_8d480906f16e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:29:22.493128+00:00
-- url     : https://prove2.me/submissions/71a89b88-b6dc-4a07-a9bb-36f5100b413f

import Mathlib
import Definitions.hex_2a.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpLocRingFracCut
import Definitions.hex_c4.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_RelevantMinimalOfDivCycleNeZero
import Definitions.hex_1e.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMultiHomogPrimeAvoid
import Theorems.hex_73.hex_45.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_form_avoid_primes_f8b11e5baf19


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
universe u
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace MultiHomogPrimeAvoid
theorem _root_.solution : MultiHomogPrimeAvoid.Statement.{u} := by
  intro R _ K _ _ ι S hfin hS
  obtain ⟨e, L, hL, he, hLS⟩ := exists_form_avoid_primes hfin.toFinset
    (fun W hW => hS W (hfin.mem_toFinset.mp hW)) (fun _ => 1)
  exact ⟨e, L, hL, fun k => he k, fun Q hQ => hLS Q (hfin.mem_toFinset.mpr hQ)⟩
end MultiHomogPrimeAvoid
end GroundTheory.Heights₂.Heights.NumbersDVR
