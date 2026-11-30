-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_ArchWhittakerC_PW_integrable_of_continuous__c3c9a19335e4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:46:18.101142+00:00
-- url     : https://prove2.me/submissions/a87a3a7e-01bf-4f35-a935-dff464838a22

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.PW
open Matrix MeasureTheory Complex Finset Polynomial
namespace GroundTheory.Automorphic.ArchWhittakerC.PW
theorem _root_.solution {f : U2 → ℝ} (hf : Continuous f) : Integrable f μK :=
  (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable μK
end GroundTheory.Automorphic.ArchWhittakerC.PW
