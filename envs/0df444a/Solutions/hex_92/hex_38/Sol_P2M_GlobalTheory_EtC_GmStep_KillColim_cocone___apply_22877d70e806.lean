-- Prove2me | solution 1 for P2M_GlobalTheory_EtC_GmStep_KillColim_cocone___apply_22877d70e806
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:56:47.530779+00:00
-- url     : https://prove2.me/submissions/98427671-3511-44a8-a060-bc7e72a249dd

import Mathlib
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_e9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralStrictHenselianAcyclicFinitary
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentClassVanishesFinitelyGeneratedSubalgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep GlobalTheory.EtC.GmStep.KillColim
variable (A S : Type) [CommRing A] [CommRing S] [Algebra A S]
namespace GlobalTheory.EtC.GmStep.KillColim
theorem _root_.solution (t : Finset S) (p) :
    ((cocone A S).ι.app t).hom p = laurentMap (Algebra.adjoin A (t : Set S)).val.toRingHom p := rfl
end GlobalTheory.EtC.GmStep.KillColim
