-- Prove2me | solution 1 for P2M_GlobalTheory_EtC_GmStep_KillColim___map_0f61c05116e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:56:44.335683+00:00
-- url     : https://prove2.me/submissions/0f079452-5088-4295-b426-e206c97ac2ac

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
theorem _root_.solution {t u : Finset S} (h : t ⟶ u) (p : LaurentPolynomial (Algebra.adjoin A (t : Set S))) :
    laurentMap (Algebra.adjoin A (u : Set S)).val.toRingHom (((diag A S).map h).hom p) =
      ((cocone A S).ι.app t).hom p := by
  show ((diag A S).map h ≫ (cocone A S).ι.app u).hom p = _
  rw [(cocone A S).w]
end GlobalTheory.EtC.GmStep.KillColim
