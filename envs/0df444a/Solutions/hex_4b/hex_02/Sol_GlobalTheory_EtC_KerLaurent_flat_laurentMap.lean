-- Prove2me | solution 1 for GlobalTheory.EtC.KerLaurent.flat_laurentMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:19:04.355669+00:00
-- url     : https://prove2.me/submissions/7962a5af-aa9a-474e-8881-25d5efed5015

import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_8e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSurjectionCechDescentTateTwist
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyNegativeVanishingDegreeZeroStatement
import Definitions.hex_44.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicPropertiesStatement
import Definitions.hex_7f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyOneCechCocycleOfPullbackZeroStatement
import Definitions.hex_da.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainCoboundaryOfClassZeroStatement
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_f1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYonedaStatement
import Definitions.hex_e4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroLaurentSurjectiveStatement
import Definitions.hex_3f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterUnitActionProduct
import Theorems.hex_3d.hex_97.Thm_GlobalTheory_EtC_GmPhiNat_laurentMap_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Simplicial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KerLaurent
namespace GlobalTheory.EtC.KerLaurent
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (laurentMap f).comp (flat R) = (flat S).comp (laurentMap f) := by
  change ((laurentMap f).comp LaurentPolynomial.C).comp (ev1 R) = LaurentPolynomial.C.comp ((ev1 S).comp (laurentMap f))
  rw [GmPhiNat.laurentMap_C, laurentPolynomialEvalAtOne_comp_mapRingHom]
  rfl
end GlobalTheory.EtC.KerLaurent
