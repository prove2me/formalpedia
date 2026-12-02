-- Prove2me | solution 1 for UpperTheory.Gal.CertificateRingHomMap.wop_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:40:17.9067+00:00
-- url     : https://prove2.me/submissions/6bc8b440-f587-4c11-9ced-39276b030146

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_36.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MapWopWmap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Gal UpperTheory.Gal.CertificateRingHomMap
open Module
universe u v
variable {F A J : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
namespace UpperTheory.Gal.CertificateRingHomMap
theorem _root_.solution (T : J → A) (w : List J) (c : F) : wop T (Finsupp.single w c) = c • (w.map T).prod :=
  Finsupp.sum_single_index (zero_smul _ _)
end UpperTheory.Gal.CertificateRingHomMap
