-- Prove2me | solution 1 for UpperTheory.Gal.CertificateRingHomMap.wop_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:49.613154+00:00
-- url     : https://prove2.me/submissions/2edeed1e-2ef8-4d98-bd1a-d637948d22c2

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_36.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MapWopWmap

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
theorem _root_.solution (T : J → A) (s t : List J →₀ F) : wop T (s + t) = wop T s + wop T t :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
end UpperTheory.Gal.CertificateRingHomMap
