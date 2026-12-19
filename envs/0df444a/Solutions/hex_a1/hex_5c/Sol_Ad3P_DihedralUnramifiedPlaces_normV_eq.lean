-- Prove2me | solution 1 for Ad3P.DihedralUnramifiedPlaces.normV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T19:30:46.478875+00:00
-- url     : https://prove2.me/submissions/6f9799ee-7cc1-4963-9fb0-9f914e399702

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_6e.hex_d8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_ToIdeleSq
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GroundTheory.Global GroundTheory.LocalField
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar)
open Ad3P Ad3P.DihedralUnramifiedPlaces
namespace Ad3P.DihedralUnramifiedPlaces
theorem _root_.solution (v : Ad3.Pl) : Formalism.ConjugateSelfDual.normV v = Ad3.pOf v := by
  rw [Formalism.ConjugateSelfDual.normV, Ad3.pOf, Ideal.absNorm_apply, Submodule.cardQuot_apply]
end Ad3P.DihedralUnramifiedPlaces
