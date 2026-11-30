-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TwResExt.ext_hom_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:50:40.910442+00:00
-- url     : https://prove2.me/submissions/e39b776f-c69a-4b51-947d-2b476f2b9721

import Definitions.hex_76.hex_f8.Def_Development_EtaleCohomology_TateTwists_EtaleTwistResolutionUniversalExtension
import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
import Theorems.hex_f9.hex_6b.Thm_LateralTheory_EtaleFoundations_TwResExt_kinj_lift
import Theorems.hex_15.hex_5f.Thm_LateralTheory_EtaleFoundations_TwResExt_kinj_uniq
import Theorems.hex_7a.hex_01.Thm_LateralTheory_EtaleFoundations_TwResExt_homotopy_single_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwResExt
variable {C : Type*} [Category C] [Abelian C]
namespace LateralTheory.EtaleFoundations.TwResExt
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleKInjectiveExtensionAlongQuasiIsoFromSingle := by
  intro R _ F T I _ _ ε _
  refine ⟨fun a => ?_, fun m m' h => kinj_uniq ε m m' h⟩
  obtain ⟨m, ⟨hm⟩⟩ := kinj_lift ε a
  exact ⟨m, homotopy_single_eq _ _ hm⟩
end LateralTheory.EtaleFoundations.TwResExt
