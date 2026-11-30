-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TwResExt.res_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:38:00.185265+00:00
-- url     : https://prove2.me/submissions/6056d2db-d8f8-46c4-a3aa-8af4d01c12a2

import Definitions.hex_76.hex_f8.Def_Development_EtaleCohomology_TateTwists_EtaleTwistResolutionUniversalExtension
import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle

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
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleSheafInjectiveResolutionProperties := by
  intro R _ F
  refine ⟨?_, fun n => ?_, ?_, ?_, rfl⟩
  · exact inferInstanceAs ((injectiveResolution F).cochainComplex.IsKInjective)
  · exact inferInstanceAs (Injective ((injectiveResolution F).cochainComplex.X n))
  · exact inferInstanceAs ((injectiveResolution F).cochainComplex.IsStrictlyGE 0)
  · exact inferInstanceAs (QuasiIso (injectiveResolution F).ι')
end LateralTheory.EtaleFoundations.TwResExt
