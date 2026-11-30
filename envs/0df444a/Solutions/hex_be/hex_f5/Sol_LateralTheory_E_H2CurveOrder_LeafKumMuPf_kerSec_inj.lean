-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumMuPf.kerSec_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:51:50.111477+00:00
-- url     : https://prove2.me/submissions/253b92e5-b8a6-4fd2-9c4b-ac1b46e29654

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_e0.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.H2CurveOrder.LeafKumMuPf
theorem _root_.solution {F G : Shv R} (φ : F ⟶ G) (U : Scheme.{0}) :
    Function.Injective (Sec.map (kernel.ι φ) (U := U)) := by
  have hm : Mono ((evU U).map (kernel.ι φ)) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 hm
end LateralTheory.E.H2CurveOrder.LeafKumMuPf
