-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierTop.placeTie_ePl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:15:20.579002+00:00
-- url     : https://prove2.me/submissions/4ae8697f-0f0e-4097-b7ed-55aa3cae5f23

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions
open Formalism.MainNotions.S (Point ptMat ptEntry)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierTop
open Formalism.L2.SG.RealObj
namespace Formalism.L2.SG.Pf.CarrierTop
theorem _root_.solution {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (x : InfinitePlace D.host.E) :
    InfinitePlace.mk ((X.B.I.φ (X.pl.symm ((Formalism.L2.Geo.Rec.StarEmbeddingNorm.ePl D).symm x))).comp X.ιE.symm.toRingHom) = x := by
  have h : (X.B.I.φ (X.pl.symm ((Formalism.L2.Geo.Rec.StarEmbeddingNorm.ePl D).symm x))).comp X.ιE.symm.toRingHom =
      Formalism.BasicNotions.DV.tauEmb D ((Formalism.L2.Geo.Rec.StarEmbeddingNorm.ePl D).symm x) := by
    ext y
    show X.B.I.φ _ (X.ιE.symm y) = _
    rw [X.φ_eq, Equiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    rfl
  rw [h]
  exact (Formalism.L2.Geo.Rec.StarEmbeddingNorm.ePl D).apply_symm_apply x
end Formalism.L2.SG.Pf.CarrierTop
