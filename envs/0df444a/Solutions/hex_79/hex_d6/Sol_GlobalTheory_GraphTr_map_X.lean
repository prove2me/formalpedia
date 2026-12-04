-- Prove2me | solution 1 for GlobalTheory.GraphTr.map_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:05:30.377244+00:00
-- url     : https://prove2.me/submissions/7fdb426b-2a54-4f4b-9d59-56518c845b14

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Definitions.hex_49.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalThetaGraphRationalIsometryMovedLattice
import Theorems.hex_10.hex_6e.Thm_GlobalTheory_GraphTr_X_eq
import Theorems.hex_44.hex_63.Thm_GlobalTheory_GraphTr_rat_span_eq
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.GraphTr
variable {D : D7}
namespace GlobalTheory.GraphTr
theorem _root_.solution (Z : LocDat D) (p : PlF D) (σ : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (gσ : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p) (hE : Ext p σ gσ) (f f0 : Fin (D.R.rS + 1) → (VS D).V)
    (U : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E) (hU : IsUpUni U)
    (hσ : ∀ b, σ (f b) = ∑ a, U a b • f0 a) :
    ((locH Z p).X (scaled Z p f)).map (gσ : Vp D p →ₗ[(D.s.atP p).Ep] Vp D p) =
      (locH Z p).X (scaled Z p f0) := by
  rw [X_eq, X_eq, Submodule.map_span, Set.image_image, ← rat_span_eq σ f f0 U hU hσ, Submodule.map_coe,
    Set.image_image]
  congr 1
  apply Set.image_congr
  intro x _
  exact hE x
end GlobalTheory.GraphTr
