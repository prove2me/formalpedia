-- Prove2me | solution 1 for GlobalTheory.LocOver.SameDC.X_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:37:06.694682+00:00
-- url     : https://prove2.me/submissions/cb74c7fe-619d-481c-83ca-e8487629c04a

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFrames
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_a6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumOfTermReadOnLattice
import Definitions.hex_4c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermsSameDoubleCosetSameDatum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.SameDC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
namespace GlobalTheory.LocOver.SameDC
theorem _root_.solution (k : V ≃ₗ[E] V) {r : ℕ} (f : Fin (r + 1) → V) :
    H.X (fun b => k (f b)) = (H.X f).map (k : V →ₗ[E] V) := by
  unfold HermSp.X
  rw [Submodule.map_span, ← Set.range_comp]
  rfl
end GlobalTheory.LocOver.SameDC
