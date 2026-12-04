-- Prove2me | solution 1 for GlobalTheory.LocOver.UnipLevi.pres_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:20:23.043571+00:00
-- url     : https://prove2.me/submissions/3f2a60dc-bb11-4c90-8c3b-5eed327c383b

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeFrameUnipotent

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
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.UnipLevi
open GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
  (Fr : FrameD H r) (L : Submodule M.L.O (H.Wb Fr.f))
variable {Fr L}
variable (Fr L)
variable {Fr L}
namespace GlobalTheory.LocOver.UnipLevi
theorem _root_.solution (g : V →ₗ[E] V) (h : ∀ v ∈ Gen Fr L, g v ∈ Fr.LamStd L) :
    ∀ v ∈ Fr.LamStd L, g v ∈ Fr.LamStd L := by
  have : Fr.LamStd L ≤ (Fr.LamStd L).comap (g.restrictScalars M.L.O) :=
    Submodule.span_le.2 fun v hv => h v hv
  exact fun v hv => this hv
end GlobalTheory.LocOver.UnipLevi
