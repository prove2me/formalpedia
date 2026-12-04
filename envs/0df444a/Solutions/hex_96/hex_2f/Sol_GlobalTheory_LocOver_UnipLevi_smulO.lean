-- Prove2me | solution 1 for GlobalTheory.LocOver.UnipLevi.smulO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:59:39.93904+00:00
-- url     : https://prove2.me/submissions/07b2e812-4e0b-4c38-b0bd-326a0edbeb79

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
namespace GlobalTheory.LocOver.UnipLevi
theorem _root_.solution {c : E} (hc : c ∈ M.L.O) {v : V} (hv : v ∈ Fr.LamStd L) : c • v ∈ Fr.LamStd L :=
  (Fr.LamStd L).smul_mem (⟨c, hc⟩ : M.L.O) hv
end GlobalTheory.LocOver.UnipLevi
