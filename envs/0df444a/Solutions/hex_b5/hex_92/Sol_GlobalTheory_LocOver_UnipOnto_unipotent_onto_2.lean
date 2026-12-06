-- Prove2me | solution 2 for GlobalTheory.LocOver.UnipOnto.unipotent_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:45:31.75054+00:00
-- url     : https://prove2.me/submissions/de7b637c-ef87-46d6-ada1-e2dd469ce22f

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Theorems.hex_48.hex_b5.Thm_GlobalTheory_LocOver_UnipOnto_N_eq
import Theorems.hex_9d.hex_b5.Thm_GlobalTheory_LocOver_UnipOnto_tri_of_mem
import Theorems.hex_63.hex_c6.Thm_GlobalTheory_LocOver_UnipOnto_NU_mem
import Theorems.hex_9f.hex_56.Thm_GlobalTheory_LocOver_UnipOnto_onto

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
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.UnipOnto
namespace GlobalTheory.LocOver.UnipOnto
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E]
    [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type}
    [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ Fr : FrameD H r, Fr.T ≠ 0 →
    (∀ n, n ∈ Fr.N ↔ n ∈ NU H Fr.f) ∧ (∀ n ∈ Fr.N, Tri E Fr.f fun b => n (Fr.f b)) ∧
      ∀ g : Fin (r + 1) → V, Tri E Fr.f g → ∃ n ∈ Fr.N, g = fun b => n (Fr.f b) := by
  intro F _ _ _ E _ _ _ _ M hOK V _ _ H r Fr hT
  haveI := hOK.char0
  refine ⟨fun n => by rw [N_eq]; exact Iff.rfl, fun n hn => ?_, fun g hg => ?_⟩
  · rw [N_eq] at hn
    exact tri_of_mem _ _ (NU_mem Fr hn)
  · obtain ⟨n, hn, h⟩ := onto Fr hT g hg
    exact ⟨n, by rw [N_eq]; exact hn, h⟩
end GlobalTheory.LocOver.UnipOnto
