-- Prove2me | solution 1 for CrystallineSemistableComparison.isUnit_of_isU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:09:04.222711+00:00
-- url     : https://prove2.me/submissions/8014e23b-ea78-4c0c-bebe-1eeb11af6bc8

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_47.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_Imports
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison
theorem _root_.solution {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Injective f) {a : A}
    (h : ∃ y ∈ f.range, f a * y = 1) : IsUnit a := by
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := h
  have h1 : a * c = 1 := hf (by rw [map_mul, hc, map_one])
  exact ⟨⟨a, c, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
end CrystallineSemistableComparison
