-- Prove2me | solution 1 for CrystallineSemistableComparison.fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:34:32.463149+00:00
-- url     : https://prove2.me/submissions/437424c5-f411-483a-af15-459a6eae0458

import Mathlib
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_55.hex_29.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsPhi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
attribute [instance] PerC.ringC PerC.fieldK
variable {R : Per l K}
attribute [instance] Iso.ab Iso.md
variable (G : Model l K → Prop) (C : PerC R) (I : Iso l K C.K₀)
namespace CrystallineSemistableComparison
theorem _root_.solution : FactorisationSpanProperty := by
  intro l _ K R G C I D β β₁ F M hM a j
  have := F.fin M hM j
  obtain ⟨w, hw, h⟩ := F.fac a hM j (Module.finBasis _ _)
  exact ⟨F.k, _, w, hw, fun x => ⟨_, fun s => ⟨_, rfl⟩, h x⟩⟩
end CrystallineSemistableComparison
