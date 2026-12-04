-- Prove2me | solution 1 for GlobalTheory.LocM.FJ.coefSet_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:43:04.754382+00:00
-- url     : https://prove2.me/submissions/26bac490-296f-4c08-9c7c-6e34c91882aa

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
variable {L L' : Type} [AddCommGroup L] [AddCommGroup L'] {K : Type} [NormedField K]
variable {P : Set L} {Val : L → LaurentSeries K → Prop} {χ : Module.Dual ℤ L}
namespace GlobalTheory.LocM.FJ
theorem _root_.solution {B : ℝ} (h : ∀ γ ∈ P, ∀ r, Val γ r → ∀ n, ‖r.coeff n‖ ≤ B) : ∀ x ∈ coefSet P Val χ, x ≤ B := by
  rintro _ ⟨γ, r, hγ, hr, rfl⟩
  exact h γ hγ.1 r hr _
end GlobalTheory.LocM.FJ
