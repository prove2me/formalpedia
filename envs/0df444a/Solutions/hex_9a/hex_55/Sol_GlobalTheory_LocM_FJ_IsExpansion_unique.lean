-- Prove2me | solution 1 for GlobalTheory.LocM.FJ.IsExpansion.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:17:54.1263+00:00
-- url     : https://prove2.me/submissions/01bbe803-3a33-4fa7-ab97-db431b8a7a28

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite
import Theorems.hex_54.hex_9a.Thm_GlobalTheory_LocM_FJ_IsFat_exists_isolates
import Theorems.hex_b4.hex_7b.Thm_GlobalTheory_LocM_FJ_IsExpansion_coeff_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
namespace IsExpansion
theorem _root_.solution [Module.Finite ℤ L] {c c' : Module.Dual ℤ L → K} (hc : IsExpansion P Val c)
    (hc' : IsExpansion P Val c') (h : IsFat P) (hne : P.Nonempty) (hV : ∀ γ ∈ P, ∃ r, Val γ r) : c = c' := by
  funext χ
  by_cases hχ : Nonneg P χ
  · obtain ⟨γ, hγ⟩ := h.exists_isolates hne hχ
    obtain ⟨r, hr⟩ := hV γ hγ.1
    exact (hc.coeff_eq hγ hr).symm.trans (hc'.coeff_eq hγ hr)
  · rw [of_not_not fun h0 => hχ (hc.1 χ h0), of_not_not fun h0 => hχ (hc'.1 χ h0)]
end IsExpansion
end GlobalTheory.LocM.FJ
