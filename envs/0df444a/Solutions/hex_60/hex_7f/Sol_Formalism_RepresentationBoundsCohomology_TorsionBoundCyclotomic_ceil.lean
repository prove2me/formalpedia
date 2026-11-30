-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.ceil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:38:34.722472+00:00
-- url     : https://prove2.me/submissions/76d06e8d-f888-402d-bc9b-06eeb991b57c

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Theorems.hex_b2.hex_67.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_ceilE_spec
import Theorems.hex_eb.hex_64.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_ceilE_le_floor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatCeil := by
  intro ℓ hℓ e
  obtain ⟨d, rfl⟩ : ∃ d, ℓ = d + 2 := ⟨ℓ - 2, by have := hℓ.two_le; omega⟩
  have hD : (((d + 2 : ℕ) : ℚ) - 1) = ((d + 1 : ℕ) : ℚ) := by push_cast; ring
  have hpos : (0 : ℚ) < ((d + 1 : ℕ) : ℚ) := by positivity
  obtain ⟨h1, h2⟩ := ceilE_spec d e
  refine ⟨?_, ?_, ceilE_le_floor d e⟩
  · rw [hD, div_le_iff₀ hpos]; exact_mod_cast h1
  · rw [hD, ← sub_lt_iff_lt_add, lt_div_iff₀ hpos]
    have : ((ceilE (d + 2) e * (d + 1) : ℕ) : ℚ) < ((e + (d + 1) : ℕ) : ℚ) := by exact_mod_cast h2
    push_cast at this ⊢
    linarith
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
