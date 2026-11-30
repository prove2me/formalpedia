-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.valNN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:47:29.103847+00:00
-- url     : https://prove2.me/submissions/081382c0-c9ba-4f1d-bc4e-b9752de06709

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained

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
theorem _root_.solution : StatValNN := by
  intro ℓ hℓ s n i j hs hij
  have hl2 : (2 : ℚ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hD : (0 : ℚ) < (ℓ : ℚ) - 1 := by linarith
  have hP : (1 : ℚ) ≤ (ℓ : ℚ) ^ (s + n - 1) := one_le_pow₀ (by linarith)
  have hPD : (1 : ℚ) ≤ (ℓ : ℚ) ^ (s + n - 1) * ((ℓ : ℚ) - 1) := by nlinarith
  constructor
  · have hq : (i : ℚ) + j = ℓ * (ℓ : ℚ) ^ (s + n - 1) := by
      have : s + n = (s + n - 1) + 1 := by omega
      rw [this, pow_succ] at hij
      have h' : ((i + j : ℕ) : ℚ) = ((ℓ ^ (s + n - 1) * ℓ : ℕ) : ℚ) := by rw [hij]
      push_cast at h'
      linarith
    have h1 : (ℓ : ℚ) / ((ℓ : ℚ) - 1) =
        ((i : ℚ) + j) / ((ℓ : ℚ) ^ (s + n - 1) * ((ℓ : ℚ) - 1)) := by
      rw [hq]; field_simp
    rw [h1, add_div]
    have : (i : ℚ) / ((ℓ : ℚ) ^ (s + n - 1) * ((ℓ : ℚ) - 1)) ≤ i :=
      div_le_self (by positivity) hPD
    linarith
  · apply lt_min
    · have : 1 / ((ℓ : ℚ) - 1) ≤ 1 := by rw [div_le_one hD]; linarith
      linarith
    · exact div_lt_div_of_pos_right (by linarith) hD
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
