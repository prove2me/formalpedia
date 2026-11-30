-- Prove2me | solution 1 for GlobalTheory.RayZeta.IsRayValue.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:59:18.130197+00:00
-- url     : https://prove2.me/submissions/9b052fe0-1779-469b-abc3-ac9143380d78

import Mathlib
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Theorems.hex_fd.hex_8f.Thm_GlobalTheory_RayZeta_IsRayValue_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes
open GlobalTheory GlobalTheory.RayZeta
variable {K : Type} [Field K] [NumberField K] {𝔣 : Ideal (𝓞 K)}
namespace GlobalTheory.RayZeta
namespace IsRayValue
theorem _root_.solution {ε : Ideal (𝓞 K) → ℚ} {k : ℕ} {r r' : ℚ} (hk : 1 ≤ k) (h : IsRayValue 𝔣 ε k r)
    (h' : IsRayValue 𝔣 ε k r') : r = r' := by
  obtain ⟨L, hL, e⟩ := h'
  have := h.eq hk hL
  rw [e] at this
  exact_mod_cast this.symm
end IsRayValue
end GlobalTheory.RayZeta
