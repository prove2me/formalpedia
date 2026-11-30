-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.gset_ne_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:52:46.929803+00:00
-- url     : https://prove2.me/submissions/006cd17f-bf89-4d0c-91c7-8df9773e070b

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_d4.hex_12.Thm_Formalism_MainNotions_TwistedPlaces_k_ge_five


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (P : ParameterChoice' D L) : ∀ l ∈ gset D, l ≠ 2 := by
  obtain ⟨Y, hY1, -, -, hY4⟩ := P.g_Y
  have hk := k_ge_five D
  have hb := one_le_b L
  have h8 : (2 : ℝ) < ((D.R.k : ℝ) * L.sc.b) ^ 8 := by
    have : (5 : ℝ) ≤ (D.R.k : ℝ) * L.sc.b := by nlinarith
    have : (5 : ℝ) ^ 8 ≤ ((D.R.k : ℝ) * L.sc.b) ^ 8 := by gcongr
    linarith
  intro l hl h2
  unfold gset at hl
  have hg : ∀ i, (2 : ℝ) < D.host.g i := fun i => by linarith [(hY4 i).1]
  rcases Finset.mem_insert.1 hl with h | h
  · have := hg 0; rw [← h, h2] at this; norm_num at this
  · have := hg 1; rw [← Finset.mem_singleton.1 h, h2] at this; norm_num at this
end Formalism.MainNotions.TwistedPlaces
