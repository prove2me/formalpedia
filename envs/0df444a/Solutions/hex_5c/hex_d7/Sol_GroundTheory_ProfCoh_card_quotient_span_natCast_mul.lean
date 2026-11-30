-- Prove2me | solution 1 for GroundTheory.ProfCoh.card_quotient_span_natCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:59:23.253294+00:00
-- url     : https://prove2.me/submissions/f4202c3d-f4e2-430e-a07d-5973a7680056

import Mathlib
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_69.hex_93.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCount
import Theorems.hex_7c.hex_dc.Thm_GroundTheory_ProfCoh_card_quotient_span_mul
import Theorems.hex_f2.hex_80.Thm_GroundTheory_ProfCoh_natCast_integer_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open GroundTheory.LocalField ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GroundTheory.ProfCoh
theorem _root_.solution {m n : ℕ} (hm : (m : K) ≠ 0) (hn : (n : K) ≠ 0) :
    Nat.card (𝒪[K] ⧸ Ideal.span {((m * n : ℕ) : 𝒪[K])}) =
      Nat.card (𝒪[K] ⧸ Ideal.span {(m : 𝒪[K])}) * Nat.card (𝒪[K] ⧸ Ideal.span {(n : 𝒪[K])}) := by
  rw [Nat.cast_mul]
  exact card_quotient_span_mul (natCast_integer_ne_zero hm) (natCast_integer_ne_zero hn)
end GroundTheory.ProfCoh
