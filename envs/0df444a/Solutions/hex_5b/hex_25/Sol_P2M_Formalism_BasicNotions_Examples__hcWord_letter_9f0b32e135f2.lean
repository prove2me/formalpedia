-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__hcWord_letter_9f0b32e135f2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:17:59.728958+00:00
-- url     : https://prove2.me/submissions/9632215e-7d76-42fc-a835-4e1717ca447c

import Definitions.hex_90.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwistRecordRowDimensionZero
import Definitions.hex_78.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_CodeRecordDiscriminantLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain
variable {R : Ranks} (h : HCParam R) (n : ℕ)
  (hgap : ∀ (l : ℕ) (hl : l + 1 < R.k - 1), h.v ⟨l, by omega⟩ - h.v ⟨l + 1, hl⟩ = 4 * (n : ℚ))
  (hlet : ∀ (l : ℕ) (hl : l < R.k - 2), h.u ⟨l + 1, by omega⟩ = h.v ⟨l, by omega⟩ - 1 / 2)
  (hn : 0 < n) (a : Fin (R.k - 2) → Bool)
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (l : ℕ) (hl : l < R.k - 2) :
    (hcWord h n hgap hlet hn a).u ⟨l + 1, by omega⟩ =
      (hcWord h n hgap hlet hn a).v ⟨l, by omega⟩ - 1 / 2 - (if a ⟨l, hl⟩ then (n : ℚ) else 0) := by
  show hcLet h n a ⟨l + 1, _⟩ = h.v ⟨l, _⟩ - 1 / 2 - _
  rw [hcLet_mid h n a l hl, hlet l hl]
end Formalism.BasicNotions.Examples₂
