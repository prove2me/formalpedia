-- Prove2me | solution 1 for O3.anchorScaleCap_dominates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:43.861802+00:00
-- url     : https://prove2.me/submissions/89a2742f-f444-4322-b8d9-3def143a1cc2

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_15.hex_ca.Def_O3_Anchor

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {M₀ L : ℝ} (hM₀ : 0 < M₀) :
    L ≤ anchorScale M₀ (anchorScaleCap M₀ L hM₀) := by
  exact Nat.find_spec (exists_anchor_scale_ge (L := L) hM₀)
end O3
