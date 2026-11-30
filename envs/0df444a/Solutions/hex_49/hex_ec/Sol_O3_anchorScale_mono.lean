-- Prove2me | solution 1 for O3.anchorScale_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:21:24.742673+00:00
-- url     : https://prove2.me/submissions/b2bb0a0a-44e9-4a74-9ab6-55850f552612

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_15.hex_ca.Def_O3_Anchor

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {i j : ℕ} (hij : i ≤ j) :
    anchorScale M₀ i ≤ anchorScale M₀ j := by
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) hM₀
end O3
