-- Prove2me | solution 1 for GlobalTheory.T.weyl_denominator_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:05:11.545143+00:00
-- url     : https://prove2.me/submissions/2ea70216-c335-478f-bfed-0a7b18d1cf27

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylDenominatorProduct
import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_1c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylDenominatorProductStatement
import Theorems.hex_da.hex_2d.Thm_GlobalTheory_CompanionTheory_CoefId_prod_one_add_div_mul_prod_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (z : Fin n → ℂ), (∀ a, z a ≠ 0) → (∏ a, ∏ b, (1 + z a / z b)) * (∏ a, z a) ^ (n - 1) = 2 ^ n * (∏ p ∈ prs n, (z p.1 + z p.2)) ^ 2 := by
  first | exact @GlobalTheory.CompanionTheory.CoefId.prod_one_add_div_mul_prod_pow | exact GlobalTheory.CompanionTheory.CoefId.prod_one_add_div_mul_prod_pow | (intros; apply GlobalTheory.CompanionTheory.CoefId.prod_one_add_div_mul_prod_pow <;> assumption)
end _root_.GlobalTheory.T
