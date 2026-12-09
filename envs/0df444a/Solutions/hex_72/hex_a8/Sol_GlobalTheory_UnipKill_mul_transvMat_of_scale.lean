-- Prove2me | solution 1 for GlobalTheory.UnipKill.mul_transvMat_of_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:41:04.748199+00:00
-- url     : https://prove2.me/submissions/1b275fc4-9746-410c-8f92-bd0005d4c074

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_50.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsometryConjTransvectionScale
import Theorems.hex_2f.hex_c8.Thm_GlobalTheory_UnipKill_mul_rk1_self_of_scale
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_b6.hex_d0.Thm_GlobalTheory_UnipKill_transvMat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
open ReciprocityTheory.ChartRestriction.G.FD NumberField
namespace GlobalTheory.UnipKill
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
    (G g : Matrix (Fin N) (Fin N) E) (ξ : Fin N → E) (ε : E), IsIsom G g → g.mulVec ξ = ε • ξ →
    cc ε = ε → ε ≠ 0 → ∀ α : E, g * transvMat G ξ α = transvMat G ξ (ε ^ 2 * α) * g := by
  intro E _ _ _ N G g ξ ε hg hξ hc h0 α
  rw [transvMat_eq, transvMat_eq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm,
    smul_mul_assoc, mul_rk1_self_of_scale G g ξ ε hg hξ hc h0, smul_smul, mul_comm α]
end GlobalTheory.UnipKill
