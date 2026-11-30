-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.le_of_scaleBy_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:53:28.033553+00:00
-- url     : https://prove2.me/submissions/26e31b8a-1c96-4726-9ab1-7a55148e8c66

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
import Theorems.hex_c0.hex_e4.Thm_GlobalTheory_MinusculeCosetsProof_mem_scaleBy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinusculeCosetsProof
open Matrix IsLocalRing GlobalTheory.IndefiniteRowSideFullHecke.LatticeCosetUniformizer
variable {O F : Type} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
namespace GlobalTheory.MinusculeCosetsProof
theorem _root_.solution {a : O} (ha : algebraMap O F a ≠ 0) {L L' : Submodule O (Fin n → F)}
    (h : scaleBy O a L ≤ scaleBy O a L') : L ≤ L' := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := (mem_scaleBy a L' _).1 (h ((mem_scaleBy a L _).2 ⟨x, hx, rfl⟩))
  have : y = x := by
    funext i
    have := congrFun hxy i
    simp only [Pi.smul_apply, Algebra.smul_def] at this
    exact mul_left_cancel₀ ha this
  exact this ▸ hy
end GlobalTheory.MinusculeCosetsProof
