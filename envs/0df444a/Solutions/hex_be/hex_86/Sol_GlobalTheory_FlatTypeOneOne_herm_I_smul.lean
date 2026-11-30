-- Prove2me | solution 1 for GlobalTheory.FlatTypeOneOne.herm_I_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:45:00.847637+00:00
-- url     : https://prove2.me/submissions/622d1525-78ac-4a84-9a91-3a059d1e399b

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FlatTypeOneOne
namespace GlobalTheory.FlatTypeOneOne
theorem _root_.solution {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (v w : Fin g → ℂ) :
    herm τ (Complex.I • v) (Complex.I • w) = herm τ v w := by
  simp only [herm, Matrix.smul_vecMul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc]; simp [Complex.conj_I]
end GlobalTheory.FlatTypeOneOne
