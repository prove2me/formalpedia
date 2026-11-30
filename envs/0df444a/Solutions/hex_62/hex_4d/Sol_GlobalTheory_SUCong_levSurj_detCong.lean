-- Prove2me | solution 1 for GlobalTheory.SUCong.levSurj_detCong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:40:50.791441+00:00
-- url     : https://prove2.me/submissions/f6cb5297-703b-41c1-b7cc-870dd4d21f37

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_5d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceLiftLieElementStatement
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormHasUnitVectorStatement
import Definitions.hex_b0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruencePrescribedDetStatement
import Definitions.hex_f5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapSurjectiveSkew

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong
namespace GlobalTheory.SUCong
theorem _root_.solution : ∀ {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n R)
    (p t : R) (k : ℕ), 1 ≤ k → M.trace = p * t → ∃ s, (1 + p ^ k • M).det = 1 + p ^ (k + 1) * s := by
  intro R _ n _ _ M p t k hk hM
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ⟨t + (det (1 + (Polynomial.X : Polynomial R) • M.map Polynomial.C)).divX.divX.eval (p ^ (j + 1)) * p ^ j, ?_⟩
  rw [det_one_add_smul, hM]; ring
end GlobalTheory.SUCong
