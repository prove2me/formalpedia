-- Prove2me | solution 1 for GlobalTheory.PieceCov.col_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:06.844165+00:00
-- url     : https://prove2.me/submissions/83a6cd54-63a9-40ce-9af2-65b5da9ca8b3

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_0f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsNeZeroForallNormLeOfCovolumeLe
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HeightFlagPieceTriangularFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.PieceCov
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.PieceCov
theorem _root_.solution {n : ℕ} {κ : Type} (φ : E →+* ℂ) (P : Matrix (Fin n) (Fin n) ℂ)
    (F : ℕ → Submodule (𝓞 E) (Fin n → E)) (k : ℕ) (e : κ → Fin n → E) (a : κ) (ha : e a ∈ F k) :
    (fun l => cm φ P e l a) ∈ locFlag φ P F k :=
  Submodule.subset_span ⟨e a, ha, rfl⟩
end GlobalTheory.PieceCov
