-- Prove2me | solution 1 for GlobalTheory.T.unitaryChar_eq_one_of_trivial_rational_splitPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:32.913221+00:00
-- url     : https://prove2.me/submissions/e6aa4834-2919-4343-9a74-a75de0d10af0

import Mathlib
import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_e3.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_UnitaryCharEqOneOfTrivialRationalSplitPlace
import Definitions.hex_f4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharEqOneOfTrivialRationalSplitPlace
import Theorems.hex_17.hex_02.Thm_PositivityTheory_ThKW_character_trivial_of_rational_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
      ∀ ν : Formalism.IndefR.DatumF.GAF σ J →* Circle, Continuous ν → (∀ γ ∈ Formalism.IndefR.DatumF.GQF σ J, ν γ = 1) →
        (∀ e, Formalism.IndefR.DatumF.IsSplitIdemF σ e → ∀ g, Formalism.IndefR.DatumF.SuppAtF σ e J g → ν g = 1) → ∀ g, ν g = 1 := by
  first | exact @PositivityTheory.ThKW.character_trivial_of_rational_split | exact PositivityTheory.ThKW.character_trivial_of_rational_split | (intros; apply PositivityTheory.ThKW.character_trivial_of_rational_split <;> assumption)
end _root_.GlobalTheory.T
