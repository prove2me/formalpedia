-- Prove2me | solution 1 for GlobalTheory.PairOrbit.of_emb_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:05:29.661228+00:00
-- url     : https://prove2.me/submissions/fdf5f5ff-3f23-42e9-b9a9-98b629306ee0

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_59.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSumEqTsumPairOrbits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.PairOrbit
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
omit [NumberField E]
namespace GlobalTheory.PairOrbit
theorem _root_.solution (γ : GL (Fin j) E) (g : MatInf E j) (w : InfinitePlace E) :
    Matrix.of ((emb γ * g) w) = (γ : Matrix (Fin j) (Fin j) E).map w.embedding * Matrix.of (g w) := rfl
end GlobalTheory.PairOrbit
