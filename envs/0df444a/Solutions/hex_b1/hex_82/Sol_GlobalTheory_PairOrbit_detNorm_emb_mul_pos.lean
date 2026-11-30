-- Prove2me | solution 1 for GlobalTheory.PairOrbit.detNorm_emb_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:21:06.625174+00:00
-- url     : https://prove2.me/submissions/42701437-a523-4c31-a799-9855ebe8b6cc

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_59.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSumEqTsumPairOrbits
import Theorems.hex_58.hex_20.Thm_GlobalTheory_PairOrbit_of_emb_mul
import Theorems.hex_73.hex_27.Thm_GlobalTheory_PairOrbit_det_map_ne_zero
import Theorems.hex_8c.hex_e1.Thm_GlobalTheory_PairOrbit_detNorm_pos_iff
import Theorems.hex_59.hex_8d.Thm_GlobalTheory_MeanDual_detNorm_pos_iff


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
namespace GlobalTheory.PairOrbit
theorem _root_.solution (γ : GL (Fin j) E) {g : MatInf E j} (hg : 0 < detNorm E j g) :
    0 < detNorm E j (emb γ * g) := by
  rw [detNorm_pos_iff] at hg ⊢
  intro w
  rw [of_emb_mul, Matrix.det_mul]
  exact mul_ne_zero (det_map_ne_zero γ w) (hg w)
end GlobalTheory.PairOrbit
