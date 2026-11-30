-- Prove2me | solution 1 for GlobalTheory.WeilTieCompare.gramInv_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:23:56.167145+00:00
-- url     : https://prove2.me/submissions/5fb4ac13-07c7-4135-a1f7-e50a7742c45a

import Mathlib
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OmegaUpDownForms
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_05.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSplitIdemIff
import Theorems.hex_03.hex_6d.Thm_GlobalTheory_WeilTieCompare_gram_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.WeilTieCompare
theorem _root_.solution (V : HSp D) : ((HeisenbergWeilMatrices.gramInvA V).map (cA D))ᵀ = HeisenbergWeilMatrices.gramInvA V := by
  have h : HeisenbergWeilMatrices.gramA V * ((HeisenbergWeilMatrices.gramInvA V).map (cA D))ᵀ = 1 := by
    rw [← gram_conj, ← Matrix.transpose_mul, ← Matrix.map_mul, inv_mul_gram,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]
  calc _ = (HeisenbergWeilMatrices.gramInvA V * HeisenbergWeilMatrices.gramA V) * ((HeisenbergWeilMatrices.gramInvA V).map (cA D))ᵀ := by rw [inv_mul_gram, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]
end GlobalTheory.WeilTieCompare
