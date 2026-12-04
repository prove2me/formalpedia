-- Prove2me | solution 1 for GlobalTheory.AlgWtF.DDHw.rowAct_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:32:50.009091+00:00
-- url     : https://prove2.me/submissions/240884cc-4b97-4d6c-a0f6-1f4c6f092b95

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
import Theorems.hex_ea.hex_7a.Thm_GlobalTheory_AlgWtF_DDHw_rowAct_lpMinor
import Theorems.hex_73.hex_20.Thm_Formalism_BasicNotions_rowAct_lpMinor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
open GlobalTheory GlobalTheory.AlgWtF GlobalTheory.AlgWtF.DDHw
variable (K : Type) [Field K]
namespace GlobalTheory.AlgWtF.DDHw
theorem _root_.solution (n : ℕ) (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, i < j → M i j = 0)
    (hd : ∀ i, M i i = 1) (ν : Fin n → ℕ) :
    Formalism.GradedWeylDivisibility.rowAct K (n := n) M (Formalism.GradedWeylDivisibility.hw K le_rfl ν) = Formalism.GradedWeylDivisibility.hw K le_rfl ν := by
  unfold Formalism.GradedWeylDivisibility.hw
  rw [map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [map_pow, rowAct_lpMinor K n M hM hd]
end GlobalTheory.AlgWtF.DDHw
