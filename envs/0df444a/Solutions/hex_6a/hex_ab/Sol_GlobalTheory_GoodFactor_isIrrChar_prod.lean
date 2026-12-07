-- Prove2me | solution 1 for GlobalTheory.GoodFactor.isIrrChar_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:53:00.565468+00:00
-- url     : https://prove2.me/submissions/5cee641a-62ea-40b4-9529-a00c2b36d531

import Mathlib
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_e6.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Scalar
import Definitions.hex_b4.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleCharacterSeries_ConjugateCharacterFormula
import Definitions.hex_17.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleCharacterSeries_CharacterEqOfRepIso
import Definitions.hex_e1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOne
import Definitions.hex_23.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSimpleLabelOfSeriesIdempotentPairStatement
import Definitions.hex_0d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquarefreeLabelIsCuspidalParabolicProductCharactStatement
import Definitions.hex_d1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleCharacterGoodIdempotentCuspidalProduc
import Theorems.hex_5d.hex_0f.Thm_GlobalTheory_GoodFactor_isChar_prod
import Theorems.hex_db.hex_7b.Thm_GlobalTheory_GoodFactor_ipG_prod
import Theorems.hex_12.hex_ad.Thm_GlobalTheory_GoodTypeGeneric_isChar_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial Formalism.IrreducibleCountingLemmas.TYPES Formalism.BasicNotions Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.GoodFactor
open Formalism.L2.NT
variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)]
variable [∀ i, Fintype (G i)]
namespace GlobalTheory.GoodFactor
theorem _root_.solution [DecidableEq ι] {ψ : ∀ i, G i → ℂ} (h : ∀ i, IsIrrChar (ψ i)) :
    IsIrrChar (fun g : (∀ i, G i) => ∏ i, ψ i (g i)) := by
  refine ⟨isChar_prod fun i => (h i).1, ?_⟩
  rw [ipG_prod, Finset.prod_congr rfl fun i _ => (h i).2, Fintype.card_pi]
  push_cast
  rfl
end GlobalTheory.GoodFactor
