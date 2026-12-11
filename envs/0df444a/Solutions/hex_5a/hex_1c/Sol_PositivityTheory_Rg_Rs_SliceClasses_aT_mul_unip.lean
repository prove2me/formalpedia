-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SliceClasses.aT_mul_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T20:57:30.33518+00:00
-- url     : https://prove2.me/submissions/2048a535-1c5a-4f6f-99b4-7d6c680878d9

import Definitions.hex_95.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceD
import Definitions.hex_3e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermFiniteOfSmaller
import Definitions.hex_4d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteOfCapelliMonic
import Definitions.hex_04.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermCofiniteIdealTransfer
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Definitions.hex_cf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLeftInvariantOfIsAutForm
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_0c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteLeOfClosureClasses
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_34.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceF
import Theorems.hex_95.hex_1d.Thm_PositivityTheory_Rg_Rs_SliceClasses_aT_add
import Theorems.hex_79.hex_40.Thm_PositivityTheory_Rg_Rs_SliceClasses_aT_zero
import Theorems.hex_1f.hex_89.Thm_PositivityTheory_Rg_Rs_SliceClasses_unip_mul_aT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Affgl
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
namespace PositivityTheory.Rg.Rs.SliceClasses
theorem _root_.solution (N r : ℕ) (t : ℝ) (x : BlockIx N r → Ad E) :
    ∃ y : BlockIx N r → Ad E, aT E N r t * unip x = unip y * aT E N r t := by
  obtain ⟨y, hy⟩ := unip_mul_aT N r (-t) x
  refine ⟨y, ?_⟩
  have h1 : aT E N r t * aT E N r (-t) = 1 := by rw [← aT_add, add_neg_cancel, aT_zero]
  calc aT E N r t * unip x = aT E N r t * (unip x * aT E N r (-t)) * aT E N r t := by
        rw [mul_assoc, mul_assoc, ← aT_add, neg_add_cancel, aT_zero, mul_one]
    _ = unip y * aT E N r t := by rw [hy, ← mul_assoc, h1, one_mul]
end PositivityTheory.Rg.Rs.SliceClasses
