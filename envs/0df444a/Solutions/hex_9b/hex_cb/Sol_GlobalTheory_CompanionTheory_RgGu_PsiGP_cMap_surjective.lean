-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgGu.PsiGP.cMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:26:52.339126+00:00
-- url     : https://prove2.me/submissions/0b7368f0-3576-4367-bd32-35c92f239f6b

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoFunSmooth
import Definitions.hex_94.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirProjEqOneOfMem
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinus
import Definitions.hex_e1.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingMirabolicVanishing
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuousStatement
import Definitions.hex_68.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HGPClosedStatement
import Definitions.hex_07.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHGPIffParabolicStatement
import Definitions.hex_a0.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjLeviFormulaStatement
import Definitions.hex_02.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotentStatement
import Definitions.hex_a7.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotentSurjectiveStatement
import Definitions.hex_9e.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistedKernelStatement
import Definitions.hex_1a.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PsiGpCommutationHolds
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgGu GlobalTheory.CompanionTheory.RgGu.PsiGP
variable {V₁ V Z Y : Type} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.CompanionTheory.RgGu.PsiGP
theorem _root_.solution (i : V₁ ≃ₗ[ℂ] V) (mk : Z →ₗ[ℂ] Y) (h : Function.Surjective mk) :
    Function.Surjective (cMap i mk) :=
  (Exponents.boolTensorEquiv (X := TwoT V Y)).symm.surjective.comp (TensorProduct.map_surjective i.surjective h)
end GlobalTheory.CompanionTheory.RgGu.PsiGP
