-- Prove2me | solution 1 for GlobalTheory.RowTest.SumRat.sAA_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:34:03.218494+00:00
-- url     : https://prove2.me/submissions/155db6c0-f1df-46fd-b4b1-ae0ee8d5c94e

import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_3d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetExpansionExpDepth
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntegrableAaVacOfConductor
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemValuationEq
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_8d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldedFlipTensorValuesMemCoeffFieldStatement
import Definitions.hex_e7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopRowNormalisedKernelChainPreservesCoeffsStatement
import Definitions.hex_6b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastColumnNormalizedKernelChainCoeffFieldStatement
import Definitions.hex_e2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BranchingPairingMemCoefficientFieldStatement
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalFormCoordinatesCoeffMemCoefficientFieldStatement
import Definitions.hex_05.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestRationalSumsOfFiniteSumsMeaningful
import Theorems.hex_e1.hex_55.Thm_GlobalTheory_RowTest_SumRat_natCast_cpow_half
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_83.hex_d1.Thm_Formalism_L2_Th1_E_AnaSys_prod_mem
import Theorems.hex_ee.hex_bd.Thm_GlobalTheory_FunObj_aaScalar_eq_pow
import Theorems.hex_4c.hex_11.Thm_GlobalTheory_FunObj_hasConductor_psiAt_AA
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a9.hex_5a.Thm_GlobalTheory_LFun_SatBoundGL_resCard_completion
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_95.hex_85.Thm_GlobalTheory_MovedField_natCast_cpow_half
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest Formalism.IndefR.WeilFull GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.RowTest GlobalTheory.RowTest.SumRat
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
namespace GlobalTheory.RowTest.SumRat
theorem _root_.solution (ch : Choice R) (h : ch.FieldOK) : ch.S.sAA ∈ D.what₂.embLL.fieldRange := by
  classical
  unfold GridChoice.sAA
  refine Subfield.prod_mem _ fun w hw => ?_
  obtain ⟨n, hn, -⟩ := aaScalar_eq_pow ch.W w (hasConductor_psiAt_AA ch.W w)
  have hq : GlobalTheory.SplitWeil.resCard (Kw w) = Ideal.absNorm w.asIdeal := GlobalTheory.LFun.SatBoundGL.resCard_completion w
  have hs : ((Real.sqrt (Ideal.absNorm w.asIdeal) : ℝ) : ℂ) ∈ D.what₂.embLL.fieldRange := by
    obtain ⟨y, hy⟩ := h.sqrt w (Or.inl hw)
    exact ⟨y, hy⟩
  rw [hn, hq, natCast_cpow_half]
  exact zpow_mem hs n
end GlobalTheory.RowTest.SumRat
