-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.nontrivial_of_nd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:46:30.049388+00:00
-- url     : https://prove2.me/submissions/e4e46004-4ad9-4494-b9ab-84fce6fe6ba8

import Mathlib
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
import Definitions.hex_21.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IrrSub
import Definitions.hex_fd.hex_9e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AddChar
import Definitions.hex_8c.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_IrrAdm
import Definitions.hex_87.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AdmProd
import Definitions.hex_95.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_UnitaryAdmissibleComplementHolds
import Definitions.hex_bc.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_IsIrreducibleIffFinrank
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_9d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasisStatement
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantModulus
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_03.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_NormEqOneOfUnitarisable
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ce.hex_af.Thm_PositivityTheory_PfBern_Assembly_eq_bot_or_eq_top_of_equiv_twist
import Theorems.hex_aa.hex_92.Thm_PositivityTheory_PfBern_Assembly_isSmooth_sub
import Theorems.hex_e6.hex_b9.Thm_PositivityTheory_PfBern_Assembly_range_ne_bot_ne_top
import Theorems.hex_40.hex_6c.Thm_PositivityTheory_PfBern_Assembly_subProj_subIncl_left
import Theorems.hex_9e.hex_fe.Thm_PositivityTheory_PfBern_Assembly_subProj_subIncl_right
import Theorems.hex_2c.hex_e7.Thm_PositivityTheory_RgUd_Prod_Asm_DM_id
import Theorems.hex_77.hex_19.Thm_PositivityTheory_RgUd_Prod_Asm_DM_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Asm
open PositivityTheory.PfBern.Assembly (subIncl subProj subProj_subIncl_left subProj_subIncl_right isSmooth_sub
  eq_bot_or_eq_top_of_equiv_twist range_ne_bot_ne_top)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Asm
theorem _root_.solution (ψ : AddChar k Circle) {N j : ℕ} (X : GRep k N) (h : ND ψ X j) : Nontrivial X.V := by
  obtain ⟨n, e, hnt⟩ := h
  by_contra hX
  rw [not_nontrivial_iff_subsingleton] at hX
  obtain ⟨y, hy⟩ := exists_ne (0 : (derivB ψ j (X.cast e)).V)
  apply hy
  rw [← DM_id ψ j e (idH X) (fun _ => rfl) y]
  exact DM_zero ψ j e (idH X) (fun v => Subsingleton.elim _ _) y
end PositivityTheory.RgUd.Prod.Asm
