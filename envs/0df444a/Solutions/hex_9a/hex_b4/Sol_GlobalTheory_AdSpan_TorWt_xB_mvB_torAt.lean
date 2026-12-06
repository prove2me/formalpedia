-- Prove2me | solution 1 for GlobalTheory.AdSpan.TorWt.xB_mvB_torAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:12:26.99255+00:00
-- url     : https://prove2.me/submissions/de15106c-a504-41f1-96be-7223e334c794

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_2a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestFunctionOfFockVacuumThetaFunctionStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_97.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorTestThetaZeroEqThetaSeriesStatement
import Definitions.hex_a7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLawsStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeakWeilRepCarriesDerivativesVacuaFockVectorsStatement
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_55.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUniqueStatement
import Definitions.hex_6a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelTestFunctionMapLinearInjectiveEquivarStatement
import Definitions.hex_de.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpaceStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticCharacterRealFinitePointsMatchStatement
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensityStatement
import Definitions.hex_d1.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeightStatement
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_23.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactTorusActsFockVectorRowHighest
import Theorems.hex_6c.hex_a8.Thm_GlobalTheory_AdSpan_TorWt_conj_exp
import Theorems.hex_9c.hex_97.Thm_GlobalTheory_AdSpan_TorWt_mat_bT
import Theorems.hex_d3.hex_25.Thm_GlobalTheory_AdSpan_TorWt_mvB_torAt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.TorWt
variable {D : D7} {S T : HSp D}
theorem solution (C : Ctx S T) {B : C.Bas} (hB : C.IsB B) (ρ : D.what₂.Tau) (t : Fin T.rank → ℝ) :
    C.xB (C.mvB (torAt C.θ T B ρ t) B) = rmul (C.xB B) (bT C ρ t) := by
  rw [mvB_torAt C hB ρ t]
  funext σ a c
  show conj ((if C.m.e.symm σ = ρ then B ρ * diagonal (fun a => cexp ((t a : ℂ) * I)) else B (C.m.e.symm σ)) a c) =
    (mat (C.xB B) σ * mat (bT C ρ t) σ) a c
  rw [mat_bT]
  by_cases e : σ = C.m.e ρ
  · subst e
    rw [if_pos (Equiv.symm_apply_apply _ _), if_pos rfl, mul_diagonal, mul_diagonal, map_mul, conj_exp]
    simp [mat, Ctx.xB]
  · have e' : C.m.e.symm σ ≠ ρ := fun h => e (by rw [← h, Equiv.apply_symm_apply])
    rw [if_neg e', if_neg e, Matrix.mul_one]
    rfl
