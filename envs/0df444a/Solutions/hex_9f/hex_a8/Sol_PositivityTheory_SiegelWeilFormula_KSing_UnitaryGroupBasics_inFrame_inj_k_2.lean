-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics.inFrame_inj_k
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:01:51.503479+00:00
-- url     : https://prove2.me/submissions/0c14c89b-6dea-40f2-b611-f1a8a4e746bd

import Definitions.hex_f5.hex_d8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SingularHermitian_MatrixEqFrameConjugate
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_01.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKrdPlace
import Definitions.hex_e4.hex_a7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKsingGrp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KSing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics
theorem solution (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ) {x y : d.G} (h : inFrame d.b x = inFrame d.b y) : x = y := by 
  have hL : d.b.1.map (inclR (F := F) (AF F)) * (d.b⁻¹).1.map (inclR (F := F) (AF F)) = 1 := by
    rw [← Matrix.map_mul]
    have hmul : d.b.1 * (d.b⁻¹).1 = 1 := Units.mul_inv d.b
    rw [hmul]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have h1 : mat2 x = mat2 y := by
    have h' := congrArg (fun M => d.b.1.map (inclR (F := F) (AF F)) * M * (d.b⁻¹).1.map (inclR (F := F) (AF F))) h
    simp only [inFrame, incM, mul_assoc] at h'
    rw [← mul_assoc (d.b.1.map (inclR (F := F) (AF F))), hL, one_mul, mul_one] at h'
    rw [← mul_assoc (d.b.1.map (inclR (F := F) (AF F))), hL, one_mul, mul_one] at h'
    exact h'
  exact Subtype.ext (Units.ext h1)
