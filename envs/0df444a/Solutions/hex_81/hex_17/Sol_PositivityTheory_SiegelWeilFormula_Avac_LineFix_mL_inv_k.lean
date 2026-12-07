-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Avac.LineFix.mL_inv_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:04:25.69566+00:00
-- url     : https://prove2.me/submissions/5c75b7d4-e84f-47f6-b0f7-e1136dfc76f6

import Definitions.hex_19.hex_d8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IwaLine
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_71.hex_36.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKwhitIwa
import Definitions.hex_49.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilAvacIwaA
import Definitions.hex_3d.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilAvacIwaB
import Definitions.hex_f9.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilAvacIwaLine
import Theorems.hex_52.hex_84.Thm_PositivityTheory_SiegelWeilFormula_Avac_LineFix_inFrame_mL_k
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_6c.hex_fb.Thm_PositivityTheory_SiegelWeilFormula_Avac_inFrame_one_k
import Theorems.hex_bf.hex_48.Thm_PositivityTheory_SiegelWeilFormula_KWhit_inFrame_injective_k
import Theorems.hex_f1.hex_b0.Thm_PositivityTheory_SiegelWeilFormula_KWhit_inFrame_mul_k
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
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.Avac.LineFix
variable {n : ℕ}
variable (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ)
namespace PositivityTheory.SiegelWeilFormula.Avac.LineFix
theorem _root_.solution (κ : GL (Fin d.n) (AE F E)) : _root_.PositivityTheory.SiegelWeilFormula.Avac.LineFix.mL_k d κ⁻¹ = (_root_.PositivityTheory.SiegelWeilFormula.Avac.LineFix.mL_k d κ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  apply _root_.PositivityTheory.SiegelWeilFormula.KWhit.inFrame_injective_k d
  rw [_root_.PositivityTheory.SiegelWeilFormula.KWhit.inFrame_mul_k, _root_.PositivityTheory.SiegelWeilFormula.Avac.LineFix.inFrame_mL_k, _root_.PositivityTheory.SiegelWeilFormula.Avac.LineFix.inFrame_mL_k, Nk_mul_inv, _root_.PositivityTheory.SiegelWeilFormula.Avac.inFrame_one_k]
end PositivityTheory.SiegelWeilFormula.Avac.LineFix
