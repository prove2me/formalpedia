-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Avac.LineFix.mL_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:58:27.541531+00:00
-- url     : https://prove2.me/submissions/96401803-df00-4b08-ae9f-9a44faaabd3a

import Definitions.hex_64.hex_2c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_ParabolicThetaScalar
import Definitions.hex_f0.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_SiegelMultOf
import Definitions.hex_19.hex_d8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IwaLine
import Theorems.hex_c9.hex_d1.Thm_PositivityTheory_SiegelWeilFormula_Avac_LineFix_inFrame_mL
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_95.hex_1c.Thm_PositivityTheory_SiegelWeilFormula_Avac_inFrame_one
import Theorems.hex_d6.hex_0f.Thm_PositivityTheory_SiegelWeilFormula_KWhit_inFrame_injective
import Theorems.hex_31.hex_e9.Thm_PositivityTheory_SiegelWeilFormula_KWhit_inFrame_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.Avac.LineFix
variable {n : ℕ}
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.Avac.LineFix
theorem _root_.solution (κ : GL (Fin d.n) (AE F E)) : mL d κ⁻¹ = (mL d κ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  apply KWhit.inFrame_injective d
  rw [KWhit.inFrame_mul, inFrame_mL, inFrame_mL, Nk_mul_inv, inFrame_one]
end PositivityTheory.SiegelWeilFormula.Avac.LineFix
