-- Prove2me | solution 1 for GlobalTheory.CellDec.ModulusPf.adl_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:59:37.160602+00:00
-- url     : https://prove2.me/submissions/f95e12ca-ea95-4b1c-8aaa-a57b3ac8d315

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_99.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUpperUnitriangularEntriesHomeomorphStatement
import Definitions.hex_0b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMapEntriesHaarUnitriangularEqSmulPiStatement
import Definitions.hex_7f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AddHaarMapMulFiniteIdeleOfUniformizerPowersStatement
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_8d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HaarMeasureUniformizerTranslate
import Theorems.hex_c3.hex_19.Thm_GlobalTheory_CellDec_ModulusPf_adl_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CellDec GlobalTheory.CellDec.ModulusPf
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CellDec.ModulusPf
theorem _root_.solution (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ) (m m' : HeightOneSpectrum (𝓞 E) →₀ ℤ) :
    GlobalTheory.CellDec.adl ϖ (m - m') = GlobalTheory.CellDec.adl ϖ m * (GlobalTheory.CellDec.adl ϖ m')⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← adl_add, sub_add_cancel]
end GlobalTheory.CellDec.ModulusPf
