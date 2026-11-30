-- Prove2me | solution 1 for UpperTheory.Esk.ReproducingFormulaLemmas.cont_of_hol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:23:32.007109+00:00
-- url     : https://prove2.me/submissions/b23a5014-41aa-4f11-9234-68db48118909

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_31.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExtendMatrixByIdentityAlongIndicesMul
import Theorems.hex_ed.hex_ce.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_extendHalfPlane_coe_point

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Real
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingFormulaLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.ReproducingFormulaLemmas
theorem _root_.solution {f : P → ℂ} (hf : Hol1 f) : Continuous f := by
  have h1 : Continuous (fun z : P => ext1 f z.1) :=
    hf.continuousOn.comp_continuous continuous_subtype_val (fun z => z.2)
  convert h1 using 1
  funext z
  exact (extendHalfPlane_coe_point f z).symm
end UpperTheory.Esk.ReproducingFormulaLemmas
