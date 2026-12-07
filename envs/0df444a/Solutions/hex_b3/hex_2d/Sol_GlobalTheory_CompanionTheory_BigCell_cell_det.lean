-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BigCell.cell_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:50.499868+00:00
-- url     : https://prove2.me/submissions/7ae4265a-4361-4954-9771-4e8e06f7cfbe

import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
import Theorems.hex_97.hex_2a.Thm_GlobalTheory_CompanionTheory_BigCell_cell_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BigCell
variable {F : Type} [Field F]
namespace GlobalTheory.CompanionTheory.BigCell
theorem _root_.solution (y : Fˣ) (t : F) (r : Fin 2 → F) (hv : r 1 ≠ 0) :
    ((dg2 y 1 * w0 * uni2 t * hr r : GL (Fin 2) F).val).det = y := by
  rw [cell_val y t r hv, Matrix.det_fin_two_of]
  field_simp
  ring
end GlobalTheory.CompanionTheory.BigCell
