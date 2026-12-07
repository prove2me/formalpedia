-- Prove2me | solution 1 for GlobalTheory.LTPer.ltSeries_coeff_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:05:46.485577+00:00
-- url     : https://prove2.me/submissions/1714f25c-7cfc-4fa5-9016-7e1b7034dbe6

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_fc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateEndomorphismUniqueStatement
import Definitions.hex_19.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansionStatement
import Definitions.hex_8c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodThetaKernelStatement
import Definitions.hex_f8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateLogNeZeroStatement
import Definitions.hex_ca.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LtSeriesCoeffEqZero
import Theorems.hex_c3.hex_e2.Thm_GlobalTheory_LTPer_coeff_ltSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory GlobalTheory.LTPer
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTPer
theorem _root_.solution (K : FinExt l) (π : ↥(OL K)) (j : ℕ) (hj : resCard K + 2 ≤ j) :
    inO K (PowerSeries.coeff j (ltSeries K π)) = 0 := by
  rw [coeff_ltSeries, if_neg (by omega), if_neg (by omega), add_zero, map_zero]
end GlobalTheory.LTPer
