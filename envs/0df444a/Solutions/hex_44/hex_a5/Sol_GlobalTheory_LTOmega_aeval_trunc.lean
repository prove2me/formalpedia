-- Prove2me | solution 1 for GlobalTheory.LTOmega.aeval_trunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:30.444464+00:00
-- url     : https://prove2.me/submissions/d8412200-9188-41a3-9081-fd63344d912f

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_ed.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodGaloisExpansion
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTOmega
open PowerSeries
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
namespace GlobalTheory.LTOmega
theorem _root_.solution (φ : R⟦X⟧) (n : ℕ) (w : A) :
    Polynomial.aeval w (trunc n φ) = ∑ j ∈ Finset.range n, algebraMap R A (coeff j φ) * w ^ j := by
  rw [trunc_apply, map_sum, Finset.range_eq_Ico]
  exact Finset.sum_congr rfl fun j _ => Polynomial.aeval_monomial w
end GlobalTheory.LTOmega
