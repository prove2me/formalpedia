-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallTranslate.shift_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:31:39.32291+00:00
-- url     : https://prove2.me/submissions/3b0d4933-9e6e-4e37-bef2-59494feaa1c3

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DvdAevalSubAevalTwo
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_1e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPoint
import Theorems.hex_74.hex_7c.Thm_GlobalTheory_MomOne_SmallTranslate_bdd_C
import Theorems.hex_4d.hex_cb.Thm_GlobalTheory_MomOne_SmallTranslate_bdd_add
import Theorems.hex_06.hex_c2.Thm_GlobalTheory_MomOne_SmallTranslate_bdd_mul
import Theorems.hex_92.hex_24.Thm_GlobalTheory_MomOne_Shift_shiftS_C
import Theorems.hex_89.hex_17.Thm_GlobalTheory_MomOne_Shift_shiftS_add
import Theorems.hex_f0.hex_6f.Thm_GlobalTheory_MomOne_Shift_shiftS_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallTranslate
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.SmallTranslate
theorem _root_.solution {ζ : ℂ_[q]} (h : ‖ζ - 1‖ < 1) {u w : ℂ_[q]⟦X⟧} (hu : Bdd u) (hw : Bdd w)
    (P : MvPolynomial (Fin 2) ℂ_[q]) :
    Bdd (MvPolynomial.aeval ![u, w] P) ∧
      shiftS ζ (MvPolynomial.aeval ![u, w] P) = MvPolynomial.aeval ![shiftS ζ u, shiftS ζ w] P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact ⟨bdd_C c, Shift.shiftS_C ζ c⟩
  | add p r hp hr =>
    simp only [map_add]
    exact ⟨bdd_add hp.1 hr.1, by rw [Shift.shiftS_add h hp.1 hr.1, hp.2, hr.2]⟩
  | mul_X p i hp =>
    have hi : Bdd (![u, w] i) := by
      fin_cases i
      · exact hu
      · exact hw
    have hi2 : shiftS ζ (![u, w] i) = ![shiftS ζ u, shiftS ζ w] i := by
      fin_cases i <;> rfl
    simp only [map_mul, MvPolynomial.aeval_X]
    exact ⟨bdd_mul hp.1 hi, by rw [Shift.shiftS_mul h hp.1 hi, hp.2, hi2]⟩
end GlobalTheory.MomOne.SmallTranslate
