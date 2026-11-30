-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallTranslate.hat_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:17:11.56005+00:00
-- url     : https://prove2.me/submissions/711fe4d0-99af-4435-8eff-e2b5f2f775c9

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DvdAevalSubAevalTwo
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_1e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPoint
import Theorems.hex_35.hex_7c.Thm_GlobalTheory_MomOne_TaylorRead_hat_laws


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
theorem _root_.solution (ι : ℂ ≃+* ℂ_[q]) {ℓ : ℂ_[q]⟦X⟧} (hℓ : constantCoeff ℓ = 0) {F G : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) (P : MvPolynomial (Fin 2) ℂ_[q]) :
    AnalyticAt ℂ (fun z => MvPolynomial.eval₂ (ι.symm : ℂ_[q] →+* ℂ) ![F z, G z] P) 0 ∧
      hat ι ℓ (fun z => MvPolynomial.eval₂ (ι.symm : ℂ_[q] →+* ℂ) ![F z, G z] P) =
        MvPolynomial.aeval ![hat ι ℓ F, hat ι ℓ G] P := by
  obtain ⟨h1, h2, -⟩ := TaylorRead.hat_laws q ι ℓ hℓ
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
    refine ⟨analyticAt_const, ?_⟩
    rw [h2]
    simp
  | add p r hp hr =>
    simp only [map_add, MvPolynomial.eval₂_add]
    exact ⟨hp.1.add hr.1, by rw [(h1 _ _ hp.1 hr.1).1, hp.2, hr.2]⟩
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun z => ![F z, G z] i) 0 := by
      fin_cases i
      · exact hF
      · exact hG
    have hi2 : hat ι ℓ (fun z => ![F z, G z] i) = ![hat ι ℓ F, hat ι ℓ G] i := by
      fin_cases i <;> rfl
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact ⟨hp.1.mul hi, by rw [(h1 _ _ hp.1 hi).2.1, hp.2, hi2]⟩
end GlobalTheory.MomOne.SmallTranslate
