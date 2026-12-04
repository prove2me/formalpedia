-- Prove2me | solution 1 for GlobalTheory.QLog.WindowMat.ql_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:30:35.038482+00:00
-- url     : https://prove2.me/submissions/a208bdac-09f9-4a6e-9a1b-593782ce13cb

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffFrob
import Definitions.hex_b3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryOneMapEqZero
import Theorems.hex_50.hex_de.Thm_GlobalTheory_QLog_WindowMat_in_map_top
import Theorems.hex_e5.hex_06.Thm_GlobalTheory_QLog_WindowMat_lin_map
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_QLog_WindowMat_up_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b1.hex_70.Thm_GlobalTheory_QLog_Window_constantCoeff_up
import Theorems.hex_11.hex_38.Thm_GlobalTheory_QLog_Window_map_formalGroupLawCoboundaryOne_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory.QLog.Window
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.WindowMat
variable {B O Q C : Type} [CommRing B] [CommRing O] [CommRing Q] [CommRing C] [Algebra B Q]
  [Algebra O C] (θ : B →+* O) (Θ : Q →+* C)
  (hΘ : ∀ b, Θ (algebraMap B Q b) = algebraMap O C (θ b))
include hΘ
namespace GlobalTheory.QLog.WindowMat
theorem _root_.solution {d : ℕ} {μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O} (hμ : ∀ i, map θ (μ' i) = μ i)
    (h0 : ∀ i, constantCoeff (μ' i) = 0) {f : MvPowerSeries (Fin d) Q} (hf : QL μ' ⊤ f) :
    QL μ ⊤ (map Θ f) := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [constantCoeff_map, hf.1, map_zero]
  · obtain ⟨b, -, eb⟩ := hf.2.1 i
    exact ⟨θ b, Submodule.mem_top, by rw [lin_map θ Θ hΘ, eb, hΘ]⟩
  · have : up C μ = fun i => map Θ (up Q μ' i) := funext (up_map θ Θ hΘ hμ)
    rw [this, ← map_formalGroupLawCoboundaryOne_eq Θ _ (constantCoeff_up h0)]
    exact in_map_top θ Θ hΘ hf.2.2
end GlobalTheory.QLog.WindowMat
