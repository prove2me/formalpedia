-- Prove2me | solution 1 for GlobalTheory.QLog.WindowMat.formalGroupLawCoboundaryOne_map_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:30:31.059493+00:00
-- url     : https://prove2.me/submissions/a5c00a30-d42e-41eb-90aa-d35ada01d239

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffFrob
import Definitions.hex_b3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryOneMapEqZero
import Theorems.hex_1c.hex_72.Thm_GlobalTheory_QLog_WindowMat_map_eq_zero_of_in_ker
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
    (h0 : ∀ i, constantCoeff (μ' i) = 0) {f : MvPowerSeries (Fin d) Q}
    (hf : In (RingHom.ker θ) (cob1 (up Q μ') f)) : cob1 (up C μ) (map Θ f) = 0 := by
  have : up C μ = fun i => map Θ (up Q μ' i) := funext (up_map θ Θ hΘ hμ)
  rw [this, ← map_formalGroupLawCoboundaryOne_eq Θ _ (constantCoeff_up h0)]
  exact map_eq_zero_of_in_ker θ Θ hΘ hf
end GlobalTheory.QLog.WindowMat
