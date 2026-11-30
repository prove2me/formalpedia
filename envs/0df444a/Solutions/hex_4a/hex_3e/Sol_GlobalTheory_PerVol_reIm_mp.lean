-- Prove2me | solution 1 for GlobalTheory.PerVol.reIm_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:22:59.982775+00:00
-- url     : https://prove2.me/submissions/e5d4fa5d-9cac-4c25-b6e3-f0b018536919

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_d3.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
noncomputable section
open GlobalTheory GlobalTheory.PerVol
namespace GlobalTheory.PerVol
theorem _root_.solution {g : ℕ} : MeasurePreserving (reIm (g := g)) volume volume := by
  have h1 : MeasurePreserving (fun (z : Fin g → ℂ) (i : Fin g) => Complex.measurableEquivRealProd (z i))
      volume volume :=
    volume_preserving_pi (fun _ : Fin g => Complex.volume_preserving_equiv_real_prod)
  have h2 := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin g)
  have h3 : MeasurePreserving (Prod.swap : (Fin g → ℝ) × (Fin g → ℝ) → _) volume volume :=
    Measure.measurePreserving_swap
  have h4 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin g ⊕ Fin g => ℝ)
  have := h4.comp (h3.comp (h2.comp h1))
  convert this using 1
  funext z i
  cases i <;> rfl
end GlobalTheory.PerVol
