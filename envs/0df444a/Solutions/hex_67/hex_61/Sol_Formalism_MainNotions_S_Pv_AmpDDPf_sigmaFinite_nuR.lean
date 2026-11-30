-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.sigmaFinite_nuR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:54:00.310457+00:00
-- url     : https://prove2.me/submissions/4f28299c-5d0f-4056-a57b-0d2bd137c126

import Definitions.hex_cb.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_InPairOfStab
import Definitions.hex_7c.hex_be.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfWeight
import Theorems.hex_64.hex_dc.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_continuous_qG
import Theorems.hex_c5.hex_d0.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_unfold_G
import Theorems.hex_9c.hex_60.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_sigmaFinite_of_unfold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
variable (L : LocBessel k r) {μG : Measure (Mt k r)} {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
  {μR νR : Measure (Mt k r)} {ν : Measure (PairSp k r)}
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution (hμG : IsHaarOn (UH (Hpk k r)) μG) (hμR : IsHaarOn (RStab k r γ) μR)
    (hQ : PI.BesselPeriodGGP.IsQuotMeas μG (μR.map (fun x => fun i j => (γ⁻¹ * Matrix.of x * γ) i j)) νR) :
    SigmaFinite νR := by
  have : SigmaFinite μR := hμR.1
  have : SigmaFinite μG := hμG.1
  exact sigmaFinite_of_unfold μG νR μR hμR.2.1 (qG γ) (continuous_qG γ).measurable (unfold_G hμR hQ)
end Formalism.MainNotions.S.Pv.AmpDDPf
