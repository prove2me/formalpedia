-- Prove2me | solution 1 for ReciprocityTheory.ThetaSummability.Est.integrableOn_exp_logCone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T16:41:29.315886+00:00
-- url     : https://prove2.me/submissions/84647dee-77fe-4509-ac6b-142a9c0547ef

import Definitions.hex_82.hex_92.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_ConeChange
import Definitions.hex_d5.hex_f6.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_ConeExp
import Theorems.hex_8d.hex_c5.Thm_ReciprocityTheory_ThetaSummability_Est_exp_sum_mul_tailSum_eq
import Theorems.hex_02.hex_bc.Thm_ReciprocityTheory_ThetaSummability_Est_integrableOn_logCone_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ThetaSummability ReciprocityTheory.ThetaSummability.Est
open MeasureTheory Finset Real
variable {r : ℕ}
namespace ReciprocityTheory.ThetaSummability.Est
theorem _root_.solution (c : ℝ) {s : Fin r → ℝ} (hs : ∀ k, partialSum s k < 0) :
    IntegrableOn (fun x => exp (∑ i, s i * x i)) (logCone r c) := by
  rw [integrableOn_logCone_iff]
  show IntegrableOn (fun y : Fin r → ℝ => exp (∑ i, s i * tailSum y i)) (lowerBox r c)
  rw [exp_sum_mul_tailSum_eq, IntegrableOn, lowerBox, volume_pi, Measure.restrict_pi_pi]
  refine Integrable.fintype_prod (E := ℝ) (f := fun (k : Fin r) (t : ℝ) => exp (partialSum s k * t))
    (μ := fun _ => volume.restrict (Set.Ici c)) fun k => ?_
  show IntegrableOn (fun t : ℝ => exp (partialSum s k * t)) (Set.Ici c)
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi (hs k) c
end ReciprocityTheory.ThetaSummability.Est
