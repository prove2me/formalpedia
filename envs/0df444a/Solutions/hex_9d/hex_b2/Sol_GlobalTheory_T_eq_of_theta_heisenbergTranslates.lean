-- Prove2me | solution 1 for GlobalTheory.T.eq_of_theta_heisenbergTranslates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:04:07.361884+00:00
-- url     : https://prove2.me/submissions/74af9f36-f1d6-4a47-8b88-01e2bb2a6824

import Mathlib
import Definitions.hex_42.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOfThetaHeisenbergTranslates
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_4b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOfThetaHeisenbergTranslatesStatement
import Theorems.hex_fd.hex_e2.Thm_GlobalTheory_SWQ_eq_of_theta_rho


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (ψ : AddChar (AF F) ℂ) (lam : InfinitePlace F → ℝ) (ν : Measure (AF F)) (a : Fin N → F), Ctx ψ lam ν a → ∀ G G' : (Fin N → AF F) → ℂ, Decay G → Decay G' → (∀ x y, th (rho ψ a x y G) = th (rho ψ a x y G')) → G = G' := by
  first | exact @GlobalTheory.SWQ.eq_of_theta_rho | exact GlobalTheory.SWQ.eq_of_theta_rho | (intros; apply GlobalTheory.SWQ.eq_of_theta_rho <;> assumption)
end _root_.GlobalTheory.T
