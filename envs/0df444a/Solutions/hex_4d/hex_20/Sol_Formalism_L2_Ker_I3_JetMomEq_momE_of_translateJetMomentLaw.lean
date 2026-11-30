-- Prove2me | solution 1 for Formalism.L2.Ker.I3.JetMomEq.momE_of_translateJetMomentLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:09:07.055859+00:00
-- url     : https://prove2.me/submissions/fc72aac5-6115-484c-8e9c-32806598d29a

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
import Theorems.hex_57.hex_a2.Thm_Formalism_L2_Ker_I3_JetMomEq_lamC_one
import Theorems.hex_c5.hex_94.Thm_Formalism_L2_Ker_I3_JetMomEq_isIdem_zero_one
import Theorems.hex_ab.hex_8f.Thm_Formalism_L2_Ker_I3_JetMomEq_kap_zero_right
import Theorems.hex_d9.hex_e4.Thm_Formalism_L2_Ker_I3_JetMomEq_wop_zero
import Theorems.hex_05.hex_e0.Thm_Formalism_L2_Ker_I3_JetMomEq_liftY_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.I3 Formalism.L2.Ker.I3.JetMomEq
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.Ker.I3.JetMomA
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : IdE D → ℂ) {q : ℕ} [Fact q.Prime]
  (lam : Qbar →+* ℂ_[q]) (Ω : ℂ_[q]) {N N' r : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
  (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (μ : Meas q r)
namespace Formalism.L2.Ker.I3.JetMomEq
theorem _root_.solution (h : TranslateJetMomentLawAnyIdempotentLevel B χ lam Ω L L' b μ) : MomE B χ lam Ω L L' b μ := by
  intro k y g hg
  have := h 0 0 1 (isIdem_zero_one lam) le_rfl (fun _ => 0) k y g (fun a => by
    rw [hg a, liftY_zero, kap_zero_right, lamC_one, one_mul])
  rwa [liftY_zero, wop_zero] at this
end Formalism.L2.Ker.I3.JetMomEq
