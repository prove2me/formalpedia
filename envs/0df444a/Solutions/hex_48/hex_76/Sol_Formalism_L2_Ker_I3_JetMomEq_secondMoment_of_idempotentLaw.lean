-- Prove2me | solution 1 for Formalism.L2.Ker.I3.JetMomEq.secondMoment_of_idempotentLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:23:18.375818+00:00
-- url     : https://prove2.me/submissions/ce44301d-05a1-48a2-92d0-1bd606b57677

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv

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
theorem _root_.solution (h : LocallyConstantJetMomentLawAnyIdempotentLevel B χ lam Ω L L' b μ) : LocallyConstantJetMomentLaw B χ lam Ω L L' b μ := by
  intro n ε hε Φ hΦ hF k y g hg
  exact h n (2 * n + 2) ε hε (by omega) Φ hΦ hF k y g hg
end Formalism.L2.Ker.I3.JetMomEq
