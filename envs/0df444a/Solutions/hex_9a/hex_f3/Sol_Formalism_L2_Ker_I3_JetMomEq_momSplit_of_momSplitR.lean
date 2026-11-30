-- Prove2me | solution 1 for Formalism.L2.Ker.I3.JetMomEq.momSplit_of_momSplitR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:29:26.499309+00:00
-- url     : https://prove2.me/submissions/f4466ed6-ecbf-4960-9a5e-95a6b47414d2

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
variable (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : IdE D → ℂ) (q : ℕ) [Fact q.Prime]
  (lam : Qbar →+* ℂ_[q]) (Ω : ℂ_[q])
namespace Formalism.L2.Ker.I3.JetMomEq
theorem _root_.solution (h : MomSplitR D cc δ B χ q lam) : MomSplit D cc δ B χ q lam := by
  obtain ⟨Ω, hΩ, H, -⟩ := h
  exact ⟨Ω, hΩ, H⟩
end Formalism.L2.Ker.I3.JetMomEq
