-- Prove2me | solution 1 for Formalism.L2.Ker.I3.JetMomEq.momSplit_iff_momBN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:47:21.073843+00:00
-- url     : https://prove2.me/submissions/af64a539-6111-40af-9f3e-b956db8f2f7e

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
import Theorems.hex_f0.hex_eb.Thm_Formalism_L2_Ker_I3_JetMomEq_momSplit_of_momBN
import Theorems.hex_95.hex_c3.Thm_Formalism_L2_Ker_I3_JetMomEq_momBN_of_momSplit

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
theorem _root_.solution (hL : LiftIndep B χ lam) (hE : IdemEx D lam) :
    MomSplit D cc δ B χ q lam ↔ MomBN B χ lam :=
  ⟨momBN_of_momSplit B χ lam hL hE, momSplit_of_momBN B χ lam⟩
end Formalism.L2.Ker.I3.JetMomEq
