-- Prove2me | solution 1 for Formalism.L2.KerInert.PullbackComparison.U_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:30.674263+00:00
-- url     : https://prove2.me/submissions/ce66e50d-2e26-4958-bb50-6d428767bd43

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_40.hex_bd.Thm_Formalism_L2_KerInert_PullbackComparison_tPullL_apply
import Theorems.hex_c8.hex_1d.Thm_Formalism_L2_KerInert_PullbackComparison_Hf_tPull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
namespace Formalism.L2.KerInert.PullbackComparison
theorem _root_.solution (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E)
    (γ' : Matrix (Fin N') (Fin N') D.host.E) (hγ : γ * star γ = 1) (hγ' : γ' * star γ' = 1) (t : VC D N N')
    (G : VC D N N' → ℂ) :
    U D (tor0 D cc δ) t (pull D (tor0 D cc δ) γ γ' G) =
      U D (tor0 D cc δ) (tPull D (tor0 D cc δ) γ γ' t) G ∘ tPullL cc δ γ γ' := by
  funext z
  rw [Function.comp_apply, tPullL_apply]
  show G (tPull D (tor0 D cc δ) γ γ' (z + t)) * _ = G (tPull D (tor0 D cc δ) γ γ' z + tPull D (tor0 D cc δ) γ γ' t) * _
  rw [tPull_add, Hf_tPull cc δ γ γ' hγ hγ', Hf_tPull cc δ γ γ' hγ hγ']
end Formalism.L2.KerInert.PullbackComparison
