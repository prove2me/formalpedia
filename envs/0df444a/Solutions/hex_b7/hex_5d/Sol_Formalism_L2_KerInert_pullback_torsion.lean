-- Prove2me | solution 1 for Formalism.L2.KerInert.pullback_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:52:37.855728+00:00
-- url     : https://prove2.me/submissions/5e650c23-4d15-473d-95b8-61889e968526

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Theorems.hex_0a.hex_b4.Thm_Formalism_L2_KerInert_ie_La_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
namespace Formalism.L2.KerInert
theorem _root_.solution : PullTors := by
  intro D cc δ p _ N N' γ γ' M M' t ⟨n, hn, hcop, hmem⟩
  refine ⟨n, hn, hcop, ?_⟩
  have h1' : (letI := D.host.cmStar; star (γ' : Matrix (Fin N') (Fin N') D.host.E) * γ') = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp γ'.2
  have h := ie_La_pull cc δ (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E) h1' M M' hmem
  rw [AddSubgroup.mem_comap] at h
  have e : ieTPullHom cc δ (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E) (n • t) =
      n • tPull D (tor0 D cc δ) (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E) t :=
    map_nsmul _ n t
  rw [e] at h
  exact h
end Formalism.L2.KerInert
