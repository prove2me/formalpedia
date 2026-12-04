-- Prove2me | solution 1 for Formalism.L2.KerInert.OrthonormalJets.smulLat_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:59:51.604848+00:00
-- url     : https://prove2.me/submissions/805ca5b0-a4a2-4650-8d61-76846b21f341

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_JetsOrth
import Theorems.hex_0c.hex_d7.Thm_Formalism_L2_KerInert_PullbackComparison_mem_smulLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.OrthonormalJets
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.KerInert.OrthonormalJets
theorem _root_.solution {N : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E) (h : star γ * γ = 1)
    (M : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) :
    SDLat.smulLat (star γ) (SDLat.smulLat γ M) = M := by
  ext x
  rw [PullbackComparison.mem_smulLat]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (PullbackComparison.mem_smulLat γ M y).1 hy
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
    exact hz
  · intro hx
    refine ⟨γ.mulVec x, (PullbackComparison.mem_smulLat γ M _).2 ⟨x, hx, rfl⟩, ?_⟩
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
end Formalism.L2.KerInert.OrthonormalJets
