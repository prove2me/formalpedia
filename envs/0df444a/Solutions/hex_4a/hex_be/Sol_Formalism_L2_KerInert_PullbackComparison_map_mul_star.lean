-- Prove2me | solution 1 for Formalism.L2.KerInert.PullbackComparison.map_mul_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:36:57.92098+00:00
-- url     : https://prove2.me/submissions/2c8e1927-5f6a-425f-9254-4cbc7e07cc71

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_e2.hex_3d.Thm_Formalism_L2_KerInert_PullbackComparison_map_star
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one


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
namespace Formalism.L2.KerInert.PullbackComparison
theorem _root_.solution (φ : D.host.E →+* ℂ) {n : ℕ} (γ : Matrix (Fin n) (Fin n) D.host.E)
    (hγ : γ * star γ = 1) : γ.map φ * star (γ.map φ) = 1 := by
  rw [map_star, ← Matrix.map_mul, hγ, Matrix.map_one _ (map_zero φ) (map_one φ)]
end Formalism.L2.KerInert.PullbackComparison
