-- Prove2me | solution 1 for Formalism.L2.KerInert.PullbackComparison.YY_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:09:33.240839+00:00
-- url     : https://prove2.me/submissions/1c799b27-e136-48f4-aa46-c465a17d1126

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_5f.hex_e7.Thm_Formalism_L2_KerInert_PullbackComparison_homL_map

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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.KerInert.PullbackComparison
theorem _root_.solution {N N' : ℕ} (P : Matrix (Fin N') (Fin N') D.host.E) (Q : Matrix (Fin N) (Fin N) D.host.E)
    (L1 L2 : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L1' L2' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (h : ∀ A : Matrix (Fin N') (Fin N) D.host.E, (∀ x ∈ L1, A.mulVec x ∈ L1') → ∀ x ∈ L2, (P * A * Q).mulVec x ∈ L2') :
    ∀ B ∈ YYl D L1 L1', P * B * Q ∈ YYl D L2 L2' := by
  intro B hB
  have hle : Submodule.map ((PQ P Q).restrictScalars (𝓞 D.host.E)) (YYl D L1 L1') ≤ YYl D L2 L2' := by
    unfold YYl
    rw [Submodule.map_span_le]
    rintro _ ⟨a, ha, A, hA, rfl⟩
    apply Submodule.subset_span
    refine ⟨a, ha, P * A * Q, homL_map P Q L1 L2 L1' L2' h A hA, ?_⟩
    show P * (a • A) * Q = a • (P * A * Q)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  exact hle (Submodule.mem_map_of_mem hB)
end Formalism.L2.KerInert.PullbackComparison
