-- Prove2me | solution 1 for GlobalTheory.T.algebraicDirection_scaled_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:34:00.853549+00:00
-- url     : https://prove2.me/submissions/c9cecc20-b223-4e5a-acca-1bb5de90cd2b

import Mathlib
import Definitions.hex_59.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicDirectionScaledEmbedding
import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_81.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicDirectionScaledEmbeddingStatement
import Theorems.hex_42.hex_3f.Thm_GlobalTheory_AlgDirMom_algDir_smul_embV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ δ₀ : ℂ) (B : Base D cc δ) (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), IsCurveIdeal D cc → admitted D N N' L L' → δ / δ₀ ∈ Qbar → δ / δ₀ ≠ 0 → ∀ (g : ℕ) (S : JMB.Setup g) (e : VC D N N' ≃L[ℂ] (Fin g → ℂ)), (∀ x, e x ∈ S.La ↔ x ∈ La D B.tor L L') → ∀ y : Matrix (Fin N') (Fin N) D.host.E, S.AlgDir ((δ₀ / δ) • e (δ • embV D B.tor y)) := by
  first | exact @GlobalTheory.AlgDirMom.algDir_smul_embV | exact GlobalTheory.AlgDirMom.algDir_smul_embV | (intros; apply GlobalTheory.AlgDirMom.algDir_smul_embV <;> assumption)
end _root_.GlobalTheory.T
