-- Prove2me | solution 1 for GlobalTheory.T.algebraicJets_of_algebraic_taylor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:07:01.10045+00:00
-- url     : https://prove2.me/submissions/aad3628d-2223-42ff-9b4f-be5211f12591

import Mathlib
import Definitions.hex_48.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicJetsOfAlgebraicTaylor
import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicJetsOfAlgebraicTaylorStatement
import Theorems.hex_c5.hex_9d.Thm_GlobalTheory_algJets_of_taylor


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
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ δ₀ : ℂ) (B : Base D cc δ) (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (F : VC D N N' → ℂ), δ / δ₀ ∈ Qbar → δ₀ ≠ 0 → ContDiff ℂ ⊤ F → (∀ α, taylor D F α ∈ Qbar) → ∀ (g : ℕ) (S : JMB.Setup g) (e : VC D N N' ≃L[ℂ] (Fin g → ℂ)), (∀ x, e x ∈ S.La ↔ x ∈ La D B.tor L L') → (∀ x ∈ La D B.tor L L', ∃ (n : ℕ) (A : Matrix (Fin N') (Fin N) D.host.E), 0 < n ∧ x = δ • embV D B.tor A ∧ (n : D.host.E) • A ∈ YYl D L L') → S.AlgJets δ₀ (fun z => F (e.symm z)) := by
  first | exact @GlobalTheory.algJets_of_taylor | exact GlobalTheory.algJets_of_taylor | (intros; apply GlobalTheory.algJets_of_taylor <;> assumption)
end _root_.GlobalTheory.T
