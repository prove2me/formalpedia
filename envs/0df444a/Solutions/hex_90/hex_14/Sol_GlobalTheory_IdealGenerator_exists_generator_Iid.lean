-- Prove2me | solution 1 for GlobalTheory.IdealGenerator.exists_generator_Iid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:38:34.61499+00:00
-- url     : https://prove2.me/submissions/4543230e-8607-4fe7-8c0d-34f7831bfb0c

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_af.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorCmDifferentIdealScaled
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_IdealGenerator_exists_gen_and
import Theorems.hex_43.hex_08.Thm_GlobalTheory_IdealGenerator_isFractional_Iid
import Theorems.hex_75.hex_40.Thm_GlobalTheory_IdealGenerator_Iid_ne_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators nonZeroDivisors
open GlobalTheory GlobalTheory.IdealGenerator
namespace GlobalTheory.IdealGenerator
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)), cc ≠ ⊥ → ∀ P : Ideal (𝓞 D.host.E), P.IsMaximal → ∃ t₀ ∈ Iid D cc, (∀ t ∈ Iid D cc, ∃ a : 𝓞 D.host.E, t - a • t₀ ∈ P • Iid D cc) ∧ ∀ θ : D.host.E, ¬ IntE D θ → (∀ p ∈ P, IntE D (p • θ)) → ∀ a : 𝓞 D.host.E, a • (t₀ * θ) ∈ Iid D cc → a ∈ P := by
  intro D cc hc P hP
  exact exists_gen_and P hP ⟨Iid D cc, isFractional_Iid D cc⟩
    (fun h => Iid_ne_bot D cc hc (FractionalIdeal.coeToSubmodule_eq_bot.2 h))
end GlobalTheory.IdealGenerator
