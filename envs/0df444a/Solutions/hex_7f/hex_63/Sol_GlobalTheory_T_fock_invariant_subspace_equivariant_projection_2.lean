-- Prove2me | solution 2 for GlobalTheory.T.fock_invariant_subspace_equivariant_projection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:19.330854+00:00
-- url     : https://prove2.me/submissions/afa4a5c7-caaf-4069-9315-6a1d2de6ae3b

import Mathlib
import Definitions.hex_b2.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockInvariantSubspaceEquivariantProjection
import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_28.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockInvariantSubspaceEquivariantProjectionStatement
import Theorems.hex_96.hex_1f.Thm_GlobalTheory_FockProj_exists_equivariant_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q r s : ℕ) (W : Submodule ℂ (Pol p q r s)), (∀ Z, ∀ f ∈ W, fockAct1 p q r s Z f ∈ W) → (∀ f ∈ W, ∀ n, homogeneousComponent n f ∈ W) → ∃ π : Pol p q r s →ₗ[ℂ] Pol p q r s, (∀ f, π f ∈ W) ∧ (∀ f ∈ W, π f = f) ∧ ∀ Z f, π (fockAct1 p q r s Z f) = fockAct1 p q r s Z (π f) := by
  first | exact @GlobalTheory.FockProj.exists_equivariant_proj | exact GlobalTheory.FockProj.exists_equivariant_proj | (intros; apply GlobalTheory.FockProj.exists_equivariant_proj <;> assumption)
end _root_.GlobalTheory.T
