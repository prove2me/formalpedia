-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.TensIrr.form_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:21:17.336261+00:00
-- url     : https://prove2.me/submissions/3ebbd13f-88e6-4439-af6b-d9a07e45c0ff

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.TensIrr
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
namespace Formalism.L2.SG.Pf.IdBlocks2.TensIrr
theorem _root_.solution [FiniteDimensional ℂ U] [Nontrivial U] (A : Set (U →ₗ[ℂ] U))
    (hiso : ∀ a ∈ A, ∀ p q, ⟪a p, a q⟫_ℂ = ⟪p, q⟫_ℂ) (hsurj : ∀ a ∈ A, Function.Surjective a)
    (hirr : ∀ S : Submodule ℂ U, (∀ a ∈ A, ∀ x ∈ S, a x ∈ S) → S = ⊥ ∨ S = ⊤)
    (M : U →ₗ[ℂ] U) (hM : ∀ a ∈ A, ∀ p q, ⟪a p, M (a q)⟫_ℂ = ⟪p, M q⟫_ℂ) :
    ∃ c : ℂ, ∀ x, M x = c • x := by
  have hcomm : ∀ a ∈ A, ∀ q, M (a q) = a (M q) := by
    intro a ha q
    apply ext_inner_left ℂ
    intro y
    obtain ⟨p, rfl⟩ := hsurj a ha y
    rw [hM a ha p q, hiso a ha p (M q)]
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue M
  refine ⟨c, ?_⟩
  have hS : ∀ a ∈ A, ∀ x ∈ Module.End.eigenspace M c, a x ∈ Module.End.eigenspace M c := by
    intro a ha x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hcomm a ha x, hx, map_smul]
  rcases hirr (Module.End.eigenspace M c) hS with h | h
  · exact absurd h (Module.End.hasEigenvalue_iff.mp hc)
  · intro x
    have hx : x ∈ Module.End.eigenspace M c := by rw [h]; exact Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.mp hx
end Formalism.L2.SG.Pf.IdBlocks2.TensIrr
