-- Prove2me | solution 1 for GlobalTheory.normalFamily_orthogonal_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:39:48.334283+00:00
-- url     : https://prove2.me/submissions/debab8ee-dc57-45d5-9457-b2b5a65eb1e0

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Theorems.hex_fd.hex_f3.Thm_GlobalTheory_NormalFamily_eigenspace_isOrtho
import Theorems.hex_70.hex_01.Thm_GlobalTheory_NormalFamily_maxGenEigenspace_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
section Eig
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable {op : I → End K V}
end Eig
end Formalism.L2.Col
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory
theorem solution :
    ∀ {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (op : I → Module.End ℂ E), PairComm op → (∀ i, ∃ i', op i' = LinearMap.adjoint (op i)) → (∀ x, eigAt op x = ⨅ i, (op i).eigenspace (x i)) ∧ (⨆ x, eigAt op x) = ⊤ ∧ ∀ x x', x ≠ x' → eigAt op x ⟂ eigAt op x' := by
  intro E I _ _ _ op hc hadj
  have hn : ∀ i, Commute (op i) (LinearMap.adjoint (op i)) := fun i => by
    obtain ⟨i', hi'⟩ := hadj i
    rw [← hi']
    exact hc i i'
  have h1 : ∀ x, eigAt op x = ⨅ i, (op i).eigenspace (x i) := fun x =>
    iInf_congr fun i => NormalFamily.maxGenEigenspace_eq (hn i) (x i)
  refine ⟨h1, iSup_eigAt_eq_top hc fun i => Module.End.iSup_maxGenEigenspace_eq_top (op i), ?_⟩
  intro x x' hx
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  rw [h1, h1]
  exact (NormalFamily.eigenspace_isOrtho (hn i) hi).mono (iInf_le _ i) (iInf_le _ i)
