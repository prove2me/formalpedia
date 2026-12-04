-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.min_irred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:36:31.772487+00:00
-- url     : https://prove2.me/submissions/db708aec-2c86-4d8d-9798-8626e50823a9

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_be.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneParameterSubgroupExists
import Definitions.hex_91.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_MatrixConjugateSums_Summand
import Theorems.hex_70.hex_c8.Thm_PositivityTheory_Rg_Cz_J_stab_orth
import Theorems.hex_76.hex_c1.Thm_PositivityTheory_Rg_Cz_J_stab_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {I G : Type} [Fintype I] [DecidableEq I] (T : G → Matrix I I ℂ)
variable {T}
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution (hadj : ∀ g, ∃ g', T g' = (T g)ᴴ) {D : Submodule ℂ (I → ℂ)} {v₀ : I → ℂ}
    {S : Submodule ℂ (EuclideanSpace ℂ I)} (hS : Good T D v₀ S)
    (hmin : ∀ S', Good T D v₀ S' → Module.finrank ℂ S ≤ Module.finrank ℂ S')
    {A : Submodule ℂ (EuclideanSpace ℂ I)} (hA : Stab T A) (hAS : A ≤ S) : A = ⊥ ∨ A = S := by
  by_cases hg : ∃ w ∈ A, ⟪w, WithLp.toLp 2 v₀⟫_ℂ ≠ 0
  · exact Or.inr (Submodule.eq_of_le_of_finrank_le hAS (hmin A ⟨hA, fun v hv => hS.2.1 v (hAS hv), hg⟩))
  · left
    push_neg at hg
    have hB : Stab T (Aᗮ ⊓ S) := stab_inf (stab_orth hadj hA) hS.1
    have hsum := Submodule.finrank_add_inf_finrank_orthogonal hAS
    by_cases hg' : ∃ w ∈ Aᗮ ⊓ S, ⟪w, WithLp.toLp 2 v₀⟫_ℂ ≠ 0
    · have := hmin _ ⟨hB, fun v hv => hS.2.1 v hv.2, hg'⟩
      exact Submodule.finrank_eq_zero.1 (by omega)
    · exfalso
      push_neg at hg'
      obtain ⟨w, hw, hne⟩ := hS.2.2
      rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hAS] at hw
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hw
      rw [inner_add_left, hg x hx, hg' y hy, add_zero] at hne
      exact hne rfl
end PositivityTheory.Rg.Cz.J
