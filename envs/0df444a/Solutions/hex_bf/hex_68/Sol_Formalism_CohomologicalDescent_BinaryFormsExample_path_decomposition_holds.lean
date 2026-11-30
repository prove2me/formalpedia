-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.path_decomposition_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:51:21.547162+00:00
-- url     : https://prove2.me/submissions/713b6987-7b9c-44c2-b840-04561f2caa33

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_b7.hex_ed.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_path_shape_holds
import Theorems.hex_9f.hex_b7.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : PathDecomp := by
  intro K P M q _ _ _ _ _ EM n p lam2 htop hcol
  rw [eq_top_iff]
  have h1 : (⊤ : Submodule K (Sym (Fin q × P) n → M)) =
      ⨆ tau, (PathSpace K (P := P) EM n lam2 tau).map (toSym K) := by
    rw [← Submodule.map_iSup, htop, Submodule.map_top, LinearMap.range_eq_top.2 (toSym_surjective (k := K))]
  rw [h1]
  refine iSup_le fun tau => ?_
  by_cases hc : ∃ b : Fin q, ∃ j < tau b, p < LD.colLen lam2 tau j
  · rintro _ ⟨z, hz, rfl⟩
    rw [hcol tau hc z hz]; exact Submodule.zero_mem _
  · by_cases hp : ∃ (κ : ℕ → Fin q → ℕ) (ρ : Fin n → Fin q), IsPath n lam2 tau κ ρ
    · obtain ⟨κ, ρ, hp⟩ := hp
      have hmem : tau ∈ shapesAll p n lam2 := by
        obtain ⟨-, hb, hs⟩ := path_shape_holds q n lam2 tau κ ρ hp
        unfold shapesAll
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun a => Finset.mem_Icc.2 (hb a), fun a b hab => ?_, hs, fun b j hj => ?_⟩
        · have := hp.dom n le_rfl
          rw [hp.stop] at this
          exact this hab
        · by_contra hlt
          exact hc ⟨b, j, hj, not_le.1 hlt⟩
      exact le_iSup₂_of_le (f := fun tau (_ : tau ∈ shapesAll p n lam2) =>
        (PathSpace K (P := P) EM n lam2 tau).map (toSym K)) tau hmem le_rfl
    · have h0 : PathSpace K (P := P) EM n lam2 tau = ⊥ := by
        unfold PathSpace
        rw [Submodule.span_eq_bot]
        rintro x ⟨κ, ρ, h, -⟩
        exact absurd ⟨κ, ρ, h⟩ hp
      rw [h0, Submodule.map_bot]; exact bot_le
end Formalism.CohomologicalDescent.BinaryFormsExample
