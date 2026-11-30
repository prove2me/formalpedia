-- Prove2me | solution 1 for PositivityTheory.Xgn.torus_uniformization_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:14:28.548799+00:00
-- url     : https://prove2.me/submissions/04a6e306-e55a-4275-b34f-7f596e670d7f

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d7.hex_e6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompact
import Theorems.hex_06.hex_1e.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_bdd_appLE
import Theorems.hex_95.hex_a2.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_bdd_of_integral
import Theorems.hex_10.hex_a9.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_bdd_XQ
import Theorems.hex_e3.hex_a0.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_limit
import Theorems.hex_48.hex_cb.Thm_PositivityTheory_Xgn_TorusUniformizationCompact_chart
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)]
    (y : (Σ k, J k) → Ω) (ξ : Sp Ω ⟶ X), (∀ q : X, genPt ξ ⤳ q) →
    CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → ∀ (Z' : Scheme.{0}) (f : Z' ⟶ XQ X), IsFinite f →
    @CompactSpace (Sp ℂ ⟶ Z') (anTop Z') := by
  intro X Ω _ K _ J _ y ξ hall tie Z' f hf
  classical
  let _ := anTop Z'
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun F _ => ?_⟩
  obtain ⟨U, hU, hFU, hb⟩ := PositivityTheory.Xgn.TorusUniformizationCompact.chart hall tie F
    (fun z => (z ≫ f) ≫ XQ.fst X)
  have haff : IsAffineHom (XQ.fst X) :=
    (isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (toZ X) (toZ (Sp ℚ))).flip inferInstance :)
  have hW : IsAffineOpen (XQ.fst X ⁻¹ᵁ U) := hU.preimage _
  have hW' : IsAffineOpen (f ⁻¹ᵁ (XQ.fst X ⁻¹ᵁ U)) := hW.preimage _
  have h1 := PositivityTheory.Xgn.TorusUniformizationCompact.bdd_XQ hU (p := fun z => z ≫ f) hb
  obtain ⟨z, hz⟩ := PositivityTheory.Xgn.TorusUniformizationCompact.limit hW' F hFU (fun t =>
    PositivityTheory.Xgn.TorusUniformizationCompact.bdd_of_integral (f.app _).hom (fun r => by
      rw [Scheme.Hom.app_eq_appLE]
      exact PositivityTheory.Xgn.TorusUniformizationCompact.bdd_appLE f le_rfl (h1 r))
      ((IsFinite.finite_app f _ hW).to_isIntegral t))
  exact ⟨z, Set.mem_univ _, hz⟩
end PositivityTheory.Xgn
