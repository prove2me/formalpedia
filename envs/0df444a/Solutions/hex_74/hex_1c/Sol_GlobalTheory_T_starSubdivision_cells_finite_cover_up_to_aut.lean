-- Prove2me | solution 1 for GlobalTheory.T.starSubdivision_cells_finite_cover_up_to_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:58:57.471553+00:00
-- url     : https://prove2.me/submissions/4f89165c-c054-4dfc-b700-ae1124c63166

import Mathlib
import Definitions.hex_5a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionCellsFiniteCoverUpToAut
import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_7c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealConeCoveredByStarAtPointStatement
import Definitions.hex_88.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionCellsFiniteCoverUpToAutStatement
import Theorems.hex_6c.hex_d7.Thm_GlobalTheory_PolFan_isStarOf_finite_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (ψ w ψ' : InvFun (𝓞 E)), IsPolyFan H.bar q ψ → IsCentreSet H.bar q ψ w → IsStarOf H.bar q ψ w ψ' → ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Module.finrank (𝓞 E) X ≤ q → ∃ S : Set (LinearMap.BilinForm ℤ X), S.Finite ∧ ∀ B ∈ psdCone H.bar X, ∃ (e : X ≃ₗ[𝓞 E] X) (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (c : Fin m → ℝ), IsCell H.bar ψ' γ ∧ (∀ i, γ i ∈ S) ∧ (∀ i, 0 ≤ c i) ∧ pullR e.toLinearMap B = ∑ i, c i • toReal (γ i) := by
  first | exact @GlobalTheory.PolFan.isStarOf_finite_cover | exact GlobalTheory.PolFan.isStarOf_finite_cover | (intros; apply GlobalTheory.PolFan.isStarOf_finite_cover <;> assumption)
end _root_.GlobalTheory.T
