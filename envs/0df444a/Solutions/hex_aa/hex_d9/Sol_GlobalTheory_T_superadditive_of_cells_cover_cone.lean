-- Prove2me | solution 1 for GlobalTheory.T.superadditive_of_cells_cover_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:35:41.194128+00:00
-- url     : https://prove2.me/submissions/85a29d58-cbf9-42fc-bc4e-16de554d9fab

import Mathlib
import Definitions.hex_61.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuperadditiveOfCellsCoverCone
import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_4f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegCombOfMemPsdCone
import Definitions.hex_67.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuperadditiveOfCellsCoverConeStatement
import Theorems.hex_fd.hex_2d.Thm_GlobalTheory_PolFan_CoverSuper_superadd_of_cover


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
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (φ : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X], (∀ B ∈ psdCone bar X, ∃ (e : X ≃ₗ[O] X) (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (c : Fin m → ℝ), IsCell bar φ γ ∧ (∀ i, 0 ≤ c i) ∧ pullR e.toLinearMap B = ∑ i, c i • toReal (γ i)) → ∀ B ∈ psdCone bar X, ∀ B' ∈ psdCone bar X, evalR φ B + evalR φ B' ≤ evalR φ (B + B') := by
  first | exact @GlobalTheory.PolFan.CoverSuper.superadd_of_cover | exact GlobalTheory.PolFan.CoverSuper.superadd_of_cover | (intros; apply GlobalTheory.PolFan.CoverSuper.superadd_of_cover <;> assumption)
end _root_.GlobalTheory.T
