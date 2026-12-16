-- Prove2me | solution 1 for GlobalTheory.T.polyhedralPolarisation_face_cut_isCell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:33:23.591719+00:00
-- url     : https://prove2.me/submissions/f485e48e-46ec-4aa4-b330-1e33ec8fd49e

import Mathlib
import Definitions.hex_76.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyhedralPolarisationFaceCutIsCell
import Mathlib
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_ef.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyhedralPolarisationFaceCutIsCellStatement
import Theorems.hex_fd.hex_1d.Thm_GlobalTheory_PolFan_FaceCutCell_isCell_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (ψ : InvFun (𝓞 E)) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X], IsPolyFanOn H.bar ψ X → Dominates H.bar X → ∀ (m m' : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (s : Fin m' ↪ Fin m) (h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ), IsCell H.bar ψ γ → IsFaceCut γ s h → IsCell H.bar ψ (fun i => γ (s i)) := by
  first | exact @GlobalTheory.PolFan.FaceCutCell.isCell_comp | exact GlobalTheory.PolFan.FaceCutCell.isCell_comp | (intros; apply GlobalTheory.PolFan.FaceCutCell.isCell_comp <;> assumption)
end _root_.GlobalTheory.T
