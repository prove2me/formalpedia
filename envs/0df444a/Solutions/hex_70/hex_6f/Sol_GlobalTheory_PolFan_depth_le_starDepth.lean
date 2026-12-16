-- Prove2me | solution 1 for GlobalTheory.PolFan.depth_le_starDepth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:31:03.433375+00:00
-- url     : https://prove2.me/submissions/84d751bf-e711-418e-ba48-61f9245f80f9

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_63.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthSetBddAboveOfUniqueCentreStatement
import Definitions.hex_11.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStarDepthSetThroughRadicalFreePresentationStatement
import Definitions.hex_ff.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentreDepthLeStarDepthOfCell
import Theorems.hex_f4.hex_c6.Thm_GlobalTheory_PolFan_starDepth_eval_nonneg
import Theorems.hex_32.hex_ad.Thm_GlobalTheory_T_mem_starDepthSet_through_radicalFree_presentation
import Theorems.hex_7f.hex_07.Thm_GlobalTheory_T_starDepthSet_bddAbove_of_unique_centre
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan
namespace GlobalTheory.PolFan
theorem _root_.solution : ∀ (O : Type) [CommRing O] (bar : O → O) (ψ w : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ) (v : LinearMap.BilinForm ℤ X) (t : ℝ), IsCell bar ψ γ → B ∈ rcone γ → v ∈ balForms bar X → (∀ y, 0 ≤ v y y) → w.evalZ v = 1 → InRCone γ v → v ≠ 0 → (∀ v' ∈ balForms bar X, (∀ y, 0 ≤ v' y y) → w.evalZ v' = 1 → InRCone γ v' → v' = v) → 0 ≤ t → B - t • toReal v ∈ rcone γ → t ≤ evalR (starDepth bar ψ w) B := by
  intro O _ bar ψ w X _ _ _ m γ B v t hγ hB hv hvp hvw hvc hv0 huniq ht hBt
  rcases ht.eq_or_lt with rfl | ht
  · exact starDepth_eval_nonneg _
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' O X
  show t ≤ (starDepth bar ψ w).eval X (fun a b => B a b)
  rw [InvFun.eval_eq _ hπ]
  exact le_csSup (GlobalTheory.T.starDepthSet_bddAbove_of_unique_centre O bar ψ w X m γ B v hγ hB hv hvp hv0 huniq n π hπ)
    (GlobalTheory.T.mem_starDepthSet_through_radicalFree_presentation O bar ψ w X m γ B v t hγ hB hv hvp hvw hvc ht hBt n π hπ)
end GlobalTheory.PolFan
