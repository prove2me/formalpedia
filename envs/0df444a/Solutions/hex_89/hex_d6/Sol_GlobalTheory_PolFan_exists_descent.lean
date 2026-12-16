-- Prove2me | solution 1 for GlobalTheory.PolFan.exists_descent
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T04:13:05.175422+00:00
-- url     : https://prove2.me/submissions/b188dffb-3f7c-41fa-b8f9-8b564d90c644

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStarDepthSetThroughRadicalFreePresentation
import Theorems.hex_d8.hex_31.Thm_GlobalTheory_CompIdem_exists_descent
import Theorems.hex_8c.hex_62.Thm_GlobalTheory_DegKer_exists_descent
import Theorems.hex_00.hex_31.Thm_GlobalTheory_DescTheta_exists_descent
import Theorems.hex_e1.hex_19.Thm_GlobalTheory_HomDerivDescent_exists_descent
import Theorems.hex_0c.hex_f8.Thm_GlobalTheory_KeyGalDesc_exists_descent
import Theorems.hex_ba.hex_2d.Thm_GlobalTheory_LevelExpansion_exists_descent
import Theorems.hex_50.hex_fa.Thm_GlobalTheory_LinDescent_exists_descent
import Theorems.hex_2d.hex_5b.Thm_GlobalTheory_PointDescent_exists_descent
import Theorems.hex_6f.hex_d4.Thm_GlobalTheory_SpecialTorsion_exists_descent
import Theorems.hex_b4.hex_b2.Thm_GlobalTheory_UT_PullDescent_exists_descent
import Theorems.hex_36.hex_bb.Thm_GlobalTheory_UU_PackageDescent_exists_descent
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
theorem solution {X X₁ M F' : Type} [AddCommGroup X] [AddCommGroup X₁] [AddCommGroup M] [iM : Module ℤ M]
    [FunLike F' X X₁] [AddMonoidHomClass F' X X₁] (q : F') (hq : Function.Surjective q) (F : X →ₗ[ℤ] X →ₗ[ℤ] M)
    (hL : ∀ x, q x = 0 → ∀ y, F x y = 0) (hR : ∀ x, q x = 0 → ∀ y, F y x = 0) :
    ∃ F₁ : X₁ →ₗ[ℤ] X₁ →ₗ[ℤ] M, ∀ a b, F₁ (q a) (q b) = F a b := by
  classical
  obtain rfl : iM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  let s := Function.surjInv hq
  have hs : ∀ a, q (s a) = a := Function.surjInv_eq hq
  have eL : ∀ x x', q x = q x' → ∀ y, F x y = F x' y := by
    intro x x' e y
    have := hL (x - x') (by rw [map_sub, e, sub_self]) y
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
  have eR : ∀ y y', q y = q y' → ∀ x, F x y = F x y' := by
    intro y y' e x
    have := hR (y - y') (by rw [map_sub, e, sub_self]) x
    rwa [map_sub, sub_eq_zero] at this
  refine ⟨LinearMap.mk₂ ℤ (fun a b => F (s a) (s b)) ?_ ?_ ?_ ?_, ?_⟩
  · intro a a' b
    rw [eL (s (a + a')) (s a + s a') (by rw [map_add, hs, hs, hs]), map_add, LinearMap.add_apply]
  · intro c a b
    rw [eL (s (c • a)) (c • s a) (by rw [map_zsmul, hs, hs]), map_smul, LinearMap.smul_apply]
  · intro a b b'
    rw [eR (s (b + b')) (s b + s b') (by rw [map_add, hs, hs, hs]), map_add]
  · intro c a b
    rw [eR (s (c • b)) (c • s b) (by rw [map_zsmul, hs, hs])]
    exact LinearMap.map_smul _ _ _
  · intro a b
    simp only [LinearMap.mk₂_apply]
    rw [eL (s (q a)) a (hs _), eR (s (q b)) b (hs _)]
