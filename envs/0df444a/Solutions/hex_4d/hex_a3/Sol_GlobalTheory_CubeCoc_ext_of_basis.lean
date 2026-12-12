-- Prove2me | solution 1 for GlobalTheory.CubeCoc.ext_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:01:26.661291+00:00
-- url     : https://prove2.me/submissions/9653165d-7e3d-40ad-bbdc-b190c4afb1c1

import Mathlib
import Definitions.hex_39.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricTwoCocycleFreeAbelianIsCoboundary
import Definitions.hex_7b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleTrivialization
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CubeCoc
namespace GlobalTheory.CubeCoc
theorem _root_.solution {X : Type} [AddCommGroup X] {ι : Type} (bs : Module.Basis ι ℤ X)
    {M : Type} [AddCommGroup M] (φ ψ : X → M) (hφ : ∀ a b, φ (a + b) = φ a + φ b)
    (hψ : ∀ a b, ψ (a + b) = ψ a + ψ b) (h : ∀ i, φ (bs i) = ψ (bs i)) : ∀ a, φ a = ψ a := by
  have e := bs.ext (f₁ := (AddMonoidHom.mk' φ hφ).toIntLinearMap)
    (f₂ := (AddMonoidHom.mk' ψ hψ).toIntLinearMap) h
  intro a
  exact LinearMap.congr_fun e a
end GlobalTheory.CubeCoc
