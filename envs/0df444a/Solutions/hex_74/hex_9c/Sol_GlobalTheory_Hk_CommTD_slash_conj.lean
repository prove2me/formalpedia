-- Prove2me | solution 1 for GlobalTheory.Hk.CommTD.slash_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:14:44.506368+00:00
-- url     : https://prove2.me/submissions/ce424086-3cce-4012-8b64-f11d41c7f234

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.CommTD
namespace GlobalTheory.Hk.CommTD
theorem _root_.solution {q : ℕ} (hq : 0 < q) (k : ℤ) (w ρ δ : SL(2, ℤ)) (g : ℍ → ℂ) {x y : Option (Fin q)}
    (h : ρ.1 * rep q w x = δ.1 * rep q w y * ρ.1) :
    (g ∣[k] ρ) ∣[k] repG hq w x = ((g ∣[k] δ) ∣[k] repG hq w y) ∣[k] ρ := by
  rw [SL_slash, SL_slash, SL_slash, ← SlashAction.slash_mul, ← SlashAction.slash_mul, ← SlashAction.slash_mul]
  congr 1
  apply Units.ext
  have := congrArg (Int.castRingHom ℝ).mapMatrix h
  rw [map_mul, map_mul, map_mul, mul_assoc] at this
  simp only [Units.val_mul]
  exact this
end GlobalTheory.Hk.CommTD
