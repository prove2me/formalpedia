-- Prove2me | solution 1 for GlobalTheory.KZ.ES.RootGal.lev_sl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:46:06.216717+00:00
-- url     : https://prove2.me/submissions/9e162f2e-bd90-45db-a14c-b700fec9f312

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES.RootGal
theorem _root_.solution (X : Tower Ω ε) {M : ℕ} {f : X.K} (hf : Lev X M f) (γ : SL(2, ℤ)) :
    Lev X M (X.sl (ofSL γ) f) := by
  intro δ hδ
  have h : γ * δ = (γ * δ * γ⁻¹) * γ := by group
  rw [← X.sl_mul, ← map_mul, h, map_mul, X.sl_mul, hf _ ((CongruenceSubgroup.Gamma_normal M).conj_mem δ hδ γ)]
end GlobalTheory.KZ.ES.RootGal
