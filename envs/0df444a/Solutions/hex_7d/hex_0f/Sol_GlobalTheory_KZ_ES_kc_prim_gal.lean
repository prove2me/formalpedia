-- Prove2me | solution 1 for GlobalTheory.KZ.ES.kc_prim_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:11:10.179145+00:00
-- url     : https://prove2.me/submissions/1550337e-b114-4f02-9c27-938b1c77d79e

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_2c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NqSubGalSmall
import Definitions.hex_bb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerCongruenceFrobeniusDiagStatement
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTranslateNormProductEqOfDvdStatement
import Definitions.hex_f0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveQuotientLevelPrimeToStatement
import Definitions.hex_e9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerCongruenceModularFunctionTowerLevel
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_KZ_ES_kc_val_one_of_inv
import Theorems.hex_8f.hex_b8.Thm_GlobalTheory_KZ_ES_kc_inv_of_val_one
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES
theorem _root_.solution (X : Tower Ω ε) (V : ValuationSubring Ω) (s : Ω ≃ₐ[ℚ] Ω) (hs : ∀ x ∈ V, s x ∈ V)
    {a : X.K} (ha : Prim X V a) : Prim X V (X.gal s a) := by
  obtain ⟨hI, r, hr⟩ := ha
  refine ⟨fun r' => by rw [X.gal_exp]; exact hs _ (hI r'), r, ?_⟩
  rw [X.gal_exp]
  obtain ⟨h1, h2, h3⟩ := kc_inv_of_val_one hr
  exact kc_val_one_of_inv (hs _ h1) (by rw [← map_inv₀]; exact hs _ h2) (by simpa using h3)
end GlobalTheory.KZ.ES
