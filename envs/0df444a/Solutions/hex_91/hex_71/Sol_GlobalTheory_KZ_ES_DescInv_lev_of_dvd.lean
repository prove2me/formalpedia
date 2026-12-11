-- Prove2me | solution 1 for GlobalTheory.KZ.ES.DescInv.lev_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T23:47:44.842873+00:00
-- url     : https://prove2.me/submissions/509a5ef9-84e5-46c8-88fe-9632aa1cf803

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_b6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassInvariantDescentCoprimeLevelModPowStatement
import Definitions.hex_ad.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPowStatement
import Definitions.hex_b9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelPowPrimeFourthPowerDescent
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.DescInv
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
theorem solution {X : Tower Ω ε} {a b : ℕ} (h : a ∣ b) {f : X.K} (hf : Lev X a f) : Lev X b f := by
  unfold Lev at *
  intro γ hγ
  refine hf γ ?_
  rw [CongruenceSubgroup.Gamma_mem] at hγ ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hγ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e := congrArg (ZMod.castHom h (ZMod a)) h1
    rw [map_one] at e
    simpa using e
  · simpa using congrArg (ZMod.castHom h (ZMod a)) h2
  · simpa using congrArg (ZMod.castHom h (ZMod a)) h3
  · have e := congrArg (ZMod.castHom h (ZMod a)) h4
    rw [map_one] at e
    simpa using e
