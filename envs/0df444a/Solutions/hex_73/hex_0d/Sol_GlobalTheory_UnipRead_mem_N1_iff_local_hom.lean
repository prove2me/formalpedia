-- Prove2me | solution 1 for GlobalTheory.UnipRead.mem_N1_iff_local_hom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:30:57.660424+00:00
-- url     : https://prove2.me/submissions/f44a6cd1-40c7-4834-895f-382d35902fa3

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_10.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemN1IffLocalHom
import Theorems.hex_59.hex_32.Thm_GlobalTheory_UnipRead_fixX_of_unip
import Theorems.hex_28.hex_b7.Thm_GlobalTheory_UnipRead_inN_iff
import Theorems.hex_08.hex_2d.Thm_GlobalTheory_UnipRead_r1cond_of_unip
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_UnipRead_unip_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
noncomputable section
open GlobalTheory GlobalTheory.UnipRead
variable {E : Type} [Field E] {M c : ℕ}
theorem solution : ∀ {E k : Type} [Field E] [Field k] (ι : E →+* k) {A : Type} [Fintype A] [DecidableEq A] {M c c' : ℕ}
    (e : A ⊕ Fin c ≃ Fin (M + c')), c' = c → (∀ i : Fin c, (e (Sum.inr i)).val = M + i.val) →
    ∀ x : Sp E (M + c') ≃ₗ[E] Sp E (M + c'), x ∈ Loc.N1 E M c' ↔ locHom ι e x ∈ N k A c 1 := by
  intro E k _ _ ι A _ _ M c c' e hcc he x
  subst hcc
  rw [Model.mem_N_iff, inN_iff ι e he]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact unip_of h1 h2
  · intro h
    have hN : locHom ι e x ∈ N k A c' 1 := Model.mem_N_iff.2 ((inN_iff ι e he x).2 h)
    have hinv : Unip x⁻¹ := by
      rw [← inN_iff ι e he, map_inv]
      exact Model.mem_N_iff.1 (inv_mem hN)
    exact ⟨⟨r1cond_of_unip h, r1cond_of_unip hinv⟩, fixX_of_unip h⟩
