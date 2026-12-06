-- Prove2me | solution 1 for GlobalTheory.TwBridge.Lev.r1cond_iff_inR
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:41:02.601827+00:00
-- url     : https://prove2.me/submissions/5318023b-6a45-4eef-b163-809f5ccb5a49

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_29.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSymmEntry
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_2a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPattern
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRation
import Theorems.hex_5c.hex_00.Thm_GlobalTheory_TwBridge_Lev_r1cond_iff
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
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.Lev
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {A : Type} [Fintype A] [DecidableEq A] {n c : ℕ} {pos : A → ℕ}
theorem solution (hpos : ∀ a, pos a < n) {e : A ⊕ Fin c ≃ Fin (n + c)} (he : IsOrd (yPos pos n) e)
    (γ : (Fin (n + c) → E) ≃ₗ[E] (Fin (n + c) → E)) : Loc.R1cond E n c γ ↔ InR (toLoc ι e e γ.toLinearMap) := by
  have h1 : ∀ a, (e (.inl a)).val < n := fun a => by rw [he]; exact hpos a
  have h2 : ∀ i, (e (.inr i)).val = n + i.val := fun i => he _
  have key : ∀ a b, toLoc ι e e γ.toLinearMap a b = (1 : Matrix _ _ k) a b ↔
      γ (Pi.single (e b) 1) (e a) = if e a = e b then 1 else 0 := fun a b => by
    rw [← ι.injective.eq_iff, Matrix.one_apply]
    simp [toLoc, apply_ite ι]
  rw [r1cond_iff]
  constructor
  · intro h
    refine ⟨fun l s => ?_, fun r i hl => (key _ _).2 (h _ _ ?_)⟩
    · have := h1 s
      have := h2 l
      rw [(key _ _).2 (h _ _ (Or.inl ⟨by omega, by omega⟩))]
      simp
    · have := h2 i
      rcases r with r | r
      · simp only [RootEx.lev, Sum.elim_inl, Sum.elim_inr] at hl
        right; omega
      · simp only [RootEx.lev, Sum.elim_inr] at hl
        have := h2 r
        left; omega
  · intro h l l' hl
    obtain ⟨a, rfl⟩ := e.surjective l
    obtain ⟨b, rfl⟩ := e.surjective l'
    refine (key _ _).1 ?_
    rcases b with b | i
    · have := h1 b
      rcases a with a | a
      · have := h1 a; omega
      · rw [h.1]; simp
    · refine h.2 a i ?_
      have := h2 i
      rcases a with a | a
      · have := h1 a
        simp only [RootEx.lev, Sum.elim_inl, Sum.elim_inr]; omega
      · have := h2 a
        simp only [RootEx.lev, Sum.elim_inr]; omega
