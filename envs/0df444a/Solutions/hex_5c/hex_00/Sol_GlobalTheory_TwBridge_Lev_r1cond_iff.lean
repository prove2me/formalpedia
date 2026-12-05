-- Prove2me | solution 1 for GlobalTheory.TwBridge.Lev.r1cond_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:32:39.586708+00:00
-- url     : https://prove2.me/submissions/62c0176b-1810-4392-8794-59a37031fadf

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_29.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSymmEntry
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_2a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPattern
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRation
import Theorems.hex_87.hex_25.Thm_GlobalTheory_TwBridge_Lev_apply_sum
import Theorems.hex_fd.hex_ac.Thm_GlobalTheory_TwBridge_Lev_eN_eq
import Theorems.hex_d8.hex_0c.Thm_GlobalTheory_TwBridge_Lev_eN_eq_zero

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
theorem solution {n c : ℕ} (γ : (Fin (n + c) → E) ≃ₗ[E] (Fin (n + c) → E)) :
    Loc.R1cond E n c γ ↔ ∀ l l' : Fin (n + c), ((n ≤ l.val ∧ l'.val ≤ l.val) ∨ l'.val = n) →
      γ (Pi.single l' 1) l = if l = l' then 1 else 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩ l l' h
    rcases h with ⟨ha, hb⟩ | ha
    · by_cases hl : l'.val < n
      · rw [if_neg (by rintro rfl; omega)]
        refine h1 0 (Pi.single l' 1) (fun m hm => ?_) l (by simpa using ha)
        rw [Pi.single_eq_of_ne]
        rintro rfl
        exact hm (by simpa using hl)
      · obtain ⟨i, hi⟩ : ∃ i, l'.val = n + i := ⟨l'.val - n, by omega⟩
        have := h3 i l (by simp only [Set.mem_setOf_eq]; omega)
        rw [← hi, eN_eq, Pi.sub_apply, sub_eq_zero] at this
        rw [this, Pi.single_apply]
    · rw [show Loc.eN E (n + c) n = Pi.single l' 1 from by rw [← eN_eq, ha]] at h2
      rw [h2, Pi.single_apply]
  · intro h
    refine ⟨fun i v hv l hl => ?_, ?_, fun i l hl => ?_⟩
    · rw [apply_sum]
      refine Finset.sum_eq_zero fun l' _ => ?_
      simp only [Set.mem_setOf_eq] at hl
      by_cases h' : l'.val < n + i
      · rw [h l l' (Or.inl ⟨by omega, by omega⟩), if_neg (by rintro rfl; omega), zero_mul]
      · rw [hv l' h', mul_zero]
    · by_cases hn : n < n + c
      · have := eN_eq (E := E) (⟨n, hn⟩ : Fin (n + c))
        rw [show Loc.eN E (n + c) n = _ from this]
        funext l
        rw [h l _ (Or.inr rfl), Pi.single_apply]
      · rw [eN_eq_zero (by omega), map_zero]
    · simp only [Set.mem_setOf_eq] at hl
      have hn : n + i < n + c := by have := l.2; omega
      have := eN_eq (E := E) (⟨n + i, hn⟩ : Fin (n + c))
      rw [show Loc.eN E (n + c) (n + i) = _ from this, Pi.sub_apply, h l _ (Or.inl ⟨by omega, by simp only; omega⟩),
        Pi.single_apply, sub_self]
