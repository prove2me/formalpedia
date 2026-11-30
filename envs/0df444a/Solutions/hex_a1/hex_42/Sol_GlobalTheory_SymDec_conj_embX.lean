-- Prove2me | solution 1 for GlobalTheory.SymDec.conj_embX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:06:10.234947+00:00
-- url     : https://prove2.me/submissions/f06f8255-636b-4a1c-a270-bee0ceef0854

import Mathlib
import Definitions.hex_79.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLevelIffSymmetricPositionEntryPattern
import Definitions.hex_e9.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnesRepresent
import Definitions.hex_51.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypeFrameConjugationDecomposition
import Theorems.hex_57.hex_61.Thm_GlobalTheory_SymDec_ordZ_inl
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_SymDec_ordZ_inr
import Theorems.hex_63.hex_04.Thm_GlobalTheory_SymDec_conj_reGL_val
import Theorems.hex_f5.hex_f0.Thm_GlobalTheory_RootEx_Radical_embX_val
import Theorems.hex_b6.hex_5c.Thm_GlobalTheory_StepData_reGL_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SymDec
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
variable {k : Type} [Field k] {κ c : ℕ} (t : Type) [Fintype t] [DecidableEq t]
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.SymDec
theorem _root_.solution (ϖ : kˣ) (hc : 0 + c = c) (γ : GL (Fin κ) k) :
    (typeFrame ϖ (stdOrd (Fin κ) t 0 c hc)).conj (reGL (ixZero (Fin κ ⊕ Fin c) t) (embX c γ)) =
      embX c (reGL (epsZ t) γ) := by
  have hs1 : ∀ i : Fin κ, (ordZ t hc).symm (Sum.inl (Sum.inl (Sum.inl i))) = Sum.inl i := fun i =>
    (ordZ t hc).symm_apply_eq.2 (ordZ_inl t hc i).symm
  have hs2 : ∀ i : Fin c, (ordZ t hc).symm (Sum.inr i) = Sum.inr i := fun i =>
    (ordZ t hc).symm_apply_eq.2 (ordZ_inr (κ := κ) t hc i).symm
  ext r s
  rw [conj_reGL_val, Radical.embX_val, Radical.embX_val, reGL_val]
  rcases r with ((i | i) | ⟨i, _⟩) | i
  · rcases s with ((j | j) | ⟨j, _⟩) | j
    · rw [hs1, hs1]; simp [dg]; rfl
    · exact j.elim0
    · exact j.elim0
    · rw [hs1, hs2]; simp [dg]
  · exact i.elim0
  · exact i.elim0
  · rcases s with ((j | j) | ⟨j, _⟩) | j
    · rw [hs2, hs1]; simp [dg]
    · exact j.elim0
    · exact j.elim0
    · rw [hs2, hs2]
      by_cases h : i = j
      · subst h; simp [dg, Matrix.one_apply]
      · simp [dg, Matrix.one_apply, h]
end GlobalTheory.SymDec
