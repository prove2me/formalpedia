-- Prove2me | solution 1 for GlobalTheory.FrameModel.mem_iSup_eig_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:05:40.772697+00:00
-- url     : https://prove2.me/submissions/5cc77d64-5988-41ce-bfd6-4169b6ae2f79

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff
import Theorems.hex_1a.hex_26.Thm_GlobalTheory_FrameModel_mem_eig_iff_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix
open GlobalTheory GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]
namespace GlobalTheory.FrameModel
theorem _root_.solution (hv : v.Integers O) {Λ : Type} [CommRing Λ] [Finite (Λ →+* O)] {h N : ℕ}
    (ρ : Λ → Matrix (Fin h) (Fin h) O) (Φ : (Fin h → C) ≃ₗ[C] ((Λ →+* O) → Fin N → C))
    (hΦ : ∀ l z σ, Φ ((ρ l).map (algebraMap O C) *ᵥ z) σ = algebraMap O C (σ l) • Φ z σ)
    (τ : Λ →+* O) (x : Fin h → C) :
    x ∈ (⨆ σ : {σ : Λ →+* O // σ ≠ τ}, eig C ρ σ.1) ↔ Φ x τ = 0 := by
  classical
  constructor
  · intro hx
    induction hx using Submodule.iSup_induction' with
    | mem σ x hx => exact (mem_eig_iff_support v hv ρ Φ hΦ σ.1 x).1 hx τ σ.2.symm
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, Pi.add_apply, hx, hy, add_zero]
  · intro hx
    letI := Fintype.ofFinite (Λ →+* O)
    have e : x = ∑ σ, Φ.symm (Pi.single σ (Φ x σ)) := by
      rw [← map_sum, Finset.univ_sum_single, Φ.symm_apply_apply]
    rw [e]
    refine sum_mem fun σ _ => ?_
    by_cases hσ : σ = τ
    · rw [hσ, hx, Pi.single_zero, map_zero]
      exact zero_mem _
    · refine Submodule.mem_iSup_of_mem (⟨σ, hσ⟩ : {σ : Λ →+* O // σ ≠ τ}) ?_
      rw [mem_eig_iff_support v hv ρ Φ hΦ]
      intro s hs
      rw [Φ.apply_symm_apply, Pi.single_eq_of_ne hs]
end GlobalTheory.FrameModel
