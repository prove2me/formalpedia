-- Prove2me | solution 1 for GlobalTheory.DetInv.PartShift.sup_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:59.504046+00:00
-- url     : https://prove2.me/submissions/24e10031-2893-4f22-b859-b3532c77336d

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse
import Theorems.hex_d5.hex_44.Thm_GlobalTheory_DetInv_PartShift_eig_P
import Theorems.hex_49.hex_5e.Thm_GlobalTheory_DetInv_PartShift_eq_zero_or_factors_of_mem_eigenspace
import Theorems.hex_ba.hex_4c.Thm_GlobalTheory_DetInv_PartShift_pi_e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.PartShift
variable {O : Type} [CommRing O] (C : Type) [Field C] [Algebra O C]
  {Γ Λ : Type} [CommRing Γ] [CommRing Λ] {h h' : ℕ}
  {ρ : Γ → Matrix (Fin h) (Fin h) O} {ρ' : Λ → Matrix (Fin h') (Fin h') O}
  {π : Γ →+* Λ} {e : Γ} {P : Matrix (Fin h') (Fin h) O} {I : Matrix (Fin h) (Fin h') O}
namespace GlobalTheory.DetInv.PartShift
theorem _root_.solution (hPI : P * I = 1) (hIP : I * P = ρ e) (hact : ∀ x, ρ' (π x) = P * ρ x * I)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {1 - e})
    (hinj : Function.Injective (algebraMap O C)) (he2 : IsIdempotentElem e) (τ : Λ →+* O)
    {s : Fin h → C} (hs : s ∈ ⨆ σ : {σ : Γ →+* O // σ ≠ τ.comp π}, eig C ρ σ.1) :
    Matrix.toLin' (P.map (algebraMap O C)) s ∈ ⨆ σ : {σ : Λ →+* O // σ ≠ τ}, eig C ρ' σ.1 := by
  have : (⨆ σ : {σ : Γ →+* O // σ ≠ τ.comp π}, eig C ρ σ.1) ≤
      (⨆ σ : {σ : Λ →+* O // σ ≠ τ}, eig C ρ' σ.1).comap
        (Matrix.toLin' (P.map (algebraMap O C))) := by
    refine iSup_le ?_
    rintro ⟨σ, hσ⟩ v hv
    rw [Submodule.mem_comap]
    rcases eq_zero_or_factors_of_mem_eigenspace C hPI hIP hact hπ hker hinj he2 σ hv with h0 | ⟨σ', rfl⟩
    · rw [h0]; exact Submodule.zero_mem _
    · have hne : σ' ≠ τ := fun hh => hσ (by rw [hh])
      exact Submodule.mem_iSup_of_mem (⟨σ', hne⟩ : {σ : Λ →+* O // σ ≠ τ})
        (eig_P C hIP hact hπ (pi_e hker) σ' hv)
  exact this hs
end GlobalTheory.DetInv.PartShift
