-- Prove2me | solution 1 for GlobalTheory.DetInv.PartShift.sup_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:04.533394+00:00
-- url     : https://prove2.me/submissions/4926a45d-c02c-4205-96d3-ea83b2043d42

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse
import Theorems.hex_98.hex_bf.Thm_GlobalTheory_DetInv_PartShift_eig_I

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
theorem _root_.solution (hPI : P * I = 1) (hIP : I * P = ρ e)
    (hcomm : ∀ x, ρ x * ρ e = ρ e * ρ x) (hact : ∀ x, ρ' (π x) = P * ρ x * I)
    (hπ : Function.Surjective π) (τ : Λ →+* O)
    {s : Fin h' → C} (hs : s ∈ ⨆ σ : {σ : Λ →+* O // σ ≠ τ}, eig C ρ' σ.1) :
    Matrix.toLin' (I.map (algebraMap O C)) s ∈
      ⨆ σ : {σ : Γ →+* O // σ ≠ τ.comp π}, eig C ρ σ.1 := by
  have : (⨆ σ : {σ : Λ →+* O // σ ≠ τ}, eig C ρ' σ.1) ≤
      (⨆ σ : {σ : Γ →+* O // σ ≠ τ.comp π}, eig C ρ σ.1).comap
        (Matrix.toLin' (I.map (algebraMap O C))) := by
    refine iSup_le ?_
    rintro ⟨σ, hσ⟩ v hv
    rw [Submodule.mem_comap]
    have hne : σ.comp π ≠ τ.comp π := by
      intro hh
      refine hσ (RingHom.ext fun a => ?_)
      obtain ⟨x, rfl⟩ := hπ a
      exact RingHom.congr_fun hh x
    exact Submodule.mem_iSup_of_mem (⟨σ.comp π, hne⟩ : {σ : Γ →+* O // σ ≠ τ.comp π})
      (eig_I C hPI hIP hcomm hact σ hv)
  exact this hs
end GlobalTheory.DetInv.PartShift
