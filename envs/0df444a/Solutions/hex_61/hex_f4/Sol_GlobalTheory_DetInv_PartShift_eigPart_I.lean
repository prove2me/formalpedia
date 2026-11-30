-- Prove2me | solution 1 for GlobalTheory.DetInv.PartShift.eigPart_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:50:54.552113+00:00
-- url     : https://prove2.me/submissions/3c5931a3-73b2-4486-a955-bebd21e9c939

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse
import Theorems.hex_98.hex_bf.Thm_GlobalTheory_DetInv_PartShift_eig_I
import Theorems.hex_32.hex_6b.Thm_GlobalTheory_DetInv_PartShift_toLin_incl
import Theorems.hex_62.hex_f8.Thm_GlobalTheory_DetInv_PartShift_sup_I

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
    {L : Submodule O (Fin h → O)} {L' : Submodule O (Fin h' → O)} (hL : ∀ t ∈ L', I *ᵥ t ∈ L)
    {y : Fin h' → C} (hy : y ∈ eigPart C ρ' τ L') :
    Matrix.toLin' (I.map (algebraMap O C)) y ∈ eigPart C ρ (τ.comp π) L := by
  obtain ⟨h1, h2⟩ := hy
  refine ⟨eig_I C hPI hIP hcomm hact τ h1, ?_⟩
  obtain ⟨a, ⟨t, ht, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 h2
  rw [map_add, toLin_incl]
  exact Submodule.add_mem_sup ⟨_, hL t ht, rfl⟩ (sup_I C hPI hIP hcomm hact hπ τ hb)
end GlobalTheory.DetInv.PartShift
