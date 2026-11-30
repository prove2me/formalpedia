-- Prove2me | solution 1 for GlobalTheory.TorsionForm.isAddFundamentalDomain_preimage_latAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:06.156637+00:00
-- url     : https://prove2.me/submissions/5a39a1f3-d0a8-4ea2-856e-8fd4d9ddc55c

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_b5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSymplecticPreimage
import Theorems.hex_47.hex_21.Thm_GlobalTheory_TorsionForm_sp_vecMul_vecMul_inv
import Theorems.hex_e2.hex_a1.Thm_GlobalTheory_TorsionForm_sp_vecMul_inv_vecMul
import Theorems.hex_f9.hex_88.Thm_GlobalTheory_TorsionForm_sp_vecMul_quasiMeasurePreserving

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm
namespace GlobalTheory.TorsionForm
theorem _root_.solution {g : ℕ} (M : Submodule ℤ (Fl g)) (γ : Sp g)
    (D : Set (Fl g)) (hD : IsAddFundamentalDomain (latAct M γ) D volume) :
    IsAddFundamentalDomain M ((fun x : Fl g => x ᵥ* (γ⁻¹).mat) ⁻¹' D) volume := by
  have hmem : ∀ y : Fl g, y ∈ latAct M γ ↔ y ᵥ* γ.mat ∈ M := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (x ᵥ* (γ⁻¹).mat) ᵥ* γ.mat ∈ M
      rw [sp_vecMul_inv_vecMul]; exact hx
    · intro hy
      exact ⟨y ᵥ* γ.mat, hy, sp_vecMul_vecMul_inv γ y⟩
  refine hD.preimage_of_equiv (sp_vecMul_quasiMeasurePreserving γ⁻¹)
    (e := fun l => (⟨(l : Fl g) ᵥ* γ.mat, (hmem l).1 l.2⟩ : M)) ⟨?_, ?_⟩ ?_
  · intro a b hab
    have h := congrArg (fun l : M => (l : Fl g) ᵥ* (γ⁻¹).mat) hab
    simp only [sp_vecMul_vecMul_inv] at h
    exact Subtype.ext h
  · intro l
    refine ⟨⟨(l : Fl g) ᵥ* (γ⁻¹).mat, (hmem _).2 ?_⟩, Subtype.ext (sp_vecMul_inv_vecMul γ l)⟩
    rw [sp_vecMul_inv_vecMul]; exact l.2
  · intro l x
    change ((l : Fl g) ᵥ* γ.mat + x) ᵥ* (γ⁻¹).mat = (l : Fl g) + x ᵥ* (γ⁻¹).mat
    rw [Matrix.add_vecMul, sp_vecMul_vecMul_inv]
end GlobalTheory.TorsionForm
