-- Prove2me | solution 1 for GlobalTheory.Hk.CommTD.perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:18.462634+00:00
-- url     : https://prove2.me/submissions/8d8a3bf8-8242-4758-af83-704a68692970

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
import Theorems.hex_ae.hex_9d.Thm_GlobalTheory_Hk_CommTD_rep_inj
import Theorems.hex_3c.hex_47.Thm_GlobalTheory_Hk_CommTD_rep_cong
import Theorems.hex_9a.hex_c7.Thm_GlobalTheory_Hk_CommTD_conj_cong
import Theorems.hex_e2.hex_b6.Thm_GlobalTheory_Hk_CommTD_exists_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.CommTD
namespace GlobalTheory.Hk.CommTD
theorem _root_.solution {N l q : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N * l) {w : SL(2, ℤ)} (hw : IsDia N l q w)
    (ρ : SL(2, ℤ)) (hρ : ((ρ 1 0 : ℤ) : ZMod (N * l)) = 0) :
    ∃ (s : Option (Fin q) → Option (Fin q)) (δ : Option (Fin q) → SL(2, ℤ)), Function.Bijective s ∧
      ∀ x, δ x ∈ lev N l ∧ ρ.1 * rep q w x = (δ x).1 * rep q w (s x) * ρ.1 := by
  have ei : (ρ⁻¹ : SL(2, ℤ)).1 * ρ.1 = 1 := congrArg Subtype.val (inv_mul_cancel ρ)
  have ex : ∀ x, ∃ γ : SL(2, ℤ), γ ∈ lev N l ∧ ∃ y, ρ.1 * rep q w x = γ.1 * rep q w y * ρ.1 := by
    intro x
    obtain ⟨c1, c2⟩ := rep_cong hw x
    obtain ⟨d1, d2⟩ := conj_cong ρ hρ _ c1 c2
    obtain ⟨γ, hγ, y, hy⟩ := exists_rep hq hqN hw _
      (by rw [Matrix.det_mul, Matrix.det_mul, rep_det, ρ.det_coe, (ρ⁻¹).det_coe]; ring) d1 d2
    refine ⟨γ, hγ, y, ?_⟩
    rw [← hy, mul_assoc _ (ρ⁻¹).1, ei, mul_one]
  choose δ hδ s h using ex
  refine ⟨s, δ, Finite.injective_iff_bijective.1 fun x y e => ?_, fun x => ⟨hδ x, h x⟩⟩
  refine rep_inj hq w (ρ⁻¹ * δ x * (δ y)⁻¹ * ρ) ?_
  have hx := h x
  have hy := h y
  rw [e] at hx
  have e2 : ((δ y)⁻¹ : SL(2, ℤ)).1 * (δ y).1 = 1 := congrArg Subtype.val (inv_mul_cancel (δ y))
  calc rep q w x = (ρ⁻¹ : SL(2, ℤ)).1 * (ρ.1 * rep q w x) := by rw [← mul_assoc, ei, one_mul]
    _ = (ρ⁻¹ : SL(2, ℤ)).1 * (δ x).1 * (((δ y)⁻¹ : SL(2, ℤ)).1 * (δ y).1) * rep q w (s y) * ρ.1 := by
      rw [hx, e2, mul_one]; simp only [mul_assoc]
    _ = (ρ⁻¹ : SL(2, ℤ)).1 * (δ x).1 * ((δ y)⁻¹ : SL(2, ℤ)).1 * ((δ y).1 * rep q w (s y) * ρ.1) := by
      simp only [mul_assoc]
    _ = _ := by rw [← hy]; simp only [Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
end GlobalTheory.Hk.CommTD
