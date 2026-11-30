-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.rep_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:45:30.620146+00:00
-- url     : https://prove2.me/submissions/91066345-a3e6-4550-8e77-02229f62171a

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Theorems.hex_20.hex_fc.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_matm
import Theorems.hex_a5.hex_f2.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_det_mat
import Theorems.hex_23.hex_8b.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_cancel_right
import Theorems.hex_55.hex_06.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_rep_uniq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC
variable {Γ : Subgroup SL(2, ℤ)} {α : Matrix (Fin 2) (Fin 2) ℤ} {ι : Type} {δ : ι → Matrix (Fin 2) (Fin 2) ℤ}
namespace GlobalTheory.HeckeFamilyMatrices.HkC
theorem _root_.solution [Fintype ι] (hD : IsDCReps Γ α δ) (hα : α.det ≠ 0) (γ : Γ) :
    ∃ π : Equiv.Perm ι, ∃ g : ι → Γ, ∀ i, δ i * mat γ = mat (g i) * δ (π i) := by
  have hx : ∀ i, ∃ j, ∃ g : Γ, δ i * mat γ = mat g * δ j := by
    intro i
    obtain ⟨γ1, γ2, hi⟩ := hD.1 i
    obtain ⟨j, ⟨g, hg⟩, _⟩ := hD.2 γ1 (γ2 * γ)
    exact ⟨j, g, by rw [hi, ← hg, matm]; simp only [mul_assoc]⟩
  choose f g hfg using hx
  have hinj : Function.Injective f := by
    intro i k hik
    have h1 := hfg i
    have h2 := hfg k
    rw [hik] at h1
    have hγ : (mat γ).det ≠ 0 := by rw [det_mat]; norm_num
    have e : mat ↑(g k * (g i)⁻¹) * δ i = mat ↑(1 : Γ) * δ k := by
      apply cancel_right hγ
      calc mat ↑(g k * (g i)⁻¹) * δ i * mat γ = mat (g k) * mat ↑(g i)⁻¹ * (δ i * mat γ) := by
              rw [matm]; simp only [mul_assoc]
        _ = mat (g k) * mat ↑(g i)⁻¹ * (mat (g i) * δ (f k)) := by rw [h1]
        _ = mat (g k) * mat ↑((g i)⁻¹ * g i) * δ (f k) := by rw [matm]; simp only [mul_assoc]
        _ = mat (g k) * δ (f k) := by simp
        _ = δ k * mat γ := h2.symm
        _ = mat ↑(1 : Γ) * δ k * mat γ := by simp
    exact (rep_uniq hD hα e).1
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), g, hfg⟩
end GlobalTheory.HeckeFamilyMatrices.HkC
