-- Prove2me | solution 1 for GlobalTheory.SplitFlip.indicator_isPrimFrame_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:46:53.030225+00:00
-- url     : https://prove2.me/submissions/9e2a8d59-53bd-42a5-8d7d-80dd457f8dc5

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Theorems.hex_34.hex_f3.Thm_GlobalTheory_SplitFlip_IsUnif_residue_eq_iff
import Theorems.hex_68.hex_94.Thm_GlobalTheory_SplitFlip_smul_mem_of_int
import Theorems.hex_58.hex_d0.Thm_GlobalTheory_SplitFlip_vecMul_mem_of_int
import Theorems.hex_a4.hex_8d.Thm_GlobalTheory_SplitFlip_isPrimFrame_iff
import Theorems.hex_06.hex_95.Thm_GlobalTheory_SplitFlip_isPrimFrame_succ_iff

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
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}
variable {n : ℕ}
open Classical
namespace GlobalTheory.SplitFlip
theorem _root_.solution [Fintype D] [Fintype 𝓀[k]] {ϖ : kˣ} (hϖ : IsUnif ϖ)
    {Λ : Submodule 𝒪[k] (D → k)} (l : 𝓀[k] → 𝒪[k]) (hl : ∀ r, IsLocalRing.residue _ (l r) = r)
    (Y : Matrix (Fin (n + 1)) D k) :
    (if IsPrimFrame Λ Y then (1 : ℂ) else 0) = (if IsPrimFrame Λ (Y.submatrix Fin.succ id) then (1 : ℂ) else 0) *
      ((if Y.row 0 ∈ Λ then 1 else 0) - ∑ r : Fin n → 𝓀[k],
        if (ϖ : k)⁻¹ • (Y.row 0 + (fun i => (l (r i) : k)) ᵥ* Y.submatrix Fin.succ id) ∈ Λ then 1 else 0) := by
  rw [isPrimFrame_succ_iff hϖ]
  by_cases h : IsPrimFrame Λ (Y.submatrix Fin.succ id)
  swap
  · simp [h]
  obtain ⟨h1, h2⟩ := isPrimFrame_iff.1 h
  simp only [h, true_and, if_true, one_mul]
  generalize Y.submatrix Fin.succ id = Y' at *
  generalize Y.row 0 = y
  have key : ∀ c c' : Fin n → 𝒪[k], (ϖ : k)⁻¹ • (y + (fun i => (c i : k)) ᵥ* Y') ∈ Λ →
      ((ϖ : k)⁻¹ • (y + (fun i => (c' i : k)) ᵥ* Y') ∈ Λ ↔
        ∀ i, IsLocalRing.residue _ (c' i) = IsLocalRing.residue _ (c i)) := fun c c' hc => by
    have e : (ϖ : k)⁻¹ • (y + (fun i => (c' i : k)) ᵥ* Y') = (ϖ : k)⁻¹ • (y + (fun i => (c i : k)) ᵥ* Y') +
        ((ϖ : k)⁻¹ • ((fun i => (c' i : k)) - fun i => (c i : k))) ᵥ* Y' := by
      rw [smul_vecMul, sub_vecMul, ← smul_add]; congr 1; abel
    rw [e, add_mem_cancel_left hc]
    simp only [hϖ.residue_eq_iff]
    exact ⟨fun h => h2 _ h, fun h => vecMul_mem_of_int h1 h⟩
  by_cases h3 : ∀ c : Fin n → k, (∀ i, c i ∈ 𝒪[k]) → (ϖ : k)⁻¹ • (y + c ᵥ* Y') ∉ Λ
  · rw [Finset.sum_eq_zero fun r _ => if_neg (h3 _ fun i => (l (r i)).2), sub_zero]
    simp only [and_iff_left h3]
  · rw [if_neg fun h => h3 h.2]
    push Not at h3
    obtain ⟨c, hc, hc'⟩ := h3
    have hy : y ∈ Λ := by
      have h5 := smul_mem_of_int hϖ.mem hc'
      rw [smul_inv_smul₀ ϖ.ne_zero] at h5
      exact (add_mem_cancel_right (vecMul_mem_of_int h1 hc)).1 h5
    have h6 := fun r : Fin n → 𝓀[k] => key (fun i => ⟨c i, hc i⟩) (fun i => l (r i)) hc'
    simp only [hl, ← funext_iff] at h6
    simp only [h6]
    simp [hy]
end GlobalTheory.SplitFlip
