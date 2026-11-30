-- Prove2me | solution 1 for GlobalTheory.deg_le_deg_ker_add_deg_map_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:33:20.009488+00:00
-- url     : https://prove2.me/submissions/3219c3bc-57a9-4b4e-9b9c-5428edb5fe34

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_b1.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrameMapOfAppendStatement
import Definitions.hex_7e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexAppendLeMulStatement
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDetGramAppendLeStatement
import Definitions.hex_4d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImage
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_88.hex_98.Thm_GlobalTheory_T_isFrame_map_of_append
import Theorems.hex_49.hex_24.Thm_GlobalTheory_T_log_det_gram_append_le
import Theorems.hex_56.hex_74.Thm_GlobalTheory_T_relIndex_append_le_mul
import Theorems.hex_ea.hex_34.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HadamardFrameExtension_exists_append_frame
import Theorems.hex_d7.hex_fb.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_card_eq
import Theorems.hex_5d.hex_b5.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_relIndex_ne_zero
import Theorems.hex_e8.hex_42.Thm_ReciprocityTheory_GeometryOfNumbersTheory_arakelovDegree_eq_degreeOfFamily
import Theorems.hex_3f.hex_71.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_isFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (m m' : ℕ) (h : HermFam K (Fin m → K)) (h' : HermFam K (Fin m' → K)) (q : (Fin m → K) →ₗ[K] (Fin m' → K)) (C : ℝ), 0 < C → ∀ W : Submodule (𝓞 K) (Fin m → K), W.FG → (∀ (σ : K →+* ℂ) (n : ℕ) (v : Fin n → Fin m → K), (∀ i, v i ∈ W) → ((C : ℂ) • h.gram σ v - h'.gram σ (q ∘ v)).PosSemidef) → deg h W ≤ deg h (W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K)) + deg h' (W.map (q.restrictScalars (𝓞 K))) + (latRank K (W.map (q.restrictScalars (𝓞 K))) : ℝ) / 2 * Real.log C := by
  intro K _ _ m m' h h' q C hC W hW hPSD
  classical
  have hWK : (W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K)).FG := by
    haveI : IsNoetherian (𝓞 K) W := isNoetherian_of_fg_of_noetherian W hW
    have h2 := (IsNoetherian.noetherian ((W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K)).comap W.subtype)).map W.subtype
    rwa [Submodule.map_comap_eq_of_le (by simpa using inf_le_left)] at h2
  obtain ⟨a, ha⟩ := exists_isFrame (W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K)) hWK
  obtain ⟨w, hw⟩ := exists_isFrame W hW
  obtain ⟨t, b, -, hu⟩ := HadamardFrameExtension.exists_append_frame a ha.2.1 (fun i => (ha.1 i).1) w hw
  have hqb := GlobalTheory.T.isFrame_map_of_append K m m' q W _ t a b ha hu
  have hqW : (W.map (q.restrictScalars (𝓞 K))).FG := hW.map _
  have ht := hqb.card_eq
  have hI := GlobalTheory.T.relIndex_append_le_mul K m m' q W hW _ t a b ha hu
  have hIu := hu.relIndex_ne_zero hW
  have hIa := ha.relIndex_ne_zero hWK
  have hIb := hqb.relIndex_ne_zero hqW
  have hdet : ∀ σ : K →+* ℂ, Real.log (h.gram σ a).det.re + Real.log (h'.gram σ (q ∘ b)).det.re ≤
      Real.log (h.gram σ (Fin.append a b)).det.re + t * Real.log C := fun σ =>
    GlobalTheory.T.log_det_gram_append_le K m m' h h' q C hC σ _ t a b hu.2.1 hqb.2.1
      (fun i => by have := (ha.1 i).2; simpa using this) (hPSD σ _ _ hu.1)
  have hsum := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => hdet σ)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    NumberField.Embeddings.card, nsmul_eq_mul] at hsum
  have hlog : Real.log ((Submodule.span (𝓞 K) (Set.range (Fin.append a b))).toAddSubgroup.relIndex W.toAddSubgroup : ℝ) ≤
      Real.log ((Submodule.span (𝓞 K) (Set.range a)).toAddSubgroup.relIndex (W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K)).toAddSubgroup : ℝ) +
      Real.log ((Submodule.span (𝓞 K) (Set.range (q ∘ b))).toAddSubgroup.relIndex (W.map (q.restrictScalars (𝓞 K))).toAddSubgroup : ℝ) := by
    rw [← Real.log_mul (by exact_mod_cast hIa) (by exact_mod_cast hIb)]
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hIu) (by exact_mod_cast hI)
  rw [arakelovDegree_eq_degreeOfFamily h hW hu, arakelovDegree_eq_degreeOfFamily h hWK ha, arakelovDegree_eq_degreeOfFamily h' hqW hqb, ← ht]
  unfold degreeOfFamily
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [← add_div, ← sub_nonneg]
  have key : 0 ≤ (Real.log ((Submodule.span (𝓞 K) (Set.range a)).toAddSubgroup.relIndex (W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K)).toAddSubgroup : ℝ) - 1 / 2 * ∑ σ : K →+* ℂ, Real.log (h.gram σ a).det.re +
      (Real.log ((Submodule.span (𝓞 K) (Set.range (q ∘ b))).toAddSubgroup.relIndex (W.map (q.restrictScalars (𝓞 K))).toAddSubgroup : ℝ) - 1 / 2 * ∑ σ : K →+* ℂ, Real.log (h'.gram σ (q ∘ b)).det.re) +
      (t : ℝ) / 2 * Real.log C * Module.finrank ℚ K) -
      (Real.log ((Submodule.span (𝓞 K) (Set.range (Fin.append a b))).toAddSubgroup.relIndex W.toAddSubgroup : ℝ) - 1 / 2 * ∑ σ : K →+* ℂ, Real.log (h.gram σ (Fin.append a b)).det.re) := by
    nlinarith
  have e : ∀ A B X : ℝ, A / Module.finrank ℚ K + (t : ℝ) / 2 * Real.log C - B / Module.finrank ℚ K =
      (A + (t : ℝ) / 2 * Real.log C * Module.finrank ℚ K - B) / Module.finrank ℚ K := by
    intros; field_simp
  rw [e _ _ 0]
  exact div_nonneg key hd.le
end GlobalTheory
