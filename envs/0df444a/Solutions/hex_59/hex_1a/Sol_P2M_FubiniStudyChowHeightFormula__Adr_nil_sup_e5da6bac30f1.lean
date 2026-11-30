-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_nil_sup_e5da6bac30f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:12.947126+00:00
-- url     : https://prove2.me/submissions/e7f88917-7987-42b9-8468-0533a8acd1a8

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_27.hex_48.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsFilEqBot
import Theorems.hex_a3.hex_5c.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Sup_one_mem_fil_3d6a4a9cd8d5
import Theorems.hex_74.hex_c8.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Sup_dpow_mem_fil_1b4f5665cafe
import Theorems.hex_47.hex_d5.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Sup_fil_mul_le_43d0c4a2fe20
import Theorems.hex_d5.hex_79.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Sup_exists_fil_eq_bot_627423ffdcd1
import Theorems.hex_17.hex_74.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Sup_isPDNilpotent_of_family_6c629f3f896d
import Theorems.hex_78.hex_df.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Sup_sup_map_eq_span_d268dd98b887
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C] {I : Ideal R} {J J' : Ideal B} {L : Ideal C}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (κ : DividedPowers I) (δ : DividedPowers J) (f : R →+* B) (δ' : DividedPowers J')
    (hJ : J' = J ⊔ I.map f) (h₁ : IsDPMorphism δ δ' (RingHom.id B)) (h₂ : IsDPMorphism κ δ' f)
    (hκ : IsNilDP κ) (hδ : IsNilDP δ) : IsNilDP δ' := by
  obtain ⟨N₁, k₁⟩ := Sup.exists_fil_eq_bot hκ
  obtain ⟨N₂, k₂⟩ := Sup.exists_fil_eq_bot hδ
  let F : ℕ → Ideal B := fun n ↦ ⨆ p : {p : ℕ × ℕ // p.1 + p.2 = n}, (fil κ p.1.1).map f * fil δ p.1.2
  have hF : ∀ a b n, a + b = n → (fil κ a).map f * fil δ b ≤ F n := fun a b n h ↦
    le_iSup (fun p : {p : ℕ × ℕ // p.1 + p.2 = n} ↦ (fil κ p.1.1).map f * fil δ p.1.2) ⟨(a, b), h⟩
  have one : (1 : B) ∈ (fil κ 0).map f := by
    simpa using Ideal.mem_map_of_mem f (Sup.one_mem_fil κ)
  refine Sup.isPDNilpotent_of_family δ' _ (hJ.trans (Sup.sup_map_eq_span f)) F ?_ (fun m n ↦ ?_) ?_ (N₁ + N₂) fun n hn ↦ ?_
  · simpa using hF 0 0 0 rfl (Ideal.mul_mem_mul one (Sup.one_mem_fil δ))
  · simp only [F, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
    rintro ⟨⟨a, b⟩, h⟩ ⟨⟨c, d⟩, h'⟩
    refine le_trans ?_ (hF (c + a) (d + b) _ (by simp only at h h'; omega))
    rw [mul_mul_mul_comm, ← Ideal.map_mul]
    exact Ideal.mul_mono (Ideal.map_mono (Sup.fil_mul_le _ _ _)) (Sup.fil_mul_le _ _ _)
  · rintro x (hx | ⟨r, hr, rfl⟩) n
    · have := h₁.2 (n := n) x hx
      simp only [RingHom.id_apply] at this
      rw [this]
      simpa using hF 0 n n (zero_add n) (Ideal.mul_mem_mul one (Sup.dpow_mem_fil δ hx n))
    · rw [h₂.2 r hr]
      simpa using hF n 0 n rfl (Ideal.mul_mem_mul (Ideal.mem_map_of_mem f (Sup.dpow_mem_fil κ hr n)) (Sup.one_mem_fil δ))
  · simp only [F, iSup_eq_bot]
    rintro ⟨⟨a, b⟩, h⟩
    simp only at h ⊢
    by_cases ha : N₁ ≤ a
    · rw [k₁ a ha, Ideal.map_bot, Ideal.bot_mul]
    · rw [k₂ b (by omega), Ideal.mul_bot]
end FubiniStudyChowHeightFormula₂.Adr
