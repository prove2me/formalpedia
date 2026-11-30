-- Prove2me | solution 1 for GlobalTheory.GamMul.Uniq.invariant_functional_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:47:51.27058+00:00
-- url     : https://prove2.me/submissions/4cc3bde0-87f4-48d9-9a22-35bdd4ec1b0c

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompact
import Theorems.hex_e9.hex_71.Thm_GlobalTheory_GamMul_Uniq_I_dcos
import Theorems.hex_06.hex_30.Thm_GlobalTheory_GamMul_Uniq_decomp
import Theorems.hex_0d.hex_43.Thm_GlobalTheory_GamMul_Uniq_unif_inv
import Theorems.hex_79.hex_bb.Thm_GlobalTheory_GamMul_Uniq_conj_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Uniq
namespace GlobalTheory.GamMul.Uniq
theorem _root_.solution :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (N B K₀ : Subgroup G) (T : Set (G → ℂ)), (∀ F, F ∈ T ↔ (∀ u ∈ N, ∀ g, F (u * g) = F g) ∧ IsLocallyConstant F ∧ ∃ C : Set G, IsCompact C ∧ C ⊆ B ∧ ∀ g, F g ≠ 0 → ∃ u ∈ N, ∃ c ∈ C, g = u * c) → (∀ K : Subgroup G, K ≤ B → IsCompact (K : Set G) → IsOpen ((Subtype.val : B → G) ⁻¹' K) → IsClopen {g : G | ∃ u ∈ N, ∃ c ∈ K, g = u * c}) → (∀ U ∈ nhds (1 : G), ∃ K : Subgroup G, K ≤ K₀ ∧ IsCompact (K : Set G) ∧ IsOpen ((Subtype.val : B → G) ⁻¹' K) ∧ (K : Set G) ⊆ U ∧ ∀ x ∈ K₀, ∀ y ∈ K, x * y * x⁻¹ ∈ K) → K₀ ≤ B → IsCompact (K₀ : Set G) → IsOpen ((Subtype.val : B → G) ⁻¹' K₀) → ∀ I : (G → ℂ) → ℂ, (∀ F ∈ T, ∀ F' ∈ T, ∀ c c' : ℂ, I (fun g => c * F g + c' * F' g) = c * I F + c' * I F') → (∀ F ∈ T, ∀ x ∈ B, I (fun g => F (g * x)) = I F) → I (Set.indicator {g : G | ∃ u ∈ N, ∃ c ∈ K₀, g = u * c} fun _ => (1 : ℂ)) = 0 → ∀ F ∈ T, I F = 0 := by
  intro G _ _ _ _ N B K₀ T hT h2 h3 hK₀B hK₀c hK₀o I hlin hinv h0 F hF
  obtain ⟨hFN, hFL, C, hCc, hCB, hs⟩ := (hT F).mp hF
  obtain ⟨U, hU, hUF⟩ := unif_inv hFL hCc
  obtain ⟨K, hKK₀, hKc, hKo, hKU, -⟩ := h3 U hU
  have hKB := hKK₀.trans hK₀B
  have hFK : ∀ g, ∀ k ∈ K, F (g * k) = F g := by
    intro g k hk
    by_cases hg : F g ≠ 0
    · obtain ⟨u, hu, c, hc, rfl⟩ := hs g hg
      rw [mul_assoc, hFN u hu, hFN u hu, hUF c hc k (hKU hk)]
    · by_cases hgk : F (g * k) = 0
      · push_neg at hg; rw [hgk, hg]
      · obtain ⟨u, hu, c, hc, e⟩ := hs _ hgk
        have hge : g = u * (c * k⁻¹) := by
          calc g = g * k * k⁻¹ := by group
            _ = u * c * k⁻¹ := by rw [e]
            _ = u * (c * k⁻¹) := by group
        have h1 : F g = F c := by
          rw [hge, hFN u hu, hUF c hc k⁻¹ (hKU (K.inv_mem hk))]
        rw [e, hFN u hu, h1]
  obtain ⟨t, htC, -, hI⟩ := decomp hT h2 hlin hKB hKc hKo hF hFK hCc hCB hs
  rw [hI]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [I_dcos hT h2 hinv hKB hKc hKo (hCB (htC x hx)),
    conj_zero hT h2 hlin hinv h3 hK₀B hK₀c hK₀o h0 hKK₀ hKc hKo (hCB (htC x hx)), mul_zero]
end GlobalTheory.GamMul.Uniq
