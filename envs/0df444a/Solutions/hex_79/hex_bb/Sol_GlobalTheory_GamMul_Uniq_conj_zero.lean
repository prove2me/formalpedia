-- Prove2me | solution 1 for GlobalTheory.GamMul.Uniq.conj_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:34:22.398137+00:00
-- url     : https://prove2.me/submissions/d64e6203-fc0e-4f81-a52c-f3463a2ac921

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompact
import Theorems.hex_54.hex_4f.Thm_GlobalTheory_GamMul_Uniq_mem_cj
import Theorems.hex_12.hex_14.Thm_GlobalTheory_GamMul_Uniq_nhds_of_relOpen
import Theorems.hex_a4.hex_b1.Thm_GlobalTheory_GamMul_Uniq_cj_le
import Theorems.hex_a4.hex_d3.Thm_GlobalTheory_GamMul_Uniq_cj_compact
import Theorems.hex_05.hex_06.Thm_GlobalTheory_GamMul_Uniq_cj_open
import Theorems.hex_3f.hex_ee.Thm_GlobalTheory_GamMul_Uniq_mult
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
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.GamMul.Uniq
theorem _root_.solution {N B K₀ : Subgroup G} {T : Set (G → ℂ)}
    (hT : ∀ F, F ∈ T ↔ (∀ u ∈ N, ∀ g, F (u * g) = F g) ∧ IsLocallyConstant F ∧
      ∃ C : Set G, IsCompact C ∧ C ⊆ B ∧ ∀ g, F g ≠ 0 → ∃ u ∈ N, ∃ c ∈ C, g = u * c)
    (h2 : ∀ K : Subgroup G, K ≤ B → IsCompact (K : Set G) → IsOpen ((Subtype.val : B → G) ⁻¹' K) →
      IsClopen {g : G | ∃ u ∈ N, ∃ c ∈ K, g = u * c})
    {I : (G → ℂ) → ℂ}
    (hlin : ∀ F ∈ T, ∀ F' ∈ T, ∀ c c' : ℂ, I (fun g => c * F g + c' * F' g) = c * I F + c' * I F')
    (hinv : ∀ F ∈ T, ∀ x ∈ B, I (fun g => F (g * x)) = I F)
    (h3 : ∀ U ∈ nhds (1 : G), ∃ K : Subgroup G, K ≤ K₀ ∧ IsCompact (K : Set G) ∧
      IsOpen ((Subtype.val : B → G) ⁻¹' K) ∧ (K : Set G) ⊆ U ∧ ∀ x ∈ K₀, ∀ y ∈ K, x * y * x⁻¹ ∈ K)
    (hK₀B : K₀ ≤ B) (hK₀c : IsCompact (K₀ : Set G)) (hK₀o : IsOpen ((Subtype.val : B → G) ⁻¹' K₀))
    (h0 : I ((ncos N K₀).indicator fun _ => (1 : ℂ)) = 0)
    {K : Subgroup G} (hKK₀ : K ≤ K₀) (hKc : IsCompact (K : Set G))
    (hKo : IsOpen ((Subtype.val : B → G) ⁻¹' K)) {c : G} (hc : c ∈ B) :
    I ((ncos N (cj c K)).indicator fun _ => (1 : ℂ)) = 0 := by
  have hKB := hKK₀.trans hK₀B
  obtain ⟨V₁, hV₁, hV₁K⟩ := nhds_of_relOpen hKo
  obtain ⟨V₂, hV₂, hV₂K⟩ := nhds_of_relOpen (cj_open (B.inv_mem hc) hKo)
  obtain ⟨K₁, hK₁K₀, hK₁c, hK₁o, hK₁U, hK₁n⟩ := h3 _ (Filter.inter_mem hV₁ hV₂)
  have hK₁B := hK₁K₀.trans hK₀B
  have hK₁K : K₁ ≤ K := fun y hy => hV₁K y (hK₁B hy) (hK₁U hy).1
  have hK₁K' : ∀ y ∈ K₁, c * y * c⁻¹ ∈ K := fun y hy => by
    have := hV₂K y (hK₁B hy) (hK₁U hy).2
    rwa [mem_cj, inv_inv] at this
  have hL₁L : cj c K₁ ≤ cj c K := fun y hy => by
    rw [mem_cj] at hy ⊢; exact hK₁K hy
  have hL₁K : cj c K₁ ≤ K := fun y hy => by
    rw [mem_cj] at hy
    have := hK₁K' _ hy
    rwa [show c * (c⁻¹ * y * c) * c⁻¹ = y by group] at this
  have hL₁n : ∀ x ∈ cj c K, ∀ y ∈ cj c K₁, x * y * x⁻¹ ∈ cj c K₁ := by
    intro x hx y hy
    rw [mem_cj] at hx hy ⊢
    have := hK₁n _ (hKK₀ hx) _ hy
    rwa [show c⁻¹ * x * c * (c⁻¹ * y * c) * (c⁻¹ * x * c)⁻¹ = c⁻¹ * (x * y * x⁻¹) * c by group] at this
  obtain ⟨V₃, hV₃, hV₃L⟩ := nhds_of_relOpen (cj_open hc hK₁o)
  obtain ⟨K₂, hK₂K₀, hK₂c, hK₂o, hK₂U, hK₂n⟩ := h3 _ hV₃
  have hK₂B := hK₂K₀.trans hK₀B
  have hK₂L₁ : K₂ ≤ cj c K₁ := fun y hy => hV₃L y (hK₂B hy) (hK₂U hy)
  have e1 := (mult hT h2 hlin hinv hK₂K₀ hK₀B hK₂c hK₂o hK₀c hK₀o hK₂n).mp h0
  have e2 := (mult hT h2 hlin hinv hK₂L₁ (cj_le hc hK₁B) hK₂c hK₂o (cj_compact c hK₁c)
    (cj_open hc hK₁o) (fun x hx y hy => hK₂n x (hKK₀ (hL₁K hx)) y hy)).mpr e1
  exact (mult hT h2 hlin hinv hL₁L (cj_le hc hKB) (cj_compact c hK₁c) (cj_open hc hK₁o)
    (cj_compact c hKc) (cj_open hc hKo) hL₁n).mpr e2
end GlobalTheory.GamMul.Uniq
