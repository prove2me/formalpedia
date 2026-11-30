-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_differentiableAt_1a11ef8e730b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:55:01.146883+00:00
-- url     : https://prove2.me/submissions/ad007624-3871-4ebf-af17-9fa701f1c993

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNormLemmaX
import Theorems.hex_e7.hex_76.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_exists_sheets_e7ade338ab36
import Theorems.hex_29.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_differentiableAt_comp_section_40a04fd45d76

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology Metric Set
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
theorem _root_.solution {z : MS → (Fin n → ℂ)} {B : Set (Fin n → ℂ)} {δ : ℕ}
    {u : MS → ℂ} (hB : IsOpen B) (hcov : IsCoveringOfDegree z B δ) (hu : HolomorphicAlong z u)
    (v : Fin n → ℂ) (j : ℕ) {t₀ : ℂ} (ht₀ : t₀ • v ∈ B) :
    DifferentiableAt ℂ (fun t : ℂ => ∑ᶠ q ∈ z ⁻¹' {t • v}, u q ^ j) t₀ := by
  obtain ⟨hz, hc, hdeg⟩ := hcov
  obtain ⟨ι, _, σ, W, hWo, hxW, hσc, hσz, hσb⟩ :=
    exists_sheets hB hz hc ht₀ (Set.finite_of_encard_eq_coe (hdeg _ ht₀))
  have hline : Continuous fun t : ℂ => t • v := continuous_id.smul continuous_const
  have hev : ∀ᶠ t in 𝓝 t₀, t • v ∈ W := hline.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
  have heq : (fun t : ℂ => ∑ᶠ q ∈ z ⁻¹' {t • v}, u q ^ j) =ᶠ[𝓝 t₀]
      fun t => ∑ i, u (σ i (t • v)) ^ j := by
    filter_upwards [hev] with t ht
    have h1 := finsum_mem_eq_of_bijOn (f := fun i => u (σ i (t • v)) ^ j)
      (g := fun q => u q ^ j) (fun i => σ i (t • v)) (hσb _ ht) (fun i _ => rfl)
    rw [← h1, finsum_mem_univ, finsum_eq_sum_of_fintype]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  refine DifferentiableAt.fun_sum fun i _ => ?_
  have hs : DifferentiableAt ℂ (u ∘ σ i) (t₀ • v) :=
    differentiableAt_comp_section hu ((hσc i).continuousAt (hWo.mem_nhds hxW))
      (Filter.mem_of_superset (hWo.mem_nhds hxW) fun y hy => hσz y hy i)
  have hl : DifferentiableAt ℂ (fun t : ℂ => t • v) t₀ := differentiableAt_id.smul_const v
  exact (hs.comp t₀ hl).pow j
end GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
