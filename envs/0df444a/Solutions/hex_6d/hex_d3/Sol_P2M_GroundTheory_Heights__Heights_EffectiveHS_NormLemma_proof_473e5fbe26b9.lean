-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemma_proof_473e5fbe26b9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:41:43.728132+00:00
-- url     : https://prove2.me/submissions/f05a359b-9f90-4525-899b-4c3fd85b3c21

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNormLemmaX
import Theorems.hex_b0.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_eq_zero_of_powerSum_eq_zero_457b42b342e7
import Theorems.hex_90.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_eq_zero_of_growth_of_order_9b3e393fe678
import Theorems.hex_6b.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_finite_zeros_on_line_f573115867e9
import Theorems.hex_63.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_differentiableAt_1a11ef8e730b
import Theorems.hex_09.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_growth_899df1669c24
import Theorems.hex_77.hex_85.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_powerSum_order_dc3bcc559552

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
open NormLemmaProof
namespace GroundTheory.Heights₂.Heights.EffectiveHS
namespace NormLemma
theorem _root_.solution : NormLemma.Statement := by
  intro n MS _ _ _ _ De z δ u C m hDe hcov hu hgrowth horder
  have hBo : IsOpen (complementOf De) :=
    isOpen_ne_fun (MvPolynomial.continuous_eval De) continuous_const
  have h0B : (0 : Fin n → ℂ) ∈ complementOf De := hDe
  funext p
  set v := z p with hv
  have hvB : v ∈ complementOf De := hcov.1 p
  set F : Set ℂ := {t | t • v ∉ complementOf De} with hF_def
  have hF : F.Finite := (finite_zeros_on_line De hDe v).subset fun t ht => by
    simpa [hF_def, complementOf] using ht
  have hps : ∀ j, 1 ≤ j → ∑ᶠ q ∈ z ⁻¹' {v}, u q ^ j = 0 := by
    intro j hj
    obtain ⟨K, hK⟩ := powerSum_order hBo hcov horder h0B v hj
    have h1 := eq_zero_of_growth_of_order (g := fun t : ℂ => ∑ᶠ q ∈ z ⁻¹' {t • v}, u q ^ j) hF
      (fun t ht => powerSum_differentiableAt hBo hcov hu v j (by simpa [hF_def] using ht))
      (fun t ht => powerSum_growth hcov hgrowth v j t (by simpa [hF_def] using ht)) hK
    simpa using h1 1 (by simpa [hF_def] using hvB)
  obtain ⟨-, -, hdeg⟩ := hcov
  have hfinv : (z ⁻¹' {v}).Finite := Set.finite_of_encard_eq_coe (hdeg v hvB)
  have h2 := eq_zero_of_powerSum_eq_zero hfinv.toFinset u fun j hj => by
    rw [← finsum_mem_eq_finite_toFinset_sum _ hfinv]
    exact hps j hj
  exact h2 p (by simp [hv])
end NormLemma
end GroundTheory.Heights₂.Heights.EffectiveHS
