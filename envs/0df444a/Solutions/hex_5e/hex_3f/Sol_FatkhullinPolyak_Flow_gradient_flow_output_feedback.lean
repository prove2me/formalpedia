-- Prove2me | solution 1 for FatkhullinPolyak.Flow.gradient_flow_output_feedback
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:43:04.045291+00:00
-- url     : https://prove2.me/submissions/2d5b1f2e-79b9-4696-9528-9b202c4fc544

import Theorems.hex_03.hex_98.Thm_FatkhullinPolyak_Flow_gradient_flow_exists
import Theorems.hex_c8.hex_e0.Thm_FatkhullinPolyak_Flow_gradient_flow_grad_tendsto_zero
import Theorems.hex_3c.hex_e7.Thm_FatkhullinPolyak_Flow_flow_energy_identity
import Theorems.hex_76.hex_e9.Thm_FatkhullinPolyak_Flow_flow_integral_bound

open Matrix Filter Topology FatkhullinPolyak.Flow

theorem solution {n m r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin r) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Sig : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hSig : Sig.PosDef) (hC : C.rank = r) (hB : B ≠ 0)
    (K₀ : Matrix (Fin m) (Fin r) ℝ) (hK₀ : K₀ ∈ stabSet A B C) :
    (∃ K : ℝ → Matrix (Fin m) (Fin r) ℝ, IsGradFlow A B C Q R Sig K₀ K) ∧
      ∀ K : ℝ → Matrix (Fin m) (Fin r) ℝ, IsGradFlow A B C Q R Sig K₀ K →
        (∀ t : ℝ, 0 ≤ t → K t ∈ sublevel A B C Q R Sig K₀) ∧
        AntitoneOn (fun t => cost A B C Q R Sig (K t)) (Set.Ici 0) ∧
        Tendsto (fun t => frobNorm (grad A B C Q R Sig (K t))) atTop (𝓝 0) ∧
        ∀ T : ℝ, 0 < T → ∃ t ∈ Set.Icc (0 : ℝ) T,
          frobNorm (grad A B C Q R Sig (K t)) ^ 2 ≤ cost A B C Q R Sig K₀ / T := by
  refine ⟨gradient_flow_exists A B C Q R Sig hQ hR hSig hC hB K₀ hK₀, fun K hK => ?_⟩
  have hd := flow_energy_identity A B C Q R Sig hQ hR hSig K₀ K hK
  have hanti : AntitoneOn (fun t => cost A B C Q R Sig (K t)) (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
    · intro t ht
      exact (hd t ht).continuousWithinAt
    · intro t ht
      exact (hd t (interior_subset ht)).mono interior_subset
    · intro t _
      exact neg_nonpos.mpr (sq_nonneg _)
  refine ⟨fun t ht => ⟨(hK.2 t ht).1, ?_⟩, hanti,
    gradient_flow_grad_tendsto_zero A B C Q R Sig hQ hR hSig hC hB K₀ hK₀ K hK, ?_⟩
  · have := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simpa [hK.1] using this
  · intro T hT
    obtain ⟨h1, h2, t, ht, h3⟩ :=
      flow_integral_bound A B C Q R Sig hQ hR hSig K₀ K hK T hT.le
    refine ⟨t, ht, ?_⟩
    rw [le_div_iff₀ hT]
    linarith
