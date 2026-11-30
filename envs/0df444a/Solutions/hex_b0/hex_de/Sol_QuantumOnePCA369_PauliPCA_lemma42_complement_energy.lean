-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma42_complement_energy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:52:46.62415+00:00
-- url     : https://prove2.me/submissions/61aa9455-b594-4e40-9b12-ebbe27f3466b

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_42.hex_3a.Thm_QuantumOnePCA369_PauliPCA_topk_projector_kernel_rayleigh
import Theorems.hex_86.hex_f8.Thm_QuantumOnePCA369_PauliPCA_lemma42_weyl_interlacing_chain
open Matrix
open scoped ComplexOrder
namespace QuantumOnePCA369.PauliPCA.CEaux
open QuantumOnePCA369.PauliPCA
theorem complement_energy {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ)
    (hν : ν.PosSemidef) (hξ : ξ.IsHermitian) (ε : ℝ)
    (hε : ∀ x : Fin d → ℂ, (star x ⬝ᵥ (ξ *ᵥ x)).re ≤ ε * (star x ⬝ᵥ x).re)
    (hσ : (lam • vecMulVec v (star v) + ν + ξ).IsHermitian)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d)
    (hP : IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k)
    (w : Fin d → ℂ) (hw : P *ᵥ w = 0) :
    (braket w ((lam • vecMulVec v (star v) + ν + ξ) *ᵥ w)).re ≤ (ν.trace.re / k + ε) * normSq2 w := by
  have hk' : k < Fintype.card (Fin d) := by simpa using hk
  have h1 := topk_projector_kernel_rayleigh _ P hσ k hk' hP w hw
  have h2 := (lemma42_weyl_interlacing_chain lam v ν ξ hν hξ ε hε hσ k hk1 hk').2
  have hN : 0 ≤ normSq2 w := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  calc _ ≤ hσ.eigenvalues₀ ⟨k, hk'⟩ * normSq2 w := h1
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hN
end QuantumOnePCA369.PauliPCA.CEaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ), ν.PosSemidef → ξ.IsHermitian → ∀ (ε : ℝ), (∀ x : Fin d → ℂ, (star x ⬝ᵥ (ξ *ᵥ x)).re ≤ ε * (star x ⬝ᵥ x).re) → (lam • vecMulVec v (star v) + ν + ξ).IsHermitian → ∀ (k : ℕ), 1 ≤ k → k < d → IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k → ∀ w : Fin d → ℂ, P *ᵥ w = 0 → (braket w ((lam • vecMulVec v (star v) + ν + ξ) *ᵥ w)).re ≤ (ν.trace.re / k + ε) * normSq2 w := by
  intro d lam v ν ξ P hν hξ ε hε hσ k hk1 hk hP w hw
  exact QuantumOnePCA369.PauliPCA.CEaux.complement_energy lam v ν ξ P hν hξ ε hε hσ k hk1 hk hP w hw
