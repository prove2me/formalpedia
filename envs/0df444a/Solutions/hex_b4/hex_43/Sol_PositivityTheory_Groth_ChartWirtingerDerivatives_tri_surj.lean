-- Prove2me | solution 1 for PositivityTheory.Groth.ChartWirtingerDerivatives.tri_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:33:38.85928+00:00
-- url     : https://prove2.me/submissions/b14634e1-ef41-4a66-9aa2-9893cbba3887

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_d3.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_TriSupportedLe
import Theorems.hex_cd.hex_73.Thm_PositivityTheory_Groth_ChartWirtingerDerivatives_tri_supported_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.ChartWirtingerDerivatives
namespace PositivityTheory.Groth.ChartWirtingerDerivatives
theorem _root_.solution {σ : Type*} (w : σ → ℕ) (ψ : MvPolynomial σ ℤ →+* MvPolynomial σ ℤ)
    (h : ∀ s, ∃ (ε : ℤˣ) (p : MvPolynomial σ ℤ), (∀ t ∈ p.vars, w t < w s) ∧
      ψ (X s) = (ε : ℤ) • X s + p) : Function.Surjective ψ := by
  have hrange : ∀ s, X s ∈ (toZAlg ψ).range := by
    intro s
    have hmem := tri_supported_le w ψ h (w s + 1)
      (X_mem_supported.2 (show w s < w s + 1 by omega))
    obtain ⟨y, -, hy⟩ := Subalgebra.mem_map.1 hmem
    exact (AlgHom.mem_range _).2 ⟨y, hy⟩
  have htop : (toZAlg ψ).range = ⊤ := by
    rw [eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨s, rfl⟩
    exact hrange s
  intro y
  have hy : y ∈ (toZAlg ψ).range := by
    rw [htop]
    exact Algebra.mem_top
  obtain ⟨x, hx⟩ := (AlgHom.mem_range _).1 hy
  exact ⟨x, hx⟩
end PositivityTheory.Groth.ChartWirtingerDerivatives
