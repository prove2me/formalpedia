-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.goodLift_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:41.089593+00:00
-- url     : https://prove2.me/submissions/8b376f26-5ff4-43ba-beba-013010235aec

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting
import Theorems.hex_73.hex_7b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MomentCombSplitting_vecOf_nsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting
namespace GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting
theorem _root_.solution (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ}
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (N₀ s n : ℕ)
    (A : Matrix (Fin N') (Fin N) D.host.E) (h : AdmLift D lam cc δ L L' n A) :
    GoodLift D lam cc δ L L' N₀ n (((N₀ * s : ℕ) : D.host.E) • A) := by
  obtain ⟨⟨k, hk⟩, ⟨s₁, h1, h1'⟩, ⟨s₂, h2, h2'⟩⟩ := h
  refine ⟨⟨⟨k, ?_⟩, ⟨s₁, h1, ?_⟩, ⟨s₂, h2, ?_⟩⟩, k, s • (p ^ k • vecOf D cc δ A), nsmul_mem hk _, ?_⟩
  · rw [vecOf_nsmul, smul_comm]
    exact nsmul_mem hk _
  · rw [smul_comm _ ((N₀ * s : ℕ) : D.host.E), smul_comm _ ((N₀ * s : ℕ) : D.host.E), Nat.cast_smul_eq_nsmul]
    exact nsmul_mem h1' _
  · rw [smul_comm _ ((N₀ * s : ℕ) : D.host.E), smul_comm _ ((N₀ * s : ℕ) : D.host.E), Nat.cast_smul_eq_nsmul]
    exact nsmul_mem h2' _
  · rw [vecOf_nsmul, smul_comm, mul_smul]
end GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting
