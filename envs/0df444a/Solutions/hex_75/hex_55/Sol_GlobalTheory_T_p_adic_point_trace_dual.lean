-- Prove2me | solution 1 for GlobalTheory.T.p_adic_point_trace_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:58:25.432088+00:00
-- url     : https://prove2.me/submissions/0f984cde-faa3-4dc4-97dd-92547343af52

import Mathlib
import Definitions.hex_27.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointTraceDual
import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_fa.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointTraceDualStatement
import Theorems.hex_42.hex_79.Thm_GlobalTheory_EigGlue_mem_latTQuot_of_smul_mem_latT
import Theorems.hex_08.hex_ed.Thm_GlobalTheory_HTLat_isSplitting_embO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit Classical
open scoped TensorProduct NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)] (P : Point p v O (𝓞 E)) (φ : E →+* C) (d : C), d ≠ 0 → (∀ (n : ℕ) (r : Fin n → O) (a : Fin n → 𝓞 E) (s : C), (∀ σ : E →+* C, ∑ k, algebraMap O C (r k) * σ (a k) = if σ = φ then s else 0) → v s ≤ v d) → ∀ (m : ℕ) (u : Fin m → P.T) (ℓ : Fin m → (P.T →ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] 𝓞 E)) (e : ℤ_[p] ⊗[ℤ] 𝓞 E), (∀ j a t, ℓ j (P.actT a t) = (1 ⊗ₜ a) * ℓ j t) → ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs.tauExt (embO P.integers φ) e = 1 → (∀ t, tensorAction P.actT e t = ∑ j, tensorAction P.actT (ℓ j t) (u j)) → ∀ w : P.V, w ∈ P.eigV (embO P.integers φ) → d • w ∈ P.latT → w ∈ P.latTQuot (σ := fun ψ : E →+* C => embO P.integers ψ) (isSplitting_embO P.integers) φ := by
  first | exact @GlobalTheory.EigGlue.mem_latTQuot_of_smul_mem_latT | exact GlobalTheory.EigGlue.mem_latTQuot_of_smul_mem_latT | (intros; apply GlobalTheory.EigGlue.mem_latTQuot_of_smul_mem_latT <;> assumption)
end _root_.GlobalTheory.T
