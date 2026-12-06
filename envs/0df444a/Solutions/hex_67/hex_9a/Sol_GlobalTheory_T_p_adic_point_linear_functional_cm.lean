-- Prove2me | solution 1 for GlobalTheory.T.p_adic_point_linear_functional_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:56:22.92716+00:00
-- url     : https://prove2.me/submissions/fd2e89a6-e22e-4767-a99b-9024fb1dace0

import Mathlib
import Definitions.hex_ad.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointLinearFunctionalCm
import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_bb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointLinearFunctionalCmStatement
import Theorems.hex_c4.hex_8a.Thm_GlobalTheory_TateLocFree_exists_place_decomp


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
theorem _root_.solution : ∀ {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C] [Algebra ℤ_[p] O] {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)] (P : Point p v O (𝓞 E)) (φ : E →+* C), ∃ (m : ℕ) (u : Fin m → P.T) (ℓ : Fin m → (P.T →ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] 𝓞 E)) (e : ℤ_[p] ⊗[ℤ] 𝓞 E), (∀ j a t, ℓ j (P.actT a t) = (1 ⊗ₜ a) * ℓ j t) ∧ ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs.tauExt (embO P.integers φ) e = 1 ∧ ∀ t, tensorAction P.actT e t = ∑ j, tensorAction P.actT (ℓ j t) (u j) := by
  first | exact @GlobalTheory.TateLocFree.exists_place_decomp | exact GlobalTheory.TateLocFree.exists_place_decomp | (intros; apply GlobalTheory.TateLocFree.exists_place_decomp <;> assumption)
end _root_.GlobalTheory.T
