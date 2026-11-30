-- Prove2me | solution 1 for SheetDecomposition.Fib.valEq_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:47.846558+00:00
-- url     : https://prove2.me/submissions/e33b536f-dee0-4c7f-adcc-bd4dccd7a3f9

import Definitions.hex_a2.hex_35.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibA
import Definitions.hex_18.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PIntNumSymm
import Definitions.hex_9e.hex_20.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFib
import Theorems.hex_32.hex_92.Thm_SheetDecomposition_Fib_valEq_dif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace SheetDecomposition
namespace Fib
variable {Ψ : Type} {p q : ℕ} {K : Type}
section
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ b, Fintype (ι' b)] {y : (Σ b, ι b) → Ω} {y' : (Σ b, ι' b) → Ω}
private theorem vdeg_neg' {L : Type} [Field L] {J : Type} [Fintype J] {κ : J → Type} [∀ b, Fintype (κ b)]
    (O : ValuationSubring L) (z : (Σ b, κ b) → L) (a : J → ℤ) :
    vdeg O z (-a) = (vdeg O z a)⁻¹ := by
  unfold vdeg
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Pi.neg_apply, zpow_neg]
end
variable {Ψ' : Type} {Ω : Type}
end Fib
open Fib
end SheetDecomposition
end
end

set_option autoImplicit false
noncomputable section
open SheetDecomposition
open SheetDecomposition.Fib
variable {Ψ : Type} {p q : ℕ} {K : Type}
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] [Fintype K] {ι : K → Type} [∀ b, Fintype (ι b)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ b, Fintype (ι' b)] {y : (Σ b, ι b) → Ω} {y' : (Σ b, ι' b) → Ω}
namespace SheetDecomposition.Fib
theorem _root_.solution (hy : ∀ b, ∃ i, y ⟨b, i⟩ ≠ 0) (hy' : ∀ b, ∃ i, y' ⟨b, i⟩ ≠ 0) {st : ∀ s, Fin (rk Ψ p q s) → K → ℤ}
    {st' : ∀ s, Fin (rk Ψ p q s) → K' → ℤ} (h : ∀ s m, ValEq k y (st s m) y' (st' s m)) (t : Ψ × Fin (p + q)) :
    ValEq k y (rootOf st t) y' (rootOf st' t) := by
  unfold rootOf
  split_ifs with ht
  · exact valEq_dif hy hy' (h _) _
  · obtain ⟨ρ, hρ, hh⟩ := valEq_dif hy hy' (h (Sum.inr t.1)) ⟨p + q - 1 - (t.2 : ℕ), by have := t.2.2; show _ < q; omega⟩
    refine ⟨ρ⁻¹, inv_ne_zero hρ, fun O hO => ?_⟩
    rw [vdeg_neg', vdeg_neg', hh O hO, map_inv₀, mul_inv]
end SheetDecomposition.Fib
