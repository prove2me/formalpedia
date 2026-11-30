-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.card_specialLinearGroup_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:17.002793+00:00
-- url     : https://prove2.me/submissions/5dd22f23-ef7c-47e5-ad6c-9eadf20f122d

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Module
namespace GlobalTheory.FiniteOrders
section Field
variable {K : Type*} [Field K] [StarRing K]
private theorem card_ker_mul_card_range {G H : Type*} [Group G] [Group H] (f : G →* H) :
    Nat.card f.ker * Nat.card f.range = Nat.card G := by
  rw [← Subgroup.index_ker, Subgroup.card_mul_index]
end Field
section Sphere
variable {K : Type*} [Field K] [StarRing K]
end Sphere
section Frames
variable {K : Type*} [Field K] [StarRing K]
section
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
end
universe u
end Frames
section Groups
variable {K : Type*} [Field K] [StarRing K]
section Abstract
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
end Abstract
end Groups
section Linear
variable {F : Type*} [Field F] [Finite F]
end Linear
section Frobenius
end Frobenius
end GlobalTheory.FiniteOrders
end

set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {F : Type*} [Field F] [Finite F]
namespace GlobalTheory.FiniteOrders
theorem _root_.solution (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Nat.card (Matrix.SpecialLinearGroup ι F) * (Nat.card F - 1) = Nat.card (GL ι F) := by
  have hd : (Matrix.GeneralLinearGroup.det : GL ι F →* Fˣ).range = ⊤ := by
    rw [MonoidHom.range_eq_top]
    intro u
    obtain ⟨i⟩ := ‹Nonempty ι›
    have : (Matrix.diagonal (Function.update 1 i (u : F))).det = u := by
      rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp
    exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ (this.trans_ne u.ne_zero), Units.ext this⟩
  rw [← card_ker_mul_card_range (Matrix.GeneralLinearGroup.det : GL ι F →* Fˣ), hd,
    Subgroup.card_top, Nat.card_units]
  congr 1
  refine Nat.card_congr (Equiv.ofBijective
    (fun A => ⟨Matrix.SpecialLinearGroup.toGL A, Units.ext A.2⟩) ⟨?_, ?_⟩)
  · intro A B h
    exact Subtype.ext (congrArg
      (fun x : (Matrix.GeneralLinearGroup.det : GL ι F →* Fˣ).ker => (x.1 : Matrix ι ι F)) h)
  · rintro ⟨A, h⟩
    exact ⟨⟨A, congrArg Units.val h⟩, Subtype.ext (Units.ext rfl)⟩
end GlobalTheory.FiniteOrders
