-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.card_specialUnitaryGroup_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:18.639833+00:00
-- url     : https://prove2.me/submissions/295122eb-9457-49be-a768-9be075df1dbb

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Theorems.hex_17.hex_53.Thm_GlobalTheory_FiniteOrders_card_norm_eq_one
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
variable {K : Type*} [Field K] [StarRing K]
namespace GlobalTheory.FiniteOrders
theorem _root_.solution [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (hs : ∃ a : K, star a ≠ a) (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Nat.card (Matrix.specialUnitaryGroup ι K) * (q + 1) = Nat.card (Matrix.unitaryGroup ι K) := by
  let d : Matrix.unitaryGroup ι K →* unitary K :=
    { toFun := fun A => ⟨A.1.det, Matrix.det_of_mem_unitary A.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun A B => Subtype.ext (by simp) }
  have hd : d.range = ⊤ := by
    rw [MonoidHom.range_eq_top]
    intro u
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨⟨Matrix.diagonal (Function.update 1 i (u : K)), ?_⟩, Subtype.ext ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    · change (Matrix.diagonal (Function.update 1 i (u : K))).det = u
      rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp
  rw [← card_ker_mul_card_range d, hd, Subgroup.card_top, ← card_norm_eq_one hq hs]
  congr 1
  · refine Nat.card_congr (Equiv.ofBijective (fun A => ⟨⟨A.1, A.2.1⟩, Subtype.ext A.2.2⟩) ⟨?_, ?_⟩)
    · intro A B h
      exact Subtype.ext (congrArg (fun x : d.ker => x.1.1) h)
    · rintro ⟨⟨A, hA⟩, h⟩
      exact ⟨⟨A, hA, congrArg Subtype.val h⟩, rfl⟩
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun u => by
      rw [Unitary.mem_iff, mul_comm (star u), and_self])
end GlobalTheory.FiniteOrders
