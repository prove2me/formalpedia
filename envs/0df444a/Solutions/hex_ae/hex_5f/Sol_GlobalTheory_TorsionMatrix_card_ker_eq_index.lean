-- Prove2me | solution 1 for GlobalTheory.TorsionMatrix.card_ker_eq_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:59:36.933164+00:00
-- url     : https://prove2.me/submissions/5d668b43-8b8f-4337-9f6b-1963c654acec

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_da.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TateBasisMatrix
import Definitions.hex_94.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormCardQuotientSpan
import Definitions.hex_a6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MatrixPolynomialDetNormFixedPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.TorsionMatrix
open Matrix
namespace GlobalTheory.TorsionMatrix
theorem _root_.solution (l : ℕ) [hl : Fact l.Prime] {κ : Type} [Fintype κ] [DecidableEq κ]
    (M A : Matrix κ κ ℤ_[l]) (N : ℕ) (h1 : M * A = ((l : ℤ_[l]) ^ N) • 1)
    (h2 : A * M = ((l : ℤ_[l]) ^ N) • 1) :
    Nat.card {t : κ → ZMod (l ^ N) // (M.map (PadicInt.toZModPow N)) *ᵥ t = 0} =
      (LinearMap.range M.mulVecLin).toAddSubgroup.index := by
  set π := PadicInt.toZModPow (p := l) N with hπ
  have hl0 : ((l : ℤ_[l]) ^ N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
  have hz : ∀ y : κ → ℤ_[l], π ∘ y = 0 ↔ ∃ z : κ → ℤ_[l], y = ((l : ℤ_[l]) ^ N) • z := by
    intro y
    have : ∀ a : ℤ_[l], π a = 0 ↔ ∃ z, a = ((l : ℤ_[l]) ^ N) * z := by
      intro a
      rw [← RingHom.mem_ker, hπ, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; rfl
    constructor
    · intro h
      choose z hz using fun i => (this (y i)).1 (congrFun h i)
      exact ⟨z, funext hz⟩
    · rintro ⟨z, rfl⟩
      exact funext fun i => (this _).2 ⟨z i, rfl⟩
  have hc : ∀ (P R : Matrix κ κ ℤ_[l]), R * P = ((l : ℤ_[l]) ^ N) • 1 →
      ∀ y z : κ → ℤ_[l], P *ᵥ y = P *ᵥ z → y = z := by
    intro P R h y z hyz
    have := congrArg (R *ᵥ ·) hyz
    simp only [mulVec_mulVec, h, smul_mulVec, one_mulVec] at this
    exact smul_right_injective _ hl0 this
  have hmap : ∀ y : κ → ℤ_[l], (M.map π) *ᵥ (π ∘ y) = π ∘ (M *ᵥ y) := fun y =>
    funext fun i => (RingHom.map_mulVec π M y i).symm
  let φ : (κ → ℤ_[l]) →+ (κ → ZMod (l ^ N)) :=
    (π.toAddMonoidHom.compLeft κ).comp A.mulVecLin.toAddMonoidHom
  have hφ : ∀ y, φ y = π ∘ (A *ᵥ y) := fun y => rfl
  have hk : φ.ker = (LinearMap.range M.mulVecLin).toAddSubgroup := by
    ext y
    rw [AddMonoidHom.mem_ker, hφ, hz]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, hc A M h1 _ _ ?_⟩
      rw [mulVecLin_apply, mulVec_mulVec, h2, hz, smul_mulVec, one_mulVec]
    · rintro ⟨z, rfl⟩
      exact ⟨z, by rw [mulVecLin_apply, mulVec_mulVec, h2, smul_mulVec, one_mulVec]⟩
  rw [← hk, AddSubgroup.index_ker]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)
  constructor
  · intro ht
    choose y hy using fun i => ZMod.ringHom_surjective π (t i)
    obtain rfl : π ∘ y = t := funext hy
    rw [hmap, hz] at ht
    obtain ⟨z, hz⟩ := ht
    refine ⟨z, ?_⟩
    rw [hφ, hc M A h2 (A *ᵥ z) y]
    rw [mulVec_mulVec, h1, hz, smul_mulVec, one_mulVec]
  · rintro ⟨z, rfl⟩
    rw [hφ, hmap, hz]
    exact ⟨z, by rw [mulVec_mulVec, h1, smul_mulVec, one_mulVec]⟩
end GlobalTheory.TorsionMatrix
