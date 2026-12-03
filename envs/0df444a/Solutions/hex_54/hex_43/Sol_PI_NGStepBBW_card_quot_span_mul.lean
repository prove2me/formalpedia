-- Prove2me | solution 1 for PI.NGStepBBW.card_quot_span_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:32:19.275377+00:00
-- url     : https://prove2.me/submissions/7db366f9-3f50-4368-a397-da03b40c35a9

import Mathlib
import Definitions.hex_23.hex_35.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SmithMat
import Definitions.hex_ae.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_MatIdxB
import Theorems.hex_81.hex_a8.Thm_PI_SmithWork_blk_succ_succ
import Theorems.hex_2d.hex_c0.Thm_PI_SmithWork_blk_succ_zero
import Theorems.hex_6c.hex_6a.Thm_PI_SmithWork_blk_zero_succ
import Theorems.hex_8d.hex_8c.Thm_PI_SmithWork_blk_zero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.SmithWork.blk_succ_succ
attribute [local simp] PI.SmithWork.blk_succ_zero
attribute [local simp] PI.SmithWork.blk_zero_succ
attribute [local simp] PI.SmithWork.blk_zero_zero



set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NGStepBBW
namespace PI.NGStepBBW
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {a : R} (ha : a ≠ 0) (b : R) :
    Nat.card (R ⧸ Ideal.span {a * b}) = Nat.card (R ⧸ Ideal.span {a}) * Nat.card (R ⧸ Ideal.span {b}) := by
  have hHK : (Ideal.span {a * b}).toAddSubgroup ≤ (Ideal.span {a}).toAddSubgroup := fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact Ideal.mem_span_singleton'.mpr ⟨c * b, by ring⟩
  have h1 : Nat.card (R ⧸ Ideal.span {a * b}) = (Ideal.span {a * b}).toAddSubgroup.index := rfl
  have h2 : Nat.card (R ⧸ Ideal.span {a}) = (Ideal.span {a}).toAddSubgroup.index := rfl
  have h3 : Nat.card (R ⧸ Ideal.span {b}) = (Ideal.span {b}).toAddSubgroup.index := rfl
  rw [h1, h2, h3, ← AddSubgroup.relIndex_mul_index hHK, mul_comm]
  congr 1
  let f : R →+ (Ideal.span {a}).toAddSubgroup :=
    { toFun := fun x => ⟨a * x, Ideal.mem_span_singleton'.mpr ⟨x, mul_comm _ _⟩⟩
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp [mul_add] }
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨c, by ext; simp [f, mul_comm]⟩
  rw [AddSubgroup.relIndex, ← AddSubgroup.index_comap_of_surjective _ hf]
  congr 1
  ext x
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
  show a * x ∈ Ideal.span {a * b} ↔ x ∈ Ideal.span {b}
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  exact mul_dvd_mul_iff_left ha
end PI.NGStepBBW
