-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_relIndex_le_32bd997706cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:16:15.347567+00:00
-- url     : https://prove2.me/submissions/5f81a4f0-cf98-4150-84f3-d11387be8dac

import Mathlib
import Definitions.hex_30.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatFree
import Definitions.hex_fa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_DiffLatStep
import Theorems.hex_52.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_step_c33b40739fe3
import Theorems.hex_23.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_diffLat_mono_accea5f987c0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField
variable {Em K : Type} [Field Em] [NumberField Em] [Field K] [NumberField K] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements
theorem _root_.solution (s : Em →+* K) {M' M : Submodule (𝓞 Em) (Fin N → Em)} (hle : M' ≤ M) (hfg : M.FG)
    (hM : M'.toAddSubgroup.relIndex M.toAddSubgroup ≠ 0) :
    letI : Algebra Em K := s.toAlgebra
    (diffLat s M').toAddSubgroup.relIndex (diffLat s M).toAddSubgroup ≤
      M'.toAddSubgroup.relIndex M.toAddSubgroup ^ Module.finrank Em K := by
  classical
  let _ : Algebra Em K := s.toAlgebra
  obtain ⟨T, hT⟩ := hfg
  have hTM : (↑T : Set (Fin N → Em)) ⊆ M := hT ▸ Submodule.subset_span
  have key : ∀ T : Finset (Fin N → Em), (↑T : Set (Fin N → Em)) ⊆ M →
      (diffLat s M').toAddSubgroup.relIndex (diffLat s (M' ⊔ Submodule.span (𝓞 Em) ↑T)).toAddSubgroup ≤
        M'.toAddSubgroup.relIndex (M' ⊔ Submodule.span (𝓞 Em) ↑T).toAddSubgroup ^ Module.finrank Em K := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert x T hx ih =>
      intro hT'
      have hxM : x ∈ M := hT' (Finset.mem_insert_self _ _)
      have hTM' : (↑T : Set (Fin N → Em)) ⊆ M := fun y hy => hT' (Finset.mem_insert_of_mem hy)
      have hPeq : M' ⊔ Submodule.span (𝓞 Em) ↑(insert x T) =
          (M' ⊔ Submodule.span (𝓞 Em) ↑T) ⊔ Submodule.span (𝓞 Em) {x} := by
        rw [Finset.coe_insert, Submodule.span_insert, sup_comm (Submodule.span (𝓞 Em) {x}), ← sup_assoc]
      rw [hPeq]
      have hP_le : M' ⊔ Submodule.span (𝓞 Em) ↑T ≤ M := sup_le hle (Submodule.span_le.2 hTM')
      have hPx_le : (M' ⊔ Submodule.span (𝓞 Em) ↑T) ⊔ Submodule.span (𝓞 Em) {x} ≤ M :=
        sup_le hP_le (Submodule.span_le.2 (Set.singleton_subset_iff.2 hxM))
      have hne : M'.toAddSubgroup.relIndex
          ((M' ⊔ Submodule.span (𝓞 Em) ↑T) ⊔ Submodule.span (𝓞 Em) {x}).toAddSubgroup ≠ 0 :=
        fun h => hM (AddSubgroup.relIndex_eq_zero_of_le_right hPx_le h)
      have hmul := AddSubgroup.relIndex_mul_relIndex M'.toAddSubgroup
        (M' ⊔ Submodule.span (𝓞 Em) ↑T).toAddSubgroup
        ((M' ⊔ Submodule.span (𝓞 Em) ↑T) ⊔ Submodule.span (𝓞 Em) {x}).toAddSubgroup
        (le_sup_left : M' ≤ _) (le_sup_left : M' ⊔ Submodule.span (𝓞 Em) ↑T ≤ _)
      have hstep : (M' ⊔ Submodule.span (𝓞 Em) ↑T).toAddSubgroup.relIndex
          ((M' ⊔ Submodule.span (𝓞 Em) ↑T) ⊔ Submodule.span (𝓞 Em) {x}).toAddSubgroup ≠ 0 :=
        fun h => hne (by rw [← hmul, h, mul_zero])
      have hX := AddSubgroup.relIndex_mul_relIndex (diffLat s M').toAddSubgroup
        (diffLat s (M' ⊔ Submodule.span (𝓞 Em) ↑T)).toAddSubgroup
        (diffLat s ((M' ⊔ Submodule.span (𝓞 Em) ↑T) ⊔ Submodule.span (𝓞 Em) {x})).toAddSubgroup
        (diffLat_mono s le_sup_left) (diffLat_mono s le_sup_left)
      rw [← hX, ← hmul, mul_pow]
      exact Nat.mul_le_mul (ih hTM') (diffLat_step s _ x hstep)
  have hM_eq : M = M' ⊔ Submodule.span (𝓞 Em) ↑T := by rw [hT, sup_eq_right.2 (hT ▸ hle)]
  rw [hM_eq] at hM ⊢
  exact key T hTM
end GroundTheory.Heights₂.Heights.NineStatements
