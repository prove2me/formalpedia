-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.exists_mem_forall_add_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:23:55.382567+00:00
-- url     : https://prove2.me/submissions/8bda32db-4518-409a-8c99-f2bbcf259c01

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
variable {X : Type*} [AddCommGroup X]
variable [TopologicalSpace X] [IsTopologicalAddGroup X] {𝓗 : Set (AddSubgroup X)}
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution (hopen : ∀ H ∈ 𝓗, IsOpen (H : Set X))
    (hbasis : ∀ W ∈ 𝓝 (0 : X), ∃ H ∈ 𝓗, (H : Set X) ⊆ W) {f : X → ℂ}
    (hlc : IsLocallyConstant f) (hcs : HasCompactSupport f) :
    ∃ H ∈ 𝓗, ∀ x, ∀ h ∈ H, f (x + h) = f x := by
  have hloc : ∀ x : X, ∃ J ∈ 𝓗, ∀ h ∈ J, f (x + h) = f x := by
    intro x
    have h1 : ∀ᶠ h in 𝓝 (0 : X), f (x + h) = f x :=
      ((continuous_const_add x).tendsto' 0 x (add_zero x)).eventually (hlc.eventually_eq x)
    obtain ⟨J, hJ𝓗, hJ⟩ := hbasis _ h1
    exact ⟨J, hJ𝓗, fun h hh ↦ hJ hh⟩
  choose J hJ𝓗 hJ using hloc
  obtain ⟨t, ht⟩ := hcs.isCompact.elim_finite_subcover
    (fun x ↦ x +ᵥ (J x : Set X))
    (fun x ↦ (hopen _ (hJ𝓗 x)).vadd x)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel]
      exact zero_mem _⟩)
  have hW : (⋂ x ∈ t, (J x : Set X)) ∈ 𝓝 0 :=
    (biInter_finset_mem t).mpr fun x _ ↦ (hopen _ (hJ𝓗 x)).mem_nhds (zero_mem _)
  obtain ⟨I, hI𝓗, hI⟩ := hbasis _ hW
  have hmain : ∀ x ∈ tsupport f, ∀ h ∈ I, f (x + h) = f x := by
    intro x hx h hh
    obtain ⟨x₀, hx₀t, hxx₀⟩ := Set.mem_iUnion₂.mp (ht hx)
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, SetLike.mem_coe] at hxx₀
    have hh' : h ∈ J x₀ := Set.mem_iInter₂.mp (hI hh) x₀ hx₀t
    have e1 := hJ x₀ (x - x₀) hxx₀
    have e2 := hJ x₀ (x + h - x₀) (by
      have : x + h - x₀ = (x - x₀) + h := by abel
      rw [this]
      exact add_mem hxx₀ hh')
    rw [add_sub_cancel] at e1 e2
    rw [e1, e2]
  refine ⟨I, hI𝓗, fun x h hh ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact hmain x hx h hh
  · by_cases hxh : x + h ∈ tsupport f
    · have := hmain (x + h) hxh (-h) (neg_mem hh)
      rw [add_neg_cancel_right] at this
      exact this.symm
    · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hxh]
end GroundTheory.Automorphic.GJMatrix
