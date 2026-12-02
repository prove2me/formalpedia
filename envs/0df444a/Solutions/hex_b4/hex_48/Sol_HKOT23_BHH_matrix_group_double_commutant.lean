-- Prove2me | solution 1 for HKOT23.BHH.matrix_group_double_commutant
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:25.968734+00:00
-- url     : https://prove2.me/submissions/ddca6816-e320-4232-9fa9-e52cdd1f8578

import Mathlib
import Theorems.hex_96.hex_0e.Thm_HKOT23_BHH_finite_group_double_commutant
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open Module

theorem solution {G I : Type*} [Group G] [Fintype G]
    [Fintype I] [DecidableEq I] (σ : G →* Matrix I I ℂ) (T : Matrix I I ℂ)
    (hT : ∀ S : Matrix I I ℂ,(∀ g,Commute (σ g) S) → Commute S T) :
    T ∈ Submodule.span ℂ (Set.range σ) := by
  classical
  let e : Matrix I I ℂ ≃ₐ[ℂ] Module.End ℂ (I → ℂ) := Matrix.toLinAlgEquiv'
  let ρ : Representation ℂ G (I → ℂ) := e.toMonoidHom.comp σ
  have ht : e T ∈ Submodule.span ℂ (Set.range ρ) := by
    apply HKOT23.BHH.finite_group_double_commutant ρ (Pi.basisFun ℂ I) (e T)
    intro S hS
    have hS' (g : G) : Commute (σ g) (e.symm S) := by
      apply e.injective
      simp only [map_mul,AlgEquiv.apply_symm_apply]
      exact (hS g).eq
    have hh := congrArg e (hT (e.symm S) hS').eq
    apply (commute_iff_eq _ _).mpr
    simpa only [map_mul,AlgEquiv.apply_symm_apply] using hh
  have hm := Submodule.mem_map_of_mem (f := e.symm.toLinearMap) ht
  have hs : e.symm.toLinearMap '' Set.range ρ=Set.range σ := by
    ext M
    constructor
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      refine ⟨g,?_⟩
      exact (e.symm_apply_apply (σ g)).symm
    · rintro ⟨g,rfl⟩
      exact ⟨ρ g,⟨g,rfl⟩,e.symm_apply_apply (σ g)⟩
  rw [Submodule.map_span,hs] at hm
  change e.symm (e T) ∈ Submodule.span ℂ (Set.range σ) at hm
  simpa only [AlgEquiv.symm_apply_apply] using hm
