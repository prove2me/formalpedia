-- Prove2me | solution 1 for LateralTheory.E.H0Kernel.exists_epi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:51.61248+00:00
-- url     : https://prove2.me/submissions/f9a04a9c-709d-43fa-8257-77af867b6b63

import Mathlib
import Definitions.hex_92.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_BoundaryKernel_Formal
import Theorems.hex_fd.hex_76.Thm_LateralTheory_E_H0Kernel_exists_epi_of_chain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite
open LateralTheory LateralTheory.E LateralTheory.E.H0Kernel
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
open DerivedCategory HomologicalComplex
namespace LateralTheory.E.H0Kernel
theorem _root_.solution {P : C} {M : DerivedCategory C} (x : (singleFunctor C 0).obj P ⟶ M)
    (hx : (DerivedCategory.homologyFunctor C 0).map x = 0) : ∃ (T : C) (e : T ⟶ P) (_ : Epi e), ∀ (P' : C) (c : P' ⟶ T),
      (singleFunctor C 0).map (c ≫ e) ≫ x = 0 := by
  let i := Q.objObjPreimageIso M
  obtain ⟨N, g, s, hs, h⟩ := left_fac (X := (single C (.up ℤ) 0).obj P) (x ≫ i.inv)
  have hg : Q.map g = x ≫ i.inv ≫ Q.map s := by
    exact ((IsIso.comp_inv_eq (Q.map s)).1 h.symm).trans (Category.assoc _ _ _)
  have h1 : homologyMap g 0 = 0 := by
    have := homologyFunctorFactors_hom_naturality g 0
    rw [hg] at this
    erw [Functor.map_comp, hx, zero_comp, zero_comp] at this
    exact zero_of_epi_comp ((homologyFunctorFactors C 0).hom.app _) this.symm
  obtain ⟨T, e, he, H⟩ := exists_epi_of_chain g h1
  refine ⟨T, e, he, fun P' c => ?_⟩
  have := H P' c
  rw [Functor.map_comp, hg] at this
  rw [← cancel_mono (i.inv ≫ Q.map s), zero_comp, Category.assoc]
  exact this
end LateralTheory.E.H0Kernel
