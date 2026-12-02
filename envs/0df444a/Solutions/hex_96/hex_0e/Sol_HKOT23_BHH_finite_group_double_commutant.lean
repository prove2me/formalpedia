-- Prove2me | solution 1 for HKOT23.BHH.finite_group_double_commutant
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:50:45.024899+00:00
-- url     : https://prove2.me/submissions/66d692fa-0b1b-4ad0-b0ab-fb04c296cacb

import Mathlib
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH
open Module

theorem groupAlgebra_image_mem_span {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (a : MonoidAlgebra ℂ G) :
    ρ.asAlgebraHom a ∈ Submodule.span ℂ (Set.range ρ) := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
  | single g c =>
    rw [Representation.asAlgebraHom_single]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨g,rfl⟩)







end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open Module

theorem solution {G V I : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [Fintype I]
    (ρ : Representation ℂ G V) (b : Basis I ℂ V) (T : Module.End ℂ V)
    (hT : ∀ S : Module.End ℂ V,(∀ g,Commute (ρ g) S) → Commute S T) :
    T ∈ Submodule.span ℂ (Set.range ρ) := by
  classical
  let e := ρ.asModuleEquiv
  have hcomm (s : Module.End (MonoidAlgebra ℂ G) ρ.asModule) (g : G) :
      Commute (ρ g) (e.toLinearMap ∘ₗ s.restrictScalars ℂ ∘ₗ e.symm.toLinearMap) := by
    ext v
    change ρ g (e (s (e.symm v)))=e (s (e.symm (ρ g v)))
    rw [Representation.asModuleEquiv_symm_map_rho,s.map_smul]
    rw [Representation.asModuleEquiv_map_smul,Representation.asAlgebraHom_of]
  let f : Module.End (Module.End (MonoidAlgebra ℂ G) ρ.asModule) ρ.asModule :=
    { toFun := fun x => e.symm (T (e x))
      map_add' := by intro x y; simp
      map_smul' := by
        intro s x
        apply e.injective
        change T (e (s x))=e (s (e.symm (T (e x))))
        have hh := congrArg (fun L : Module.End ℂ V => L (e x))
          (hT (e.toLinearMap ∘ₗ s.restrictScalars ℂ ∘ₗ e.symm.toLinearMap) (hcomm s)).eq
        change e (s (e.symm (T (e x))))=T (e (s (e.symm (e x)))) at hh
        simpa only [LinearEquiv.symm_apply_apply] using hh.symm }
  let bm := b.map e.symm
  obtain ⟨a,ha⟩ := jacobson_density f (Finset.univ.image bm)
  have heq : T=ρ.asAlgebraHom a := by
    apply b.ext
    intro i
    have hh := congrArg e (ha (bm i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
    change e (e.symm (T (e (e.symm (b i)))))=e (a • e.symm (b i)) at hh
    simpa only [e,LinearEquiv.apply_symm_apply,Representation.asModuleEquiv_map_smul] using hh
  rw [heq]
  exact HKOT23.BHH.groupAlgebra_image_mem_span ρ a
