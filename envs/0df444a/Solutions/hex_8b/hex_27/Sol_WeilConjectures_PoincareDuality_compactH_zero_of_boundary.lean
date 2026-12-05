-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.compactH_zero_of_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:19.334817+00:00
-- url     : https://prove2.me/submissions/ceebc164-ac85-42b8-a93e-2511a64c1816

import Mathlib
import Definitions.hex_51.hex_a3.Def_WeilConjectures_PoincareDuality_CurveDualityAux
import Definitions.hex_d4.hex_2d.Def_WeilConjectures_CurveTrace_HcBasicHeavy1
import Theorems.hex_ae.hex_b9.Thm_WeilConjectures_CurveTrace_Twist_BoundaryRetraction_constant_globalSectionsGerm_injective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.compactH_zero_of_boundary`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Abstract

universe u

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)

variable {G : Type*} [AddCommGroup G] (e : S.X₃.H 0 ≃+ G)

include hS in

theorem range_H_map_f_zero :
    (Sheaf.H.map S.f 0).range = (e.toAddMonoidHom.comp (Sheaf.H.map S.g 0)).ker := by
  rw [map_f_range hS 0]
  ext x
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.map_eq_zero_iff]

end Abstract

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

theorem range_HcToH_zero (F : SmallEtaleAbelianSheaf X) :
    (HcToH i F 0).range = (resZ i F).ker :=
  range_H_map_f_zero (excision_shortExact i F) (eZ i F)

section FiniteZ

variable {k : Type} [Field k] [IsSepClosed k] (c : X ⟶ Spec (CommRingCat.of k))
  [IsFinite (i ≫ c)]

end FiniteZ

end WeilConjectures.CurveTrace
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (F : SmallEtaleAbelianSheaf Y)
  (H : SmallEtaleAbelianSheaf X) (a : (smallEtalePullback f).obj F ⟶ H)

theorem extZero_pullbackCoefficient (v : F.H 0) :
    Ext.addEquiv₀ (Sheaf.H.map a 0
      ((Ext.mk₀ (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp
        (v.mapExactFunctor (smallEtalePullback f)) (zero_add 0))) =
    CompactSupportModel.sectionsFunctor.map a ((Godement.sectionsPullback f).app F (Ext.addEquiv₀ v)) := by
  apply (Ext.mk₀_bijective _ H).injective
  rw [Ext.mk₀_addEquiv₀_apply]
  conv_lhs => rw [← Ext.mk₀_addEquiv₀_apply v]
  simp only [Sheaf.H.map_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  rfl
end WeilConjectures.CurveTrace
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y Z : Scheme.{0}}

theorem extZero_constantSectionsPullback (f : X ⟶ Y) (A : Ab.{1}) (v : (const Y A).H 0) :
    Ext.addEquiv₀ (pullbackH f A 0 v) = constantSectionsPullback f A (Ext.addEquiv₀ v) := by
  have h := extZero_pullbackCoefficient f (const Y A) (const X A) (constIso f A).hom v
  simp only [Sheaf.H.map_apply] at h
  simp only [pullbackH, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Ext.comp_assoc_of_third_deg_zero]
  simp only [Ext.comp_assoc_of_third_deg_zero] at h
  convert h using 1 <;> rfl

end WeilConjectures.CurveTrace
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (A : Ab.{1})

theorem globalSectionsEquiv_constantGlobalSection (m : A) :
    globalSectionsEquiv (const X A) (constantGlobalSection X A m) =
      (WeilConjectures.HigherDirectImage.Sp.cAdjX X).unit.app A m := by
  let z := (AddCommGrpCat.uliftZMultiplesAddEquiv A).symm m
  let adj := WeilConjectures.HigherDirectImage.Sp.cAdjX X
  have h := adj.homEquiv_naturality_left z (𝟙 (const X A))
  simp only [Category.comp_id, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id] at h
  have hz : z (ULift.up 1) = m := (AddCommGrpCat.uliftZMultiplesAddEquiv A).apply_symm_apply m
  have hv := ConcreteCategory.congr_hom h (ULift.up 1)
  simp only [ConcreteCategory.comp_apply, hz] at hv
  convert hv using 1 <;> rfl

variable {X} {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
theorem globalSectionsGerm_constantGlobalSection (m : A) :
    globalSectionsGerm s (const X A) (constantGlobalSection X A m) =
      WeilConjectures.HigherDirectImage.Sp.constGerm s A m := by
  change (Scheme.pointSmallEtale s).toPresheafFiber _ (topPt (s := s)) (const X A).obj
    (globalSectionsEquiv (const X A) (constantGlobalSection X A m)) = _
  rw [globalSectionsEquiv_constantGlobalSection]
  rfl

variable {Y : Scheme.{0}} (f : X ⟶ Y)
theorem sectionsPullback_constantGlobalSection (m : A) :
    CompactSupportModel.sectionsFunctor.map (constIso f A).hom
      ((Godement.sectionsPullback f).app (const Y A) (constantGlobalSection Y A m)) =
    constantGlobalSection X A m := by
  let z := (AddCommGrpCat.uliftZMultiplesAddEquiv A).symm m
  have h : (smallEtalePullback f).map ((constantSheaf (smallEtaleSiteTopology Y) Ab.{1}).map z) ≫
      (constIso f A).hom = (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).hom ≫
        (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map z :=
    (smallEtalePullbackConstantIso f).hom.naturality z
  change ((constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫
    (smallEtalePullback f).map ((constantSheaf (smallEtaleSiteTopology Y) Ab.{1}).map z)) ≫
      (constIso f A).hom = _
  rw [Category.assoc, h, Iso.inv_hom_id_assoc]
  rfl
end WeilConjectures.CurveTrace
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale WeilConjectures.CurveTrace
namespace WeilConjectures.CurveTrace.Twist.BoundaryRetraction
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

section Constant
variable {X : Scheme.{0}} (A : Ab.{1})

theorem constant_section_eq [PreconnectedSpace X] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (x : CompactSupportModel.sectionsFunctor.obj (const X A)) :
    ∃ m, x = constantGlobalSection X A m := by
  obtain ⟨m, hm⟩ := (WeilConjectures.HigherDirectImage.Sp.bijective_constGerm s A).surjective
    (globalSectionsGerm s (const X A) x)
  exact ⟨m, constant_globalSectionsGerm_injective A s
    ((globalSectionsGerm_constantGlobalSection A s m).trans hm).symm⟩

variable {Z : Scheme.{0}} (i : Z ⟶ X) {K : Type} [Field K] [IsAlgClosed K]
  (c : X ⟶ Spec (.of K)) [IsFinite (i ≫ c)]

end Constant

variable {Z X : Scheme.{0}}
  (i : Z ⟶ X)
  [IsClosedImmersion i]
  {K : Type}
  [Field K]
  [IsAlgClosed K]
  [IsIntegral X]
  (c : X ⟶ Spec (.of K))
  [SmoothOfRelativeDimension 1 c]
  [IsProper c]
  [IsFinite (i ≫ c)]
  (n : ℕ)
  [NeZero n]
  (M : ModuleCat.{1} (ZMod n))
  [Module.Finite (ZMod n) M]
  [Module.Projective (ZMod n) M]

end WeilConjectures.CurveTrace.Twist.BoundaryRetraction
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace

namespace WeilConjectures.PoincareDuality

set_option backward.isDefEq.respectTransparency.types false

variable {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

private theorem resZ_const_apply (A : Ab.{1}) (x : (const X A).H 0) :
    Sheaf.H.map (constIso i A).hom 0 (resZ i (const X A) x) = pullbackH i A 0 x := by
  obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  let adj := smallEtalePullbackPushforwardAdjunction i
  change Sheaf.H.map (constIso i A).hom 0
    (HClosed i _ 0 (Sheaf.H.map (adj.unit.app (const X A)) 0 (Ext.mk₀ a))) = _
  rw [Sheaf.H.map_apply (adj.unit.app (const X A)), Ext.mk₀_comp_mk₀]
  unfold HClosed
  rw [AddMonoidHom.comp_apply, extAdj_mk₀, AddMonoidHom.mk'_apply]
  have he : (adj.homEquiv _ _).symm (a ≫ adj.unit.app (const X A)) =
      (smallEtalePullback i).map a := by
    apply (adj.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
    exact adj.unit.naturality a
  rw [he]
  simp only [pullbackH, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Sheaf.H.map_apply,
    Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Category.assoc]

private theorem constantSectionsPullback_injective [PreconnectedSpace X] [Nonempty Z]
    (A : Ab.{1}) : Function.Injective (constantSectionsPullback i A) := by
  let s := geomPt Z (Classical.arbitrary Z)
  intro x y h
  obtain ⟨a, rfl⟩ := Twist.BoundaryRetraction.constant_section_eq A (s ≫ i) x
  obtain ⟨b, rfl⟩ := Twist.BoundaryRetraction.constant_section_eq A (s ≫ i) y
  change CompactSupportModel.sectionsFunctor.map (constIso i A).hom
      ((Godement.sectionsPullback i).app (const X A) (constantGlobalSection X A a)) =
    CompactSupportModel.sectionsFunctor.map (constIso i A).hom
      ((Godement.sectionsPullback i).app (const X A) (constantGlobalSection X A b)) at h
  rw [sectionsPullback_constantGlobalSection, sectionsPullback_constantGlobalSection] at h
  have h' := congrArg (globalSectionsGerm s (const Z A)) h
  rw [globalSectionsGerm_constantGlobalSection, globalSectionsGerm_constantGlobalSection] at h'
  rw [(WeilConjectures.HigherDirectImage.Sp.bijective_constGerm s A).injective h']

theorem resZ_const_injective [PreconnectedSpace X] [Nonempty Z] (A : Ab.{1}) :
    Function.Injective (resZ i (const X A)) := by
  intro x y h
  apply Ext.addEquiv₀.injective
  apply constantSectionsPullback_injective i A
  rw [← extZero_constantSectionsPullback, ← extZero_constantSectionsPullback,
    ← resZ_const_apply, ← resZ_const_apply, h]

/-- Compactly supported H⁰ vanishes when the boundary is nonempty -/
theorem _root_.solution [PreconnectedSpace X] [Nonempty Z] (A : Ab.{1}) :
    Subsingleton (SmallEtaleCohomology X
      ((shriek (jCompl i)).obj (const (openCompl i).toScheme A)) 0) := by
  have hzero : Subsingleton (Hc i (const X A) 0) := by
    refine ⟨fun x y => (HcToH_zero_injective i _) ?_⟩
    apply resZ_const_injective i A
    have hx : HcToH i (const X A) 0 x ∈ (resZ i (const X A)).ker := by
      rw [← range_HcToH_zero]
      exact ⟨x, rfl⟩
    have hy : HcToH i (const X A) 0 y ∈ (resZ i (const X A)).ker := by
      rw [← range_HcToH_zero]
      exact ⟨y, rfl⟩
    exact (AddMonoidHom.mem_ker.mp hx).trans (AddMonoidHom.mem_ker.mp hy).symm
  exact (hIso (CurveDu.eUA i A) 0).toEquiv.subsingleton

end WeilConjectures.PoincareDuality
end

end
