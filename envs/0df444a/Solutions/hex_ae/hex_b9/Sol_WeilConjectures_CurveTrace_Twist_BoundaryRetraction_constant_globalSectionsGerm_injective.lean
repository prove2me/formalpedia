-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.BoundaryRetraction.constant_globalSectionsGerm_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:37.286959+00:00
-- url     : https://prove2.me/submissions/52416758-2c93-43b1-af0c-a02a500b862b

import Mathlib
import Definitions.hex_fb.hex_78.Def_WeilConjectures_CurveTrace_PerfectGlobalSectionsGerm
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Twist.BoundaryRetraction.constant_globalSectionsGerm_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X) (F : SmallEtaleAbelianSheaf X)

variable {F} {H : SmallEtaleAbelianSheaf X} (a : F ⟶ H)
theorem globalSectionsGerm_naturality :
    CompactSupportModel.sectionsFunctor.map a ≫ globalSectionsGerm s H =
      globalSectionsGerm s F ≫ (Scheme.pointSmallEtale s).sheafFiber.map a := by
  dsimp only [globalSectionsGerm]
  rw [← Category.assoc, globalSectionsIso_naturality, Category.assoc,
    ← (Scheme.pointSmallEtale s).toPresheafFiber_naturality, ← Category.assoc]
  rfl

variable {Y : Scheme.{0}}
  (f : X ⟶ Y)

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

theorem LC_globalSectionsGerm_injective [PreconnectedSpace X] {Ω : Type} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    Function.Injective (globalSectionsGerm s (LocConstU.LC (X := X) A)) := by
  intro z₁ z₂ h
  apply (globalSectionsEquiv (LocConstU.LC (X := X) A)).injective
  have h' : (Scheme.pointSmallEtale s).toPresheafFiber (topEtale X) (topPt (s := s))
      (LocConstU.LC (X := X) A).obj (globalSectionsEquiv _ z₁) =
    (Scheme.pointSmallEtale s).toPresheafFiber (topEtale X) (topPt (s := s))
      (LocConstU.LC (X := X) A).obj (globalSectionsEquiv _ z₂) := h
  obtain ⟨Y, f, y, -, hf⟩ := ((Scheme.pointSmallEtale s).toPresheafFiber_eq_iff' _ _ _ _).1 h'
  let g₁ : LocallyConstant X A := globalSectionsEquiv _ z₁
  let g₂ : LocallyConstant X A := globalSectionsEquiv _ z₂
  let q : Y.left := y.left (default : Spec (.of Ω))
  have hq : g₁ (f.left.base q) = g₂ (f.left.base q) :=
    congrArg (fun u : LocallyConstant Y.left A => u q) hf
  change g₁ = g₂
  ext w
  rw [g₁.apply_eq_of_preconnectedSpace w (f.left.base q), hq,
    g₂.apply_eq_of_preconnectedSpace (f.left.base q) w]

/-- Global sections of a constant sheaf inject into a stalk on a connected scheme -/
theorem _root_.solution [PreconnectedSpace X] {Ω : Type} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    Function.Injective (globalSectionsGerm s (const X A)) := by
  intro x y h
  have hn := globalSectionsGerm_naturality s (LocConstU.constIsoLC (X := X) A).hom
  have hx := ConcreteCategory.congr_hom hn x
  have hy := ConcreteCategory.congr_hom hn y
  simp only [ConcreteCategory.comp_apply] at hx hy
  apply (CompactSupportModel.sectionsFunctor.mapIso
    (LocConstU.constIsoLC (X := X) A)).addCommGroupIsoToAddEquiv.injective
  apply LC_globalSectionsGerm_injective A s
  change globalSectionsGerm s _ (CompactSupportModel.sectionsFunctor.map _ x) =
    globalSectionsGerm s _ (CompactSupportModel.sectionsFunctor.map _ y)
  rw [hx, hy, h]

variable {Z : Scheme.{0}} (i : Z ⟶ X) {K : Type} [Field K] [IsAlgClosed K]
  (c : X ⟶ Spec (.of K)) [IsFinite (i ≫ c)]

end Constant

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {K : Type} [Field K] [IsAlgClosed K] [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [IsFinite (i ≫ c)] (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0)
  (M : ModuleCat.{1} (ZMod n)) [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]

end WeilConjectures.CurveTrace.Twist.BoundaryRetraction
end

end
