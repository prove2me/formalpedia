-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.lineKummer_projectiveKummer_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:11:10.286095+00:00
-- url     : https://prove2.me/submissions/ad306658-f87d-4be2-824d-bee6d2ced47a

import Mathlib
import Definitions.hex_8a.hex_83.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionCoefficient
import Definitions.hex_cc.hex_5e.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerGerm
import Definitions.hex_eb.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGermHeavy
import Theorems.hex_99.hex_1a.Thm_WeilConjectures_PoincareDuality_TraceFK_isIso_projectiveLine_const_two_baseChange
import Theorems.hex_51.hex_44.Thm_WeilConjectures_PoincareDuality_TraceFK_lineKummer_KummerClass_common_fibre
import Theorems.hex_70.hex_df.Thm_WeilConjectures_PoincareDuality_TraceFK_lineKummer_constGerm_pullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.lineKummer_projectiveKummer_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.HigherDirectImage.Sp (constGerm tP)

namespace WeilConjectures.PoincareDuality.TraceFK

theorem lineKummer_globalGerm_coefficient {X Y : Scheme.{0}} (f : X ⟶ Y)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ Y)
    (q : ℕ) {F G : SmallEtaleAbelianSheaf X} (a : F ⟶ G)
    (x : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F q) :
    (Scheme.pointSmallEtale p).sheafFiber.map ((higherDirectImage f q).map a)
      ((Scheme.pointSmallEtale p).toPresheafFiber (topEtale Y) (tP p)
        ((higherDirectImage f q).obj F).obj (higherGlobalSection f q x)) =
    (Scheme.pointSmallEtale p).toPresheafFiber (topEtale Y) (tP p)
      ((higherDirectImage f q).obj G).obj
        (higherGlobalSection f q (x.comp (Ext.mk₀ a) (add_zero q))) := by
  have h := (Scheme.pointSmallEtale p).toPresheafFiber_naturality_apply
    ((higherDirectImage f q).map a).hom (topEtale Y) (tP p) (higherGlobalSection f q x)
  exact h.trans (congrArg (fun z ↦ (Scheme.pointSmallEtale p).toPresheafFiber
    (topEtale Y) (tP p) ((higherDirectImage f q).obj G).obj z)
      (higherGlobalSection_coefficient f q a x))

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite GrothendieckTopology
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.HigherDirectImage.Sp (constGerm bijective_constGerm tP)
open WeilConjectures.Etale.TorsionColim (zmodAb_hom_ext)

namespace WeilConjectures.PoincareDuality.TraceFK

theorem lineKummer_KummerClass_globalGerm_eq
    (K : Type) [Field K] [PerfectField K]
    {A B Ω : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra.FiniteType K A] [Algebra K B] [Algebra.FiniteType K B]
    [Field Ω] [IsAlgClosed Ω]
    (φ : A →+* B) (ρ : B →+* Ω) {g : P1 B ⟶ P1 A} {w : P1 Ω ⟶ P1 B}
    (h : IsPullback g (P1.π B) (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hw : IsPullback w (P1.π Ω) (P1.π B) (Spec.map (CommRingCat.ofHom ρ)))
    (m : ℕ) [NeZero m] {ζA : A} {ζB : B}
    (hζA : ζA ^ m = 1) (huA : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζA ^ k - 1))
    (hζB : ζB ^ m = 1) (huB : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζB ^ k - 1))
    (hroot : φ ζA = ζB)
    (hΓA : IsUnit (m : Γ(P1 A, ⊤))) (hΓB : IsUnit (m : Γ(P1 B, ⊤)))
    (hmB : IsUnit (m : B)) :
    let p := Spec.map (CommRingCat.ofHom ρ)
    let R := (higherDirectImage (P1.π B) 2).obj (constZN (P1 B) m)
    (Scheme.pointSmallEtale p).toPresheafFiber (topEtale _) (tP p) R.obj
      (higherGlobalSection (P1.π B) 2
        ((res g (constZN (P1 A) m) 2 (projectiveLineKummerClass A m hζA huA hΓA)).comp
          (Ext.mk₀ (constIso g (ZN.{0} m)).hom) (add_zero 2))) =
    (Scheme.pointSmallEtale p).toPresheafFiber (topEtale _) (tP p) R.obj
      (higherGlobalSection (P1.π B) 2 (projectiveLineKummerClass B m hζB huB hΓB)) := by
  intro p R
  let x := (res g (constZN (P1 A) m) 2 (projectiveLineKummerClass A m hζA huA hΓA)).comp
    (Ext.mk₀ (constIso g (ZN.{0} m)).hom) (add_zero 2)
  let y := projectiveLineKummerClass B m hζB huB hΓB
  let p₀ := 𝟙 (Spec (.of Ω))
  let Φ := Scheme.pointSmallEtale p₀
  haveI : IsIso (higherDirectImageBaseChange hw 2 (constZN (P1 B) m)) :=
    isIso_projectiveLine_const_two_baseChange K Ω hw m hmB
  let d := (sheafFiberPullbackIso p p₀).hom.app R ≫
    Φ.sheafFiber.map (higherDirectImageBaseChange hw 2 (constZN (P1 B) m))
  haveI : IsIso d := inferInstance
  apply (ConcreteCategory.bijective_of_isIso d).1
  have hx := higherGlobalSection_germ_baseChange hw p₀ 2 x
  have hy := higherGlobalSection_germ_baseChange hw p₀ 2 y
  simp only [p₀, Category.id_comp] at hx hy
  change d ((Scheme.pointSmallEtale p).toPresheafFiber (topEtale _) (tP p) R.obj
      (higherGlobalSection (P1.π B) 2 x)) =
    d ((Scheme.pointSmallEtale p).toPresheafFiber (topEtale _) (tP p) R.obj
      (higherGlobalSection (P1.π B) 2 y))
  rw [show d ((Scheme.pointSmallEtale p).toPresheafFiber (topEtale _) (tP p) R.obj
      (higherGlobalSection (P1.π B) 2 x)) = _ from hx]
  rw [show d ((Scheme.pointSmallEtale p).toPresheafFiber (topEtale _) (tP p) R.obj
      (higherGlobalSection (P1.π B) 2 y)) = _ from hy]
  have hmΩ : (m : Ω) ≠ 0 := by
    have hu := hmB.map ρ
    rwa [map_natCast, isUnit_iff_ne_zero] at hu
  exact congrArg
    (fun z ↦ Φ.toPresheafFiber (topEtale _) (tP p₀)
      ((higherDirectImage (P1.π Ω) 2).obj ((smallEtalePullback w).obj (constZN (P1 B) m))).obj
      (higherGlobalSection (P1.π Ω) 2 z))
    (lineKummer_KummerClass_common_fibre φ ρ h hw m hζA huA hζB huB hroot hΓA hΓB hmΩ)

/-- The Kummer class of the projective line commutes with base change -/
theorem _root_.solution
    (K : Type) [Field K] [PerfectField K]
    {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra.FiniteType K A] [Algebra K B] [Algebra.FiniteType K B]
    (φ : A →+* B) {g : P1 B ⟶ P1 A}
    (h : IsPullback g (P1.π B) (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (m : ℕ) [NeZero m] {ζA : A} {ζB : B}
    (hζA : ζA ^ m = 1) (huA : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζA ^ k - 1))
    (hζB : ζB ^ m = 1) (huB : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζB ^ k - 1))
    (hroot : φ ζA = ζB)
    (hΓA : IsUnit (m : Γ(P1 A, ⊤))) (hΓB : IsUnit (m : Γ(P1 B, ⊤)))
    (hmB : IsUnit (m : B)) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        (projectiveLineKummerMap A m hζA huA hΓA) ≫
      higherDirectImageBaseChange h 2 (constZN (P1 A) m) ≫
      (higherDirectImage (P1.π B) 2).map (constIso g (ZN.{0} m)).hom =
    (constIso (Spec.map (CommRingCat.ofHom φ)) (ZN.{0} m)).hom ≫
      projectiveLineKummerMap B m hζB huB hΓB := by
  let s := Spec.map (CommRingCat.ofHom φ)
  let eA := projectiveLineKummerMap A m hζA huA hΓA
  let eB := projectiveLineKummerMap B m hζB huB hΓB
  let L := (smallEtalePullback s).map eA ≫
    higherDirectImageBaseChange h 2 (constZN (P1 A) m) ≫
      (higherDirectImage (P1.π B) 2).map (constIso g (ZN.{0} m)).hom
  let R := (constIso s (ZN.{0} m)).hom ≫ eB
  have hstalk {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ρ : B →+* Ω) :
      (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom ρ))).sheafFiber.map L =
      (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom ρ))).sheafFiber.map R := by
    let p := Spec.map (CommRingCat.ofHom ρ)
    let Φ := Scheme.pointSmallEtale p
    let Ψ := Scheme.pointSmallEtale (p ≫ s)
    let b := sheafFiberPullbackIso s p
    let a := constGerm (p ≫ s) (ZN.{0} m) ≫ b.hom.app (constZN (Spec (.of A)) m)
    haveI : IsIso (constGerm (p ≫ s) (ZN.{0} m)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_constGerm _ _)
    haveI : IsIso a := inferInstance
    apply (cancel_epi a).mp
    apply zmodAb_hom_ext
    letI : Algebra B Ω := ρ.toAlgebra
    let w := P1.bcMap B Ω
    have hw := P1.isPullback_bcMap B Ω
    let x := (res g (constZN (P1 A) m) 2 (projectiveLineKummerClass A m hζA huA hΓA)).comp
      (Ext.mk₀ (constIso g (ZN.{0} m)).hom) (add_zero 2)
    have hL : Φ.sheafFiber.map L (a ⟨1⟩) =
        Φ.toPresheafFiber (topEtale _) (tP p)
          ((higherDirectImage (P1.π B) 2).obj (constZN (P1 B) m)).obj
          (higherGlobalSection (P1.π B) 2 x) := by
      have hn := ConcreteCategory.congr_hom (b.hom.naturality eA)
        (constGerm (p ≫ s) (ZN.{0} m) ⟨1⟩)
      simp only [Functor.comp_map, ConcreteCategory.comp_apply] at hn
      simp only [L, Functor.map_comp, ConcreteCategory.comp_apply]
      change Φ.sheafFiber.map ((higherDirectImage (P1.π B) 2).map (constIso g (ZN.{0} m)).hom)
        (Φ.sheafFiber.map (higherDirectImageBaseChange h 2 (constZN (P1 A) m))
          (Φ.sheafFiber.map ((smallEtalePullback s).map eA)
            (b.hom.app (constZN (Spec (.of A)) m) (constGerm (p ≫ s) (ZN.{0} m) ⟨1⟩)))) = _
      let k := Φ.sheafFiber.map
        ((higherDirectImage (P1.π B) 2).map (constIso g (ZN.{0} m)).hom)
      let q := Φ.sheafFiber.map
        (higherDirectImageBaseChange h 2 (constZN (P1 A) m))
      have hg := projectiveLineKummerMap_germ_one A (p ≫ s) m hζA huA hΓA
      have hbc := higherGlobalSection_germ_baseChange h p 2
        (projectiveLineKummerClass A m hζA huA hΓA)
      exact (congrArg (fun y ↦ k (q y)) hn.symm).trans
        ((congrArg (fun y ↦ k (q (b.hom.app
          ((higherDirectImage (P1.π A) 2).obj (constZN (P1 A) m)) y))) hg).trans
          ((congrArg k hbc).trans
            (lineKummer_globalGerm_coefficient (P1.π B) p 2
              (constIso g (ZN.{0} m)).hom _)))
    have hR : Φ.sheafFiber.map R (a ⟨1⟩) =
        Φ.toPresheafFiber (topEtale _) (tP p)
          ((higherDirectImage (P1.π B) 2).obj (constZN (P1 B) m)).obj
          (higherGlobalSection (P1.π B) 2 (projectiveLineKummerClass B m hζB huB hΓB)) := by
      simp only [R, Functor.map_comp, ConcreteCategory.comp_apply]
      change Φ.sheafFiber.map eB
        (Φ.sheafFiber.map (constIso s (ZN.{0} m)).hom
          (b.hom.app (constZN (Spec (.of A)) m) (constGerm (p ≫ s) (ZN.{0} m) ⟨1⟩))) = _
      rw [lineKummer_constGerm_pullback, projectiveLineKummerMap_germ_one]
    exact hL.trans ((lineKummer_KummerClass_globalGerm_eq K φ ρ h hw m
      hζA huA hζB huB hroot hΓA hΓB hmB).trans hR.symm)
  have hP := isConservative_pointSmallEtale_ulift (fun z : Spec (.of B) ↦ algPt _ z) (by
    ext z
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨z, default, algPt_default _ z⟩)
  apply (hP.jointlyFaithful (A := Ab.{1})).map_injective
  rintro ⟨_, ⟨z⟩⟩
  let Ω := AlgebraicClosure ((Spec (.of B)).residueField z)
  let ρ : B →+* Ω := (Spec.preimage (algPt (Spec (.of B)) z)).hom
  have hs := hstalk ρ
  have hp : Spec.map (CommRingCat.ofHom ρ) = algPt (Spec (.of B)) z := Spec.map_preimage _
  rw [hp] at hs
  change (Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt (Spec (.of B)) z))).sheafFiber.map L =
    (Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt (Spec (.of B)) z))).sheafFiber.map R
  rw [← cancel_mono ((sheafFiberUliftIso _).hom.app _),
    NatTrans.naturality, NatTrans.naturality, hs]

end WeilConjectures.PoincareDuality.TraceFK
end

end
