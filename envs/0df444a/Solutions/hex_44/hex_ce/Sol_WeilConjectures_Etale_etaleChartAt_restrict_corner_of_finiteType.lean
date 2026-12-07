-- Prove2me | solution 1 for WeilConjectures.Etale.etaleChartAt_restrict_corner_of_finiteType
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:18:17.480533+00:00
-- url     : https://prove2.me/submissions/53b3d4f7-03d9-4ed5-ab31-4eec2b640b9d

import Mathlib
import Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy
import Theorems.hex_aa.hex_98.Thm_WeilConjectures_Etale_affineSpaceTop_openSection_eq
import Theorems.hex_98.hex_0d.Thm_WeilConjectures_Etale_finiteFirst_isLE_composite
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_bc.hex_3b.Thm_WeilConjectures_Etale_finiteFirst_isLE_second
import Theorems.hex_77.hex_7e.Thm_WeilConjectures_Etale_finiteFirst_isLE_total
import Theorems.hex_a6.hex_d0.Thm_WeilConjectures_Etale_finiteFirst_levelDiagram
import Theorems.hex_4d.hex_8c.Thm_WeilConjectures_Etale_finiteFirst_torsion_composite
import Theorems.hex_73.hex_8f.Thm_WeilConjectures_Etale_finiteFirst_torsion_second
import Theorems.hex_2a.hex_66.Thm_WeilConjectures_Etale_lerayLevelDiagram_comp_homology_single
import Theorems.hex_39.hex_ea.Thm_WeilConjectures_Etale_lerayLevelDiagram_comp_shriek
import Theorems.hex_0f.hex_09.Thm_WeilConjectures_Etale_lerayLevelDiagram_of_iso
import Theorems.hex_34.hex_44.Thm_WeilConjectures_Etale_lerayShriekCorner_assoc
import Theorems.hex_1a.hex_ba.Thm_WeilConjectures_Etale_lerayShriekCorner_assoc_firstTop
import Theorems.hex_18.hex_16.Thm_WeilConjectures_Etale_lerayShriekCorner_crossNat
import Theorems.hex_4a.hex_27.Thm_WeilConjectures_Etale_etaleChartAt_level_read_of_finiteType
import Theorems.hex_df.hex_3e.Thm_WeilConjectures_Etale_varThree_degreeZero_restrict_open_etaleChart

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etaleChartAt_restrict_corner_of_finiteType`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open private WeilConjectures.PoincareDuality.TraceFK.finiteShriekSingleIso from Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma rr_tors_map {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [Preadditive 𝒞] [Preadditive 𝒟]
    (F : 𝒞 ⥤ 𝒟) [F.Additive] {A : 𝒞} {n : ℕ} (h : n • 𝟙 A = 0) : n • 𝟙 (F.obj A) = 0 := by
  rw [← F.map_id, ← F.map_nsmul, h, F.map_zero]

private lemma rr_tors_iso {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] {A B : 𝒞} (e : A ≅ B) {n : ℕ}
    (h : n • 𝟙 B = 0) : n • 𝟙 A = 0 := by
  have h' : e.hom ≫ (n • 𝟙 B) ≫ e.inv = n • 𝟙 A := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Iso.hom_inv_id]
  rw [← h', h, Limits.zero_comp, Limits.comp_zero]

set_option backward.isDefEq.respectTransparency.types false in

private theorem rr_corner_base {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w w' : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [LocallyOfFiniteType (p ≫ w')] [LocallyOfFiniteType (q ≫ w')]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    [∀ x, ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x))) = 0) :
    lerayShriekCorner w j p k q i r hp hq hr h d e ℓ hd hS G hG ht =
      lerayShriekCorner w' j p k q i r hp hq hr h d e ℓ hd hS G hG ht := rfl

private theorem rr_assoc_app {D 𝒜 ℬ 𝒞 ℰ : Type*} [Category* D] [Category* 𝒜] [Category* ℬ] [Category* 𝒞]
    [Category* ℰ] (G : D ⥤ 𝒜) (R1 : 𝒜 ⥤ ℬ) (Rc : ℬ ⥤ ℰ) (Ra : ℬ ⥤ 𝒞) (RC : 𝒞 ⥤ ℰ) (RW : 𝒜 ⥤ ℰ)
    (RaW : 𝒜 ⥤ 𝒞) (E1 : G ⋙ RW ≅ G ⋙ R1 ⋙ Rc) (EG : (G ⋙ R1) ⋙ Rc ≅ (G ⋙ R1) ⋙ Ra ⋙ RC)
    (EW : G ⋙ RW ≅ G ⋙ RaW ⋙ RC) (cA : G ⋙ RaW ⟶ G ⋙ R1 ⋙ Ra)
    (h : E1.hom ≫ (Functor.associator G R1 Rc).inv ≫ EG.hom ≫ (Functor.associator G R1 (Ra ⋙ RC)).hom =
      EW.hom ≫ (Functor.associator G RaW RC).inv ≫ Functor.whiskerRight cA RC ≫
        (Functor.associator G (R1 ⋙ Ra) RC).hom ≫ Functor.whiskerLeft G (Functor.associator R1 Ra RC).hom)
    (x : D) :
    E1.hom.app x ≫ EG.hom.app x = EW.hom.app x ≫ RC.map (cA.app x) := by
  have := congrArg (fun t => t.app x) h
  simpa using this

private theorem rr_app_of_iso {D 𝒟 : Type*} [Category* D] [Category* 𝒟] {F G F' G' : D ⥤ 𝒟}
    (E : F ≅ G) (C : F' ≅ G') (hF : F = F') (hG : G' = G) (h : E = eqToIso hF ≪≫ C ≪≫ eqToIso hG) (x : D) :
    E.hom.app x = eqToHom (congrArg (fun H => H.obj x) hF) ≫ C.hom.app x ≫
      eqToHom (congrArg (fun H => H.obj x) hG) := by
  subst h
  simp [eqToHom_app]

private theorem rr_map_read {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] {F F' : 𝒜 ⥤ ℬ} (hF : F = F')
    {a a' b : 𝒜} (ha : a = a') (f : a ⟶ b) (f' : a' ⟶ b) (hf : f = eqToHom ha ≫ f') :
    F.map f = eqToHom (by subst hF ha; rfl : F.obj a = F'.obj a') ≫ F'.map f' ≫
      eqToHom (by subst hF; rfl : F'.obj b = F.obj b) := by
  subst hF ha
  simp [hf]

private theorem rr_eq_pair {𝒞 : Type*} [Category* 𝒞] {a b : 𝒞} (p : a = b) (q : b = a) :
    eqToHom p ≫ eqToHom q = 𝟙 a := by
  simp

private theorem rr_left {𝒮 𝒴 : Type*} [Category* 𝒮] [Category* 𝒴] (Rm : 𝒴 ⥤ 𝒮)
    {x0 n0 n1 m1 m2 m2' t : 𝒮} {y0 y1 y2 y3 : 𝒴}
    (eq0 : x0 ⟶ n0) (C : n0 ⟶ n1) (q1 : n1 ⟶ m1) (q2 : m1 ⟶ n1) (M : n1 ⟶ m2) (q3 : m2 ⟶ m2')
    (q4 : m2' ⟶ m2) (CmV : m2 ⟶ Rm.obj y2) (T : y2 ⟶ y3) (σm : Rm.obj y3 ⟶ t)
    (CmW : n1 ⟶ Rm.obj y1) (κC : y1 ⟶ y2) (Ca : n0 ⟶ Rm.obj y0) (Inn : y0 ⟶ y1)
    (h12 : q1 ≫ q2 = 𝟙 n1) (h34 : q3 ≫ q4 = 𝟙 m2) (hc : M ≫ CmV = CmW ≫ Rm.map κC)
    (hd : C ≫ CmW = Ca ≫ Rm.map Inn) :
    (eq0 ≫ C ≫ q1) ≫ (q2 ≫ M ≫ q3) ≫ q4 ≫ CmV ≫ Rm.map T ≫ σm =
      eq0 ≫ Ca ≫ Rm.map (Inn ≫ κC ≫ T) ≫ σm := by
  simp only [Category.assoc]
  rw [reassoc_of% h12, reassoc_of% h34, reassoc_of% hc, reassoc_of% hd, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]

private theorem rr_corner_degree_iso {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) {n n' : ℕ} (hn : n = n') (e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ n)
    (hd' : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ n') (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    [∀ x, ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x))) = 0) :
    lerayShriekCorner w j p k q i r hp hq hr h n' e ℓ hd' hS G hG ht =
      eqToIso (by subst hn; rfl) ≪≫ lerayShriekCorner w j p k q i r hp hq hr h n e ℓ hd hS G hG ht ≪≫
        eqToIso (by subst hn; rfl) := by
  subst hn
  ext x
  simp

private theorem rr_right {𝒮 𝒴 : Type*} [Category* 𝒮] [Category* 𝒴] (Rm : 𝒴 ⥤ 𝒮)
    {s0 s0' s1 s2 t : 𝒮} {y0 y1 y2 y3 : 𝒴}
    (eqr : s0 ⟶ s0') (Cmσ : s0' ⟶ s1) (RmσT : s1 ⟶ s2) (σmσ : s2 ⟶ t) (Cr2 : s2 ⟶ Rm.obj y2)
    (κσ : y2 ⟶ y3) (σm : Rm.obj y3 ⟶ t) (Cr1 : s1 ⟶ Rm.obj y1) (RσT : y1 ⟶ y2) (Ca : s0' ⟶ Rm.obj y0)
    (Yc : y0 ⟶ y1)
    (he : σmσ = Cr2 ≫ Rm.map κσ ≫ σm) (hf : RmσT ≫ Cr2 = Cr1 ≫ Rm.map RσT)
    (hg : Cmσ ≫ Cr1 = Ca ≫ Rm.map Yc) :
    eqr ≫ Cmσ ≫ RmσT ≫ σmσ = eqr ≫ Ca ≫ Rm.map (Yc ≫ RσT ≫ κσ) ≫ σm := by
  rw [he, reassoc_of% hf, reassoc_of% hg, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

private theorem rr_varThree_model {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {W X T : Scheme.{0}} (w : T ⟶ Spec (.of K)) (ι : W ⟶ X) [IsOpenImmersion ι]
    {u : X ⟶ T} [Flat u] [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p]
    {uW : W ⟶ T} [Flat uW] [LocallyOfFinitePresentation uW] (huW : ι ≫ u = uW)
    (aW : Model uW)
    (haW : aW = ({ P := a.P, j := ι ≫ a.j, p := a.p, fac := by rw [Category.assoc, a.fac, huW] } : Model uW))
    [IsFinite aW.p]
    [LocallyOfFiniteType (a.p ≫ w)] [LocallyOfFiniteType (aW.p ≫ w)]
    [TopologicalSpace.NoetherianSpace W] [IsLocallyNoetherian T]
    (hq : LocallyProjective K a.p) (hqW : LocallyProjective K aW.p) (hr : LocallyProjective K (𝟙 X))
    (h : aW.j ≫ aW.p = ((ι ≫ 𝟙 X) ≫ a.j) ≫ a.p)
    (hd : ∀ s : T, topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(T, ⊤)))
    (hG : LerayLevelDiagram (CurveTr.Dsh ℓ W ⋙ Sp (SmallEtaleAbelianSheaf W) 0))
    [∀ ν, ((lerayShriekAb ι (𝟙 X)).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj ν)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (ν : ℕ) (m : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ m).obj
      ((lerayShriekAb ι (𝟙 X)).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj ν))) = 0) (ν : ℕ)
    (E : CurveTr.Dsh ℓ W ⋙ RfShriek.higher aW.j aW.p (2 * (0 + 0)) ≅
      CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0) ⋙ RfShriek.higher a.j a.p (2 * 0))
    (hE : E = lerayShriekCorner w aW.j aW.p a.j a.p ι (𝟙 X) hqW hq hr h 0 0 ℓ hd hS (CurveTr.Dsh ℓ W) hG ht)
    (Q : Const W ⋙ RfShriek.higher aW.j aW.p 0 ⟶ Const T)
    (hQ : Q = qfTraceConst aW) :
    E.hom.app ν ≫
        (RfShriek.higher a.j a.p (2 * 0)).map ((openCounitLevels ℓ ι).app ν) ≫
          ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
            (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) =
      Q.app ((CurveTr.Lseq ℓ).obj ν) := by
  subst haW
  exact WeilConjectures.Etale.varThree_degreeZero_restrict_open_etaleChart ℓ w ι a huW hq hr h hd hS hG ht ν E hE Q hQ

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- Restriction of the étale side of (2.9.3) to one copy, over a finitely generated algebra -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {A' : Type} [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A']
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (e : ℕ) (χ : A' →ₐ[K] B)
    (σ : Spec (.of B) ⟶ Spec (.of A')) [IsOpenImmersion σ]
    (hσ : Spec.map (CommRingCat.ofHom χ.toRingHom) = σ)
    (σ' : Spec (.of (MvPolynomial (Fin e) B)) ⟶ Spec (.of (MvPolynomial (Fin e) A'))) [IsOpenImmersion σ']
    (hσ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) χ.toRingHom)) = σ')
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) A')))]
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) B)))]
    (u : Spec (.of A') ⟶ Spec (.of A)) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    {f : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of A)}
    (hf' : Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    (uσ : Spec (.of B) ⟶ Spec (.of A)) [Flat uσ] [LocallyOfFinitePresentation uσ] [LocallyQuasiFinite uσ]
    (huσ : σ ≫ u = uσ)
    (mσ : Model uσ)
    (hmσ : mσ = ({ P := m.P, j := σ ≫ m.j, p := m.p, fac := by rw [Category.assoc, m.fac, huσ] } : Model uσ))
    [IsFinite mσ.p] (hmσ' : LocallyProjective K mσ.p)
    (C'σ : Model (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin e) B)))))
    (hC'σ : LocallyProjective K C'σ.p) {vσ : C'σ.P ⟶ C'.P}
    (hJσ : IsPullback σ' C'σ.j C'.j vσ) (hPσ : IsPullback vσ C'σ.p C'.p σ)
    {fσ : Spec (.of (MvPolynomial (Fin e) B)) ⟶ Spec (.of A)} (hfσ : σ' ≫ f = fσ)
    (hfσ' : Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin e) B))) ≫ uσ = fσ)
    (cσ : Model fσ)
    (hcσ : cσ = ({ P := c.P, j := σ' ≫ c.j, p := c.p, fac := by rw [Category.assoc, c.fac, hfσ] } : Model fσ))
    (hcσ' : LocallyProjective K cσ.p)
    [IsLocallyNoetherian (Spec (.of A))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    (hι : LocallyProjective K (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))))
    (hdc : ∀ s : Spec (.of A), topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {s}) ≤ (e + 0 : ℕ))
    (h₁ : cσ.j ≫ cσ.p = ((σ' ≫ 𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) ≫ c.j) ≫ c.p)
    [∀ x, ((lerayShriekAb σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A'))))).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ν : ℕ)
    (E : CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ higher cσ (2 * e) ≅
      CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙
        RfShriek.higher σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) 0 ⋙ RfShriek.higher c.j c.p (2 * e))
    (hE : E = (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      cσ.j cσ.p c.j c.p σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) hcσ' hc hι h₁ (e + 0) 0 ℓ hdc hS
      (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))))
      (constantLevelComplex_isLevel ℓ (Spec (.of (MvPolynomial (Fin e) B))))
      (fun x b => constantLevelShriek_isPrimary ℓ σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) x b))) :
    E.hom.app ν ≫ (RfShriek.higher c.j c.p (2 * e)).map ((openCounitLevels ℓ σ').app ν) ≫
        (etaleChartAt ℓ hℓ A A' e u m hm C' hC' hf' c hc).app ν =
      (etaleChartAt ℓ hℓ A B e uσ mσ hmσ' C'σ hC'σ hfσ' cσ hcσ').app ν := by

  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  haveI : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing K A'
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  haveI : IsLocallyNoetherian (Spec (.of A')) := inferInstance
  haveI : IsLocallyNoetherian (Spec (.of B)) := inferInstance
  haveI : TopologicalSpace.NoetherianSpace (Spec (.of B)) := inferInstance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A'))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hA' : IsUnit (ℓ : Γ(Spec (.of A'), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K A'))) ℓ hℓ
  have hKu : IsUnit (ℓ : Γ(Spec (.of B), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K B))) ℓ hℓ
  have hσ1 : LocallyProjective K (𝟙 (Spec (.of A'))) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K
      (Spec.map (CommRingCat.ofHom (algebraMap K A'))) (𝟙 _)
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin e) B)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hK1 : LocallyProjective K (𝟙 (Spec (.of (MvPolynomial (Fin e) B)))) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K
      (Spec.map (CommRingCat.ofHom (algebraMap B (MvPolynomial (Fin e) B))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K B))) (𝟙 _)
  have hV1 : LocallyProjective K (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) := hι

  haveI : SmoothOfRelativeDimension e (C'.j ≫ C'.p) := C'.fac.symm ▸ relativePolynomial_smooth A' e
  haveI : SmoothOfRelativeDimension e (C'σ.j ≫ C'σ.p) := C'σ.fac.symm ▸ relativePolynomial_smooth B e
  have hdC (y : Spec (.of A')) : topologicalKrullDim ↥((C'.j ≫ C'.p).base ⁻¹' {y}) ≤ e :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (C'.j ≫ C'.p) e y
  have hdCσ (y : Spec (.of B)) : topologicalKrullDim ↥((C'σ.j ≫ C'σ.p).base ⁻¹' {y}) ≤ e :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (C'σ.j ≫ C'σ.p) e y
  have hdm (s : Spec (.of A)) : topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {s}) ≤ (0 : ℕ) := by
    have hfin : LocallyQuasiFinite (m.j ≫ m.p) := m.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u)
    have hdis := (m.j ≫ m.p).isDiscrete_preimage_singleton s
    have : DiscreteTopology ↥((m.j ≫ m.p).base ⁻¹' {s}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdmσ (s : Spec (.of A)) : topologicalKrullDim ↥((mσ.j ≫ mσ.p).base ⁻¹' {s}) ≤ (0 : ℕ) := by
    have hfin : LocallyQuasiFinite (mσ.j ≫ mσ.p) := mσ.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite uσ)
    have hdis := (mσ.j ≫ mσ.p).isDiscrete_preimage_singleton s
    have : DiscreteTopology ↥((mσ.j ≫ mσ.p).base ⁻¹' {s}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have he₂ (s : Spec (.of A')) : topologicalKrullDim ↥((σ ≫ 𝟙 (Spec (.of A'))).base ⁻¹' {s}) ≤ (0 : ℕ) := by
    have hdis := (σ ≫ 𝟙 (Spec (.of A'))).isDiscrete_preimage_singleton s
    have : DiscreteTopology ↥((σ ≫ 𝟙 (Spec (.of A'))).base ⁻¹' {s}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdc0 (s : Spec (.of A)) : topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {s}) ≤ (0 + e : ℕ) := by
    rw [Nat.zero_add]; exact hdc s

  have hfacX : c.j ≫ c.p = ((C'.j ≫ C'.p) ≫ m.j) ≫ m.p := by
    rw [c.fac, C'.fac, Category.assoc, m.fac, hf']
  have hfacσ : cσ.j ≫ cσ.p = ((C'σ.j ≫ C'σ.p) ≫ mσ.j) ≫ mσ.p := by
    rw [cσ.fac, C'σ.fac, Category.assoc, mσ.fac, hfσ']
  have h₂σ : mσ.j ≫ mσ.p = ((σ ≫ 𝟙 (Spec (.of A'))) ≫ m.j) ≫ m.p := by
    rw [mσ.fac, Category.comp_id, Category.assoc, m.fac, huσ]
  have hV : (σ' ≫ C'.j) ≫ C'.p = ((σ' ≫ 𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) ≫ C'.j) ≫ C'.p := by
    rw [Category.comp_id]
  have h₃ : cσ.j ≫ cσ.p = (((σ' ≫ C'.j) ≫ C'.p) ≫ m.j) ≫ m.p := by
    rw [h₁, Category.comp_id, Category.assoc, hfacX]
    simp only [Category.assoc]
  have h₄ : (σ' ≫ C'.j) ≫ C'.p = ((C'σ.j ≫ C'σ.p) ≫ σ) ≫ 𝟙 (Spec (.of A')) := by
    rw [Category.comp_id, hJσ.w]
    simp only [Category.assoc]
    rw [hPσ.w]

  haveI iC'V : ∀ x, ((lerayShriekAb C'.j C'.p).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_total ℓ (Spec.map (CommRingCat.ofHom (algebraMap K A'))) (𝟙 _) (𝟙 _) C'.j C'.p C'.j C'.p hV1 hC' hC'
      (by simp) e hdC hA' x
  haveI iC'σ : ∀ x, ((lerayShriekAb C'σ.j C'σ.p).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_total ℓ (Spec.map (CommRingCat.ofHom (algebraMap K B))) (𝟙 _) (𝟙 _)
      C'σ.j C'σ.p C'σ.j C'σ.p hK1 hC'σ hC'σ (by simp) e hdCσ hKu x
  haveI iC'2 : ∀ x, ((lerayShriekAb C'.j C'.p).obj
      (((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ RfShriek.higher σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) (2 * 0)) ⋙ Sp _ 0).obj x)).IsLE
        ((2 * e : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_second ℓ σ' (𝟙 _) C'.j C'.p hC' e hdC hA' x
  haveI iaσ : ∀ x, ((lerayShriekAb (σ' ≫ C'.j) C'.p).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_total ℓ (Spec.map (CommRingCat.ofHom (algebraMap K A'))) σ' (𝟙 _) C'.j C'.p (σ' ≫ C'.j) C'.p hV1 hC' hC' hV e hdC hA' x
  haveI iC'c : ∀ x, ((lerayShriekAb C'.j C'.p).obj ((lerayShriekAb σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A'))))).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ Sp _ 0).obj x))).IsLE ((2 * e : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_composite ℓ σ' (𝟙 _) C'.j C'.p hC' e hdC hA' x
  haveI iσK : ∀ x, ((lerayShriekAb σ (𝟙 (Spec (.of A')))).obj
      ((CurveTr.Dsh ℓ (Spec (.of B)) ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ σ (𝟙 _) x
  have hG'T : LerayLevelDiagram ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ RfShriek.higher C'σ.j C'σ.p (2 * e)) ⋙
      Sp (SmallEtaleAbelianSheaf (Spec (.of B))) 0) := by
    have h₀ := lerayLevelDiagram_comp_homology_single _
      (lerayLevelDiagram_comp_shriek C'σ.j C'σ.p _ (constantLevelComplex_isLevel ℓ (Spec (.of (MvPolynomial (Fin e) B))))) ((2 * e : ℕ) : ℤ)
    exact lerayLevelDiagram_of_iso
      (Functor.isoWhiskerRight (Functor.isoWhiskerLeft (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))))
        (shriekHigherNatIso C'σ.j C'σ.p (2 * e))) (Sp (SmallEtaleAbelianSheaf (Spec (.of B))) 0)) h₀
  haveI iσT : ∀ x, ((lerayShriekAb σ (𝟙 (Spec (.of A')))).obj
      (((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ RfShriek.higher C'σ.j C'σ.p (2 * e)) ⋙ Sp _ 0).obj x)).IsLE
        ((2 * 0 : ℕ) : ℤ) :=
    fun x => DerivedCategory.Plus.TStructure.t.isLE_of_iso
      (WeilConjectures.PoincareDuality.TraceFK.finiteShriekSingleIso σ (𝟙 _) _).symm 0
  have htT : ∀ (x : ℕ) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb σ (𝟙 (Spec (.of A')))).obj
      (((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ RfShriek.higher C'σ.j C'σ.p (2 * e)) ⋙ Sp _ 0).obj x))) = 0 := by
    intro x a
    obtain ⟨N, hN⟩ := constantLevelShriek_isPrimary ℓ C'σ.j C'σ.p x ((2 * e : ℕ) : ℤ)
    have hF : (ℓ ^ N) • 𝟙 ((RfShriek.higher C'σ.j C'σ.p (2 * e)).obj ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))).obj x)) = 0 :=
      rr_tors_iso ((shriekHigherNatIso C'σ.j C'σ.p (2 * e)).app _).symm hN
    exact ⟨N, rr_tors_iso ((Hp _ a).mapIso
        (WeilConjectures.PoincareDuality.TraceFK.finiteShriekSingleIso σ (𝟙 _) _))
      (rr_tors_map (shriek σ ⋙ smallEtalePushforward (𝟙 _) ⋙ Sp _ 0 ⋙ Hp _ a) hF)⟩

  have hF0 : CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ higher cσ (2 * e) =
      CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ RfShriek.higher cσ.j cσ.p (2 * (0 + e + 0)) := by
    rw [Nat.zero_add]; try rfl
  have hG0 : CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ RfShriek.higher σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) (2 * 0) ⋙ RfShriek.higher c.j c.p (2 * (0 + e)) =
      CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ RfShriek.higher σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) 0 ⋙ RfShriek.higher c.j c.p (2 * e) := by
    rw [Nat.zero_add]; try rfl
  have hEread := rr_app_of_iso E
    (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A))) cσ.j cσ.p c.j c.p σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) hcσ' hc hι h₁ (0 + e) 0 ℓ hdc0 hS
      (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))) (constantLevelComplex_isLevel ℓ _)
      (fun x b => constantLevelShriek_isPrimary ℓ σ' (𝟙 _) x b)) hF0 hG0
    (by
      rw [hE]
      exact rr_corner_degree_iso (Spec.map (CommRingCat.ofHom (algebraMap K A))) cσ.j cσ.p c.j c.p σ' (𝟙 _) hcσ' hc hι h₁ (n := 0 + e) (n' := e + 0)
        (by omega) 0 ℓ hdc0 hdc hS (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))) (constantLevelComplex_isLevel ℓ _)
        (fun x b => constantLevelShriek_isPrimary ℓ σ' (𝟙 _) x b)) ν

  have hκread := rr_map_read (F := RfShriek.higher c.j c.p (2 * e)) (F' := RfShriek.higher c.j c.p (2 * (0 + e)))
    (by rw [Nat.zero_add]) (a' := (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ RfShriek.higher σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) (2 * 0)).obj ν) rfl
    ((openCounitLevels ℓ σ').app ν) ((openCounitLevels ℓ σ').app ν) (by simp)

  have hc' := lerayShriekCorner_crossNat (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p m.j m.p C'.j C'.p hc hm hC' hfacX 0 e ℓ hdm hS
    (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ RfShriek.higher σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) (2 * 0)) (finiteFirst_levelDiagram ℓ σ' (𝟙 _))
    (fun x b => finiteFirst_torsion_second ℓ (Spec.map (CommRingCat.ofHom (algebraMap K A'))) σ' (𝟙 _) C'.j C'.p (σ' ≫ C'.j) C'.p hι hC' hC' hV x b)
    (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A')))) (constantLevelComplex_isLevel ℓ _)
    (fun x b => constantLevelShriek_isPrimary ℓ C'.j C'.p x b) (x₁ := ν) (x₂ := ν) ((openCounitLevels ℓ σ').app ν)

  have hd := rr_assoc_app (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))) (RfShriek.higher σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) (2 * 0))
    (RfShriek.higher c.j c.p (2 * (0 + e))) (RfShriek.higher C'.j C'.p (2 * e)) (RfShriek.higher m.j m.p (2 * 0))
    (RfShriek.higher cσ.j cσ.p (2 * (0 + e))) (RfShriek.higher (σ' ≫ C'.j) C'.p (2 * e)) _ _ _ _
    (lerayShriekCorner_assoc (Spec.map (CommRingCat.ofHom (algebraMap K A))) cσ.j cσ.p σ' (𝟙 _) c.j c.p C'.j C'.p m.j m.p (σ' ≫ C'.j) C'.p
      hcσ' hι hc hC' hm hC' h₁ hfacX h₃ hV 0 e ℓ hdc0 hdm hdC hS hA' (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))))
      (constantLevelComplex_isLevel ℓ _) (finiteFirst_levelDiagram ℓ σ' (𝟙 _))
      (fun x b => constantLevelShriek_isPrimary ℓ σ' (𝟙 _) x b)
      (fun x b => finiteFirst_torsion_second ℓ (Spec.map (CommRingCat.ofHom (algebraMap K A'))) σ' (𝟙 _) C'.j C'.p (σ' ≫ C'.j) C'.p hι hC' hC' hV x b)
      (fun x b => constantLevelShriek_isPrimary ℓ (σ' ≫ C'.j) C'.p x b)
      (fun x b => finiteFirst_torsion_composite ℓ (Spec.map (CommRingCat.ofHom (algebraMap K A'))) σ' (𝟙 _) C'.j C'.p (σ' ≫ C'.j) C'.p hι hC' hC' hV x b))
    ν

  have he := rr_varThree_model ℓ (Spec.map (CommRingCat.ofHom (algebraMap K A))) σ m huσ mσ hmσ hm hmσ' hσ1 h₂σ hdm hS
    (constantLevelComplex_isLevel ℓ _) (fun x b => constantLevelShriek_isPrimary ℓ σ (𝟙 _) x b) ν _ rfl _ rfl

  have hf := lerayShriekCorner_crossNat (Spec.map (CommRingCat.ofHom (algebraMap K A))) mσ.j mσ.p m.j m.p σ (𝟙 _) hmσ' hm hσ1 h₂σ 0 0 ℓ hdm hS
    (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))) ⋙ RfShriek.higher C'σ.j C'σ.p (2 * e)) hG'T htT
    (CurveTr.Dsh ℓ (Spec (.of B))) (constantLevelComplex_isLevel ℓ _)
    (fun x b => constantLevelShriek_isPrimary ℓ σ (𝟙 _) x b) (x₁ := ν) (x₂ := ν)
    ((relativeAffineSpaceTop ℓ hℓ B e C'σ hC'σ).hom.app ν)

  have hg := rr_assoc_app (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))) (RfShriek.higher C'σ.j C'σ.p (2 * e))
    (RfShriek.higher mσ.j mσ.p (2 * 0)) (RfShriek.higher σ (𝟙 (Spec (.of A'))) (2 * 0))
    (RfShriek.higher m.j m.p (2 * 0)) (RfShriek.higher cσ.j cσ.p (2 * (0 + e)))
    (RfShriek.higher (σ' ≫ C'.j) C'.p (2 * e)) _ _ _ _
    (lerayShriekCorner_assoc_firstTop (Spec.map (CommRingCat.ofHom (algebraMap K A))) cσ.j cσ.p C'σ.j C'σ.p mσ.j mσ.p σ (𝟙 _) m.j m.p (σ' ≫ C'.j) C'.p
      hcσ' hC'σ hmσ' hσ1 hm hC' hfacσ h₂σ h₃ h₄ 0 e ℓ hdmσ hdm he₂ hS hA' (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B))))
      (constantLevelComplex_isLevel ℓ _) hG'T
      (fun x b => constantLevelShriek_isPrimary ℓ C'σ.j C'σ.p x b) htT
      (fun x b => constantLevelShriek_isPrimary ℓ (σ' ≫ C'.j) C'.p x b))
    ν

  have hJ' : IsPullback (𝟙 _) C'σ.j (σ' ≫ C'.j) vσ := by
    have := (IsKernelPair.id_of_mono σ').paste_vert hJσ
    rwa [Category.id_comp] at this
  have hdC0 (y : Spec (.of A')) : topologicalKrullDim ↥((C'.j ≫ C'.p).base ⁻¹' {y}) ≤ (e + 0 : ℕ) := hdC y
  have hX := affineSpaceTop_openSection_eq ℓ hℓ e χ σ hσ σ' hσ' (m.j ≫ m.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) hA' C' hC' C'σ hC'σ
    hJσ hPσ hJ' hι hdC0 hV hσ1 h₄ he₂ ν
    (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A'))) (σ' ≫ C'.j) C'.p C'.j C'.p σ' (𝟙 _) hC' hC' hι hV e 0 ℓ hdC hA'
      (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))) (constantLevelComplex_isLevel ℓ _)
      (fun x b => constantLevelShriek_isPrimary ℓ σ' (𝟙 _) x b)) rfl
  have hInn := rr_corner_base (m.j ≫ m.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) (Spec.map (CommRingCat.ofHom (algebraMap K A'))) (σ' ≫ C'.j) C'.p C'.j C'.p σ' (𝟙 _) hC' hC' hι hV e 0 ℓ
    hdC hA' (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) B)))) (constantLevelComplex_isLevel ℓ _)
    (fun x b => constantLevelShriek_isPrimary ℓ σ' (𝟙 _) x b)

  rw [hEread, hκread, WeilConjectures.Etale.etaleChartAt_level_read_of_finiteType ℓ hℓ A A' e u m hm C' hC' hf' c hc hfacX hdm hdC hA' hS ν,
    WeilConjectures.Etale.etaleChartAt_level_read_of_finiteType ℓ hℓ A B e uσ mσ hmσ' C'σ hC'σ hfσ' cσ hcσ' hfacσ hdmσ hdCσ hKu hS ν]
  refine (rr_left (RfShriek.higher m.j m.p (2 * 0)) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (rr_eq_pair _ _) (rr_eq_pair _ _) hc' hd).trans ?_
  refine Eq.trans ?_ (rr_right (RfShriek.higher m.j m.p (2 * 0)) _ _ _ _ _ _ _ _ _ _ _ he.symm hf hg).symm
  rw [hInn, hX]

end WeilConjectures.Etale
end

end
