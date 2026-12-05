-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.exists_kill_hc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:27:50.609681+00:00
-- url     : https://prove2.me/submissions/c2360b7b-2ff5-41cf-8b9c-512d453c22f4

import Mathlib
import Definitions.hex_39.hex_3c.Def_WeilConjectures_PoincareDuality_FundCurve
import Theorems.hex_91.hex_f5.Thm_WeilConjectures_CurveTrace_finite_Hc
import Theorems.hex_25.hex_ef.Thm_WeilConjectures_PoincareDuality_curve_hasTraceDuality_prime
import Theorems.hex_05.hex_d8.Thm_WeilConjectures_PoincareDuality_exists_compactified_nbhd
import Theorems.hex_3b.hex_95.Thm_WeilConjectures_PoincareDuality_exists_factor_qlzl
import Theorems.hex_19.hex_47.Thm_WeilConjectures_PoincareDuality_exists_kill_ext_finset
import Theorems.hex_8d.hex_1f.Thm_WeilConjectures_PoincareDuality_hcMap_transport
import Theorems.hex_6f.hex_c3.Thm_WeilConjectures_PoincareDuality_shriekGen_torsion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.exists_kill_hc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] WeilConjectures.PoincareDuality.finite_Lam

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

lemma shriekGenMap_eq (W : Scheme.{0}) (h : W ⟶ V) [Etale h] :
    shriekGenMap ℓ j h ν = (shriekGenIso ℓ (h ≫ j) ν).hom ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv := rfl

end Sigma

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Hc

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

lemma hcMap_comp {F G H : SmallEtaleAbelianSheaf (openCompl i).toScheme} (f : F ⟶ G) (g : G ⟶ H)
    (r : ℕ) : hcMap i (f ≫ g) r = (hcMap i g r).comp (hcMap i f r) := by
  ext x
  show x.comp (Ext.mk₀ ((shriek (jCompl i)).map (f ≫ g))) (add_zero r) =
    (x.comp (Ext.mk₀ ((shriek (jCompl i)).map f)) (add_zero r)).comp
      (Ext.mk₀ ((shriek (jCompl i)).map g)) (add_zero r)
  rw [CategoryTheory.Functor.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]

end Hc

section Dual

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i] (d : ℕ)
  (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
    →+ QlZl ℓ)

end Dual

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

theorem ext_nsmul_eq_zero {C : Type*} [Category C] [Abelian C] [HasExt C] {A B : C} {n : ℕ}
    (x : Ext A B n) (N : ℕ) (hB : N • 𝟙 B = 0) : N • x = 0 := by
  have key : ∀ m : ℕ, x.comp (Ext.mk₀ (m • 𝟙 B)) (add_zero n) = m • x := by
    intro m
    induction m with
    | zero => rw [zero_nsmul, Ext.mk₀_zero, Ext.comp_zero, zero_nsmul]
    | succ m ih => rw [succ_nsmul, Ext.mk₀_add, Ext.comp_add, ih, Ext.comp_mk₀_id, succ_nsmul]
  rw [← key N, hB, Ext.mk₀_zero, Ext.comp_zero]

theorem finite_H_of_iso {X : Scheme.{0}} {A B : SmallEtaleAbelianSheaf X} (E : A ≅ B) (r : ℕ)
    [Finite (B.H r)] : Finite (A.H r) := by
  refine Finite.of_injective (fun x ↦ x.comp (Ext.mk₀ E.hom) (add_zero r)) fun x y hxy ↦ ?_
  have := congrArg (fun z ↦ z.comp (Ext.mk₀ E.inv) (add_zero r)) hxy
  simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
    Ext.comp_mk₀_id] using this

theorem finite_hc_shriekGen_iso {V₁ C D : Scheme.{0}} (d : C ⟶ Spec (.of K)) [IsIntegral C]
    [IsProper d] [SmoothOfRelativeDimension 1 d] (iD : D ⟶ C) [IsClosedImmersion iD]
    [IsFinite (iD ≫ d)] (hℓ : (ℓ : K) ≠ 0) (e : V₁ ⟶ (openCompl iD).toScheme) [IsIso e] (ν r : ℕ) :
    Finite (SmallEtaleCohomology C ((shriek (jCompl iD)).obj (shriekGen ℓ e ν)) r) := by
  have hp : ℓ.Prime := Fact.out
  haveI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hn : ((ℓ ^ (ν + 1) : ℕ) : K) ≠ 0 := by
    push_cast
    exact pow_ne_zero _ hℓ
  haveI := CurveTrace.finite_Hc d iD (ℓ ^ (ν + 1)) hn r
  exact finite_H_of_iso ((shriek (jCompl iD)).mapIso (shriekGenConstIso ℓ e ν ≪≫
    (constIso (jCompl iD) _).symm ≪≫ ((restrIsoPullback (jCompl iD)).app _).symm)) r

theorem isFiniteLocallyConstant_shriekGen_of_isIso {U V : Scheme.{0}} (e : V ⟶ U) [IsIso e]
    (ν : ℕ) : IsFiniteLocallyConstant (shriekGen ℓ e ν) := by
  have hp : ℓ.Prime := Fact.out
  haveI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact (isFiniteLocallyConstant_iso (shriekGenConstIso ℓ e ν)).mpr
    (isFiniteLocallyConstant_constant U _)

theorem finite_qlzl_torsion (N : ℕ) : Finite {z : QlZl ℓ // (ℓ ^ N) • z = 0} := by
  have hp : ℓ.Prime := Fact.out
  haveI : NeZero (ℓ ^ (N + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h : ∀ z : {z : QlZl ℓ // (ℓ ^ N) • z = 0}, ∃ b, Padic.phi ℓ N b = z.1 := fun z ↦
    Padic.exists_phi ℓ N z.1 (by rw [pow_succ', ← smul_smul, z.2, smul_zero])
  refine Finite.of_injective (fun z ↦ PadicInt.toZModPow (N + 1) (h z).choose) fun z z' hzz ↦ ?_
  apply Subtype.ext
  rw [← (h z).choose_spec, ← (h z').choose_spec]
  exact (Padic.phi_eq_iff ℓ N _ _).2 hzz

theorem finite_ext_of_traceDuality
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * 1)
      →+ QlZl ℓ)
    {G : SmallEtaleAbelianSheaf (openCompl i).toScheme} (hTD : TraceDuality ℓ i 1 Tr G)
    (r s : ℕ) (hrs : r + s = 2 * 1)
    [Finite (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj G) r)] (N : ℕ)
    (hG : (ℓ ^ N) • 𝟙 G = 0) : Finite (Ext G (qSh ℓ (openCompl i).toScheme) s) := by
  have htor : ∀ x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj G) r, (ℓ ^ N) • x = 0 :=
    fun x ↦ ext_nsmul_eq_zero x _ (TorsionKilling.nsmul_id_map (shriek (jCompl i)) hG)
  haveI := finite_qlzl_torsion ℓ N
  let res : (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj G) r →+ QlZl ℓ) →
      (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj G) r → {z : QlZl ℓ // (ℓ ^ N) • z = 0}) :=
    fun φ x ↦ ⟨φ x, by rw [← map_nsmul, htor, map_zero]⟩
  have hres : Function.Injective res := fun φ ψ h ↦
    AddMonoidHom.ext fun x ↦ congrArg Subtype.val (congrFun h x)
  haveI : Finite (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj G) r →+ QlZl ℓ) :=
    Finite.of_injective res hres
  exact Finite.of_injective _ (hTD r s hrs).1

theorem exists_qlzl_ne_zero {A : Type*} [AddCommGroup A] (x : A) (N : ℕ) (hx : (ℓ ^ N) • x = 0)
    (hne : x ≠ 0) : ∃ φ : A →+ QlZl ℓ, φ x ≠ 0 := by
  have hp : ℓ.Prime := Fact.out
  obtain ⟨k, hk, hord⟩ := (Nat.dvd_prime_pow hp).1 (addOrderOf_dvd_of_nsmul_eq_zero hx)
  have hk1 : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    rw [this, pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hord
    exact hne hord
  let c : QlZl ℓ := Padic.phi ℓ (k - 1) 1
  have hkk : k - 1 + 1 = k := by omega
  have hc : c ≠ 0 := by
    show ¬ Padic.phi ℓ (k - 1) 1 = 0
    rw [Padic.phi_eq_zero_iff, map_one]
    haveI : Fact (1 < ℓ ^ (k - 1 + 1)) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
    exact one_ne_zero
  have hcN : (ℓ ^ k) • c = 0 := by
    show (ℓ ^ k) • Padic.phi ℓ (k - 1) 1 = 0
    rw [← map_nsmul, Padic.phi_eq_zero_iff, nsmul_eq_mul, mul_one, map_natCast,
      ZMod.natCast_eq_zero_iff, hkk]
  obtain ⟨ψ, hψ⟩ := exists_factor_qlzl ℓ (zmultiplesHom A x) (zmultiplesHom (QlZl ℓ) c)
    fun n hn ↦ by
      simp only [zmultiplesHom_apply] at hn ⊢
      obtain ⟨m, rfl⟩ : ((ℓ ^ k : ℕ) : ℤ) ∣ n := by
        rw [← hord]
        exact addOrderOf_dvd_iff_zsmul_eq_zero.2 hn
      rw [mul_comm, ← smul_smul, natCast_zsmul, hcN, smul_zero]
  refine ⟨ψ, ?_⟩
  have := hψ 1
  simp only [zmultiplesHom_apply, one_zsmul] at this
  rw [this]
  exact hc

theorem hcMap_eq_zero_of_ext_comp_eq_zero
    (Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * 1)
      →+ QlZl ℓ)
    {F G : SmallEtaleAbelianSheaf (openCompl i).toScheme} (p : F ⟶ G)
    (hTD : TraceDuality ℓ i 1 Tr G) (N : ℕ) (hG : (ℓ ^ N) • 𝟙 G = 0) (r s : ℕ)
    (hrs : r + s = 2 * 1)
    (hp : ∀ y : Ext G (qSh ℓ (openCompl i).toScheme) s, (Ext.mk₀ p).comp y (zero_add s) = 0) :
    hcMap i p r = 0 := by

  have hnat : ∀ (x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r)
      (y : Ext G (qSh ℓ (openCompl i).toScheme) s),
      cupHc ℓ i G r s (2 * 1) hrs (hcMap i p r x) y = 0 := by
    intro x y
    have e : cupHc ℓ i G r s (2 * 1) hrs (hcMap i p r x) y =
        cupHc ℓ i F r s (2 * 1) hrs x ((Ext.mk₀ p).comp y (zero_add s)) := by
      change (x.comp (Ext.mk₀ ((shriek (jCompl i)).map p)) (add_zero r)).comp
          ((shriek (jCompl i)).mapExtAddHom G _ s y) hrs =
        x.comp ((shriek (jCompl i)).mapExtAddHom F _ s ((Ext.mk₀ p).comp y (zero_add s))) hrs
      rw [Functor.mapExtAddHom_apply, Functor.mapExtAddHom_apply, Ext.mapExactFunctor_comp,
        Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero]
    rw [e, hp y, map_zero]
  ext x
  rw [AddMonoidHom.zero_apply]
  by_contra hne
  have htors : (ℓ ^ N) • hcMap i p r x = 0 :=
    ext_nsmul_eq_zero _ _ (TorsionKilling.nsmul_id_map (shriek (jCompl i)) hG)
  obtain ⟨φ, hφ⟩ := exists_qlzl_ne_zero ℓ _ N htors hne
  obtain ⟨y, hy⟩ := (hTD r s hrs).2 φ
  apply hφ
  rw [← hy]
  change Tr ((cupHc ℓ i G r s (2 * 1) hrs).flip y (hcMap i p r x)) = 0
  rw [AddMonoidHom.flip_apply, hnat, map_zero]

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}} (j : V ⟶ U) [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁] (h₂ : W ⟶ V₁) [AlgebraicGeometry.Etale h₂] (ν : ℕ)

theorem shriekGenMap_comp_eq :
    shriekGenMap ℓ j (h₂ ≫ h₁) ν =
      reassocMap ℓ j h₁ h₂ ν ≫ shriekGenMap ℓ (h₁ ≫ j) h₂ ν ≫ shriekGenMap ℓ j h₁ ν := by
  have key : genHomOf (ℓ ^ (ν + 1)) (reassocObjHom j h₁ h₂) ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom (h₁ ≫ j) h₂) ≫
        genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h₁) =
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (h₂ ≫ h₁)) := by
    rw [genHomOf_comp, genHomOf_comp]
    congr 1
  rw [reassocMap, shriekGenMap_eq, shriekGenMap_eq, shriekGenMap_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% key]

theorem ext_shriekGenMap_comp_eq_zero {s : ℕ} (y : Ext (shriekGen ℓ j ν) (qSh ℓ U) s)
    (H : (Ext.mk₀ (shriekGenMap ℓ (h₁ ≫ j) h₂ ν)).comp
      ((Ext.mk₀ (shriekGenMap ℓ j h₁ ν)).comp y (zero_add s)) (zero_add s) = 0) :
    (Ext.mk₀ (shriekGenMap ℓ j (h₂ ≫ h₁) ν)).comp y (zero_add s) = 0 := by
  rw [shriekGenMap_comp_eq, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, H, Ext.comp_zero]

end Functoriality

theorem hcMap_shriekGenMap_comp {V V₀ W : Scheme.{0}} (j : V ⟶ (openCompl i).toScheme)
    [AlgebraicGeometry.Etale j] (h₀ : V₀ ⟶ V) [AlgebraicGeometry.Etale h₀] (h : W ⟶ V₀)
    [AlgebraicGeometry.Etale h] (ν r : ℕ) (H : hcMap i (shriekGenMap ℓ (h₀ ≫ j) h ν) r = 0) :
    hcMap i (shriekGenMap ℓ j (h ≫ h₀) ν) r = 0 := by
  rw [shriekGenMap_comp_eq, hcMap_comp, hcMap_comp, H, AddMonoidHom.comp_zero,
    AddMonoidHom.zero_comp]

include g in

/-- The fundamental lemma for curves in degrees 0 and 1 -/
theorem _root_.solution [SmoothOfRelativeDimension 1 (jCompl i ≫ g)] (hℓ : (ℓ : K) ≠ 0)
    {V : Scheme.{0}} (j : V ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale j] (ν : ℕ) (v : V) :
    ∃ (W : Scheme.{0}) (h : W ⟶ V) (_ : AlgebraicGeometry.Etale h), IsAffine W ∧
      v ∈ Set.range h ∧ ∀ q < 2, hcMap i (shriekGenMap ℓ j h ν) q = 0 := by
  classical
  obtain ⟨V₁, h₁, hh₁, C, d, hC, hd, hsd, D, iD, hiD, hDf, e, he, f, hf, hV₁, hv₁, heq⟩ :=
    exists_compactified_nbhd g i j v
  haveI := hh₁; haveI := hC; haveI := hd; haveI := hsd; haveI := hiD; haveI := hDf; haveI := he
  haveI := hf; haveI := hV₁
  haveI : IsLocallyNoetherian (openCompl iD).toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (jCompl iD ≫ d)

  obtain ⟨Tr, hTr⟩ := WeilConjectures.PoincareDuality.curve_hasTraceDuality_prime ℓ d iD hℓ
  have hGl : IsFiniteLocallyConstant (shriekGen ℓ e ν) :=
    isFiniteLocallyConstant_shriekGen_of_isIso ℓ e ν
  have hGt : (ℓ ^ (ν + 1)) • 𝟙 (shriekGen ℓ e ν) = 0 := shriekGen_torsion ℓ e ν
  have hTD := hTr _ hGl ⟨ν + 1, hGt⟩
  have hfin : ∀ r s, r + s = 2 * 1 → Finite (Ext (shriekGen ℓ e ν) (qSh ℓ (openCompl iD).toScheme) s) :=
    fun r s hrs ↦ by
      haveI := finite_hc_shriekGen_iso ℓ d iD hℓ e ν r
      exact finite_ext_of_traceDuality ℓ iD Tr hTD r s hrs (ν + 1) hGt
  haveI := hfin 1 1 rfl
  haveI := hfin 0 2 rfl
  haveI := Fintype.ofFinite (Ext (shriekGen ℓ e ν) (qSh ℓ (openCompl iD).toScheme) 1)
  haveI := Fintype.ofFinite (Ext (shriekGen ℓ e ν) (qSh ℓ (openCompl iD).toScheme) 2)
  obtain ⟨v₁, rfl⟩ := hv₁

  obtain ⟨W₁, k₁, hk₁, hW₁, ⟨w₁, hw₁⟩, hkill₁⟩ :=
    exists_kill_ext_finset ℓ 0 ν e v₁ (Finset.univ : Finset (Ext _ _ 1))
  haveI := hk₁; haveI := hW₁
  obtain ⟨W, k₂, hk₂, hW, ⟨w, hw⟩, hkill₂⟩ := exists_kill_ext_finset ℓ 1 ν (k₁ ≫ e) w₁
    ((Finset.univ : Finset (Ext _ _ 2)).image
      fun y ↦ (Ext.mk₀ (shriekGenMap ℓ e k₁ ν)).comp y (zero_add (1 + 1)))
  haveI := hk₂
  have hp : ∀ s, 1 ≤ s → s ≤ 2 → ∀ y : Ext (shriekGen ℓ e ν) (qSh ℓ (openCompl iD).toScheme) s,
      (Ext.mk₀ (shriekGenMap ℓ e (k₂ ≫ k₁) ν)).comp y (zero_add s) = 0 := by
    intro s hs1 hs2 y
    refine ext_shriekGenMap_comp_eq_zero ℓ e k₁ k₂ ν y ?_
    rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl
    · rw [hkill₁ y (Finset.mem_univ _), Ext.comp_zero]
    · exact hkill₂ _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  refine ⟨W, (k₂ ≫ k₁) ≫ h₁, inferInstance, hW, ⟨w, ?_⟩, fun q hq ↦ ?_⟩
  · simp only [Scheme.Hom.comp_apply, hw, hw₁]
  · have h1 := hcMap_eq_zero_of_ext_comp_eq_zero ℓ iD Tr (shriekGenMap ℓ e (k₂ ≫ k₁) ν) hTD (ν + 1)
      hGt q (2 - q) (by omega) (hp (2 - q) (by omega) (by omega))
    have h2 := hcMap_transport ℓ i j h₁ iD e f heq (k₂ ≫ k₁) ν q h1
    exact hcMap_shriekGenMap_comp ℓ i j h₁ (k₂ ≫ k₁) ν q h2

end FundCurve

end WeilConjectures.PoincareDuality
end

end
