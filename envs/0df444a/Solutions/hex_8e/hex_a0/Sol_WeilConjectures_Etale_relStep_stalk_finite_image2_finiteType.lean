-- Prove2me | solution 1 for WeilConjectures.Etale.relStep_stalk_finite_image2_finiteType
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:16:05.613945+00:00
-- url     : https://prove2.me/submissions/38c610ea-465f-40da-846f-b04e0fdaf937

import Mathlib
import Theorems.hex_ce.hex_56.Thm_WeilConjectures_CompactTrace_baseChange_equiv_natural
import Theorems.hex_b8.hex_7f.Thm_WeilConjectures_CompactTrace_baseChange_equiv_transport
import Theorems.hex_23.hex_17.Thm_WeilConjectures_CompactTrace_compact_trace_geometric_fiber
import Theorems.hex_76.hex_c0.Thm_WeilConjectures_CompactTrace_nested_trace_base_change
import Theorems.hex_71.hex_99.Thm_WeilConjectures_Etale_elemFib_geometric_fibre_data
import Theorems.hex_4e.hex_ce.Thm_WeilConjectures_Etale_finite_range_hcMap2_of_constant_h0
import Theorems.hex_b8.hex_f0.Thm_WeilConjectures_Etale_isPullback_iterated
import Theorems.hex_10.hex_ba.Thm_WeilConjectures_Etale_shriekGenMap_conj_etaleAug

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStep_stalk_finite_image2_finiteType`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.ConstKill

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.ExtQ WeilConjectures.P1Proper.Torsor0A5G

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma lam_nsmul_eq_zero (ν : ℕ) : (ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν) = 0 := by
  ext ⟨a⟩
  simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddMonoidHom.nsmul_apply,
    AddMonoidHom.id_apply, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
  apply ULift.ext
  change (ℓ ^ (ν + 1)) • (a : ZMod (ℓ ^ (ν + 1))) = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end WeilConjectures.PoincareDuality.ConstKill
end

end

section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)
open WeilConjectures.CompactTrace

namespace WeilConjectures.Etale

private theorem finite_range_of_equiv_square {A B A' B' : Type*} (f : A → B) (g : A' → B')
    (e : A ≃ A') (d : B ≃ B') (H : ∀ x, d (f x) = g (e x))
    {n : ℕ} (h : Finite (Set.range g) ∧ Nat.card (Set.range g) ≤ n) :
    Finite (Set.range f) ∧ Nat.card (Set.range f) ≤ n := by
  let emb : Set.range f ↪ Set.range g := ⟨fun y => ⟨d y.1, by
    obtain ⟨x, hx⟩ := y.2
    exact ⟨e x, (H x).symm.trans (congrArg d hx)⟩⟩,
    fun _ _ h => Subtype.ext (d.injective (congrArg Subtype.val h))⟩
  let : Finite (Set.range g) := h.1
  exact ⟨Finite.of_injective _ emb.injective, (Finite.card_le_of_embedding emb).trans h.2⟩

private theorem finite_range_of_conjugacy {A B C D : Ab.{1}} (f : A ⟶ B) (g : C ⟶ D)
    (a : A ≅ C) (b : D ≅ B) (h : f = a.hom ≫ g ≫ b.hom) {n : ℕ}
    (H : Finite (Set.range g) ∧ Nat.card (Set.range g) ≤ n) :
    Finite (Set.range f) ∧ Nat.card (Set.range f) ≤ n := by
  apply finite_range_of_equiv_square f g a.addCommGroupIsoToAddEquiv.toEquiv
    b.symm.addCommGroupIsoToAddEquiv.toEquiv _ H
  intro x
  rw [h]
  change b.inv ((a.hom ≫ g ≫ b.hom) x) = g (a.hom x)
  simp only [ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply b.hom b.inv, Iso.hom_inv_id,
    ConcreteCategory.id_apply]

private theorem finite_range_stalk_higher_shriekGenMap_of_fibre
    (ℓ : ℕ) [Fact ℓ.Prime] {K B : Type} [Field K] [PerfectField K] [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (D : ElemFibData B)
    {W V U : Scheme.{0}} (a : W ⟶ D.X) [IsOpenImmersion a]
    (J : V ⟶ W) [Etale J] [IsSeparated J] [QuasiCompact J]
    (h : U ⟶ V) [Etale h] [IsSeparated (h ≫ J)] [QuasiCompact (h ≫ J)]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B))
    (hs : ∀ y : Ω, ∃ p : Polynomial B, p.map (Spec.preimage s).hom ≠ 0 ∧
        (p.map (Spec.preimage s).hom).eval y = 0)
    (ν : ℕ) :
    let v := pullback.fst D.f s
    let as := pullback.snd a v
    let Js := pullback.snd J (pullback.fst a v)
    let hs' := pullback.snd h (pullback.fst J (pullback.fst a v))
    let m := Sheaf.H.map ((shriek as).map ((shriek Js).map (etaleAug hs' (Lam.{0} ℓ ν)))) 2
    let m' := (Scheme.pointSmallEtale s).sheafFiber.map
      ((RfShriek.higher a D.f 2).map (shriekGenMap ℓ J h ν))
    Finite (Set.range m) ∧ Nat.card (Set.range m) ≤ ℓ ^ (ν + 1) →
      Finite (Set.range m') ∧ Nat.card (Set.range m') ≤ ℓ ^ (ν + 1) := by
  intro v as Js hs' m m' H
  let A := Lam.{0} ℓ ν
  let n := ℓ ^ (ν + 1)
  have hn : 0 < n := pow_pos (Fact.out : ℓ.Prime).pos _
  have hA : n • 𝟙 A = 0 := ConstKill.lam_nsmul_eq_zero ℓ ν
  obtain ⟨e₀, _, h₀, _, _⟩ := compact_trace_geometric_fiber D K a (h ≫ J) s hs 2 A n hn hA
  obtain ⟨e₁, _, h₁, _, _⟩ := compact_trace_geometric_fiber D K a J s hs 2 A n hn hA
  let ψ := (shriek a).mapIso ((shriekCompIso h J).app (const U A)).symm
  obtain ⟨e₂, h₂⟩ := baseChange_equiv_transport D.f s 2 ψ (sourceFiberIso a (h ≫ J) v A)
    e₀ h₀ (nestedFiberIso a J h v A)
  have hc := baseChange_equiv_natural D.f s 2
    ((shriek a).map ((shriek J).map (etaleAug h A)))
    (nestedFiberIso a J h v A) (sourceFiberIso a J v A)
    ((shriek as).map ((shriek Js).map (etaleAug hs' A)))
    (nested_trace_base_change a J h v A) e₂ e₁ h₂ h₁
  have hm := finite_range_of_equiv_square _ m e₂.toEquiv e₁.toEquiv hc H
  obtain ⟨α, β, he⟩ := shriekGenMap_conj_etaleAug ℓ J h ν
  let T := RfShriek.higher a D.f 2 ⋙ (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})
  have hg : m' = (T.mapIso α).hom ≫ T.map ((shriek J).map (etaleAug h A)) ≫ (T.mapIso β).hom := by
    change T.map (shriekGenMap ℓ J h ν) = _
    rw [he, Functor.map_comp, Functor.map_comp]
    rfl
  exact finite_range_of_conjugacy m' _ (T.mapIso α) (T.mapIso β) hg hm

private theorem finite_range_fibreAug_of_constant_h0
    (ℓ : ℕ) [Fact ℓ.Prime] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hℓ : (ℓ : Ω) ≠ 0)
    {Xb Zc Ws V U : Scheme.{0}} (g : Xb ⟶ Spec (.of Ω)) [IsProper g]
    (i : Zc ⟶ Xb) [IsClosedImmersion i] [SmoothOfRelativeDimension 1 (jCompl i ≫ g)]
    (as : Ws ⟶ Xb) [Etale as] (e : Ws ≅ (openCompl i).toScheme) (he : e.hom ≫ jCompl i = as)
    [IsAffine V] (J : V ⟶ Ws) [Etale J] (h : U ⟶ V) [Etale h] (ν : ℕ)
    (hE : ∀ z : Hfin ℓ V ν 0, ∃ c : Hfin ℓ (Spec (.of Ω)) ν 0,
      pullbackFin ℓ h ν 0 z = pullbackFin ℓ (h ≫ J ≫ as ≫ g) ν 0 c) :
    let m := Sheaf.H.map ((shriek as).map ((shriek J).map (etaleAug h (Lam.{0} ℓ ν)))) 2
    Finite (Set.range m) ∧ Nat.card (Set.range m) ≤ ℓ ^ (ν + 1) := by
  subst as
  intro m
  let j := J ≫ e.hom
  have hE' : ∀ z : Hfin ℓ V ν 0, ∃ c : Hfin ℓ (Spec (.of Ω)) ν 0,
      pullbackFin ℓ h ν 0 z = pullbackFin ℓ (h ≫ j ≫ jCompl i ≫ g) ν 0 c := by
    simpa only [j, Category.assoc] using hE
  have H := finite_range_hcMap2_of_constant_h0 ℓ hℓ g i j h ν hE'
  obtain ⟨α, β, hab⟩ := shriekGenMap_conj_etaleAug ℓ j h ν
  let D := Sheaf.functorH.{1, 1} (smallEtaleSiteTopology Xb) 2
  let T := shriek (jCompl i) ⋙ D
  let p := etaleAug h (Lam.{0} ℓ ν)
  let m' := T.map ((shriek j).map p)
  let m'' := T.map (shriekGenMap ℓ j h ν)
  have h' : m'' = (T.mapIso α).hom ≫ m' ≫ (T.mapIso β).hom := by
    dsimp only [m'', m']
    rw [hab, Functor.map_comp, Functor.map_comp] <;> rfl
  have h'' : m' = (T.mapIso α).symm.hom ≫ m'' ≫ (T.mapIso β).symm.hom := by
    rw [h']
    simp
  change Finite (Set.range m'') ∧ Nat.card (Set.range m'') ≤ ℓ ^ (ν + 1) at H
  have H' := finite_range_of_conjugacy m' m'' (T.mapIso α).symm (T.mapIso β).symm h'' H
  let I : shriek j ⋙ shriek (jCompl i) ≅ shriek J ⋙ shriek (e.hom ≫ jCompl i) :=
    Functor.isoWhiskerRight (shriekCompIso J e.hom) (shriek (jCompl i)) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (shriek J) (shriekCompIso e.hom (jCompl i)).symm
  let E := Functor.isoWhiskerRight I D
  have hcomm : m' ≫ E.hom.app _ = E.hom.app _ ≫ D.map
      ((shriek (e.hom ≫ jCompl i)).map ((shriek J).map p)) := E.hom.naturality p
  let M := D.map ((shriek (e.hom ≫ jCompl i)).map ((shriek J).map p))
  have heq : M = (E.app _).inv ≫ m' ≫ (E.app _).hom := by
    change _ = (E.app _).inv ≫ m' ≫ E.hom.app _
    rw [hcomm]
    change M = (E.app _).inv ≫ (E.app _).hom ≫ M
    rw [Iso.inv_hom_id_assoc]
  change Finite (Set.range M) ∧ Nat.card (Set.range M) ≤ ℓ ^ (ν + 1)
  exact finite_range_of_conjugacy M m' (E.app _).symm (E.app _) heq H'

/-- Bound on the degree-two stalk image over a finitely generated base -/
theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K] {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B)) (D : ElemFibData B)
    {W V U : Scheme.{0}} (a : W ⟶ D.X) [IsOpenImmersion a]
    [SmoothOfRelativeDimension 1 (a ≫ D.f)] [IsAffine W]
    (J : V ⟶ W) [Etale J] [IsAffine V] (h : U ⟶ V) [Etale h] [IsAffine U]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B))
    (hs : ∀ y : Ω, ∃ p : Polynomial B, p.map (Spec.preimage s).hom ≠ 0 ∧
      (p.map (Spec.preimage s).hom).eval y = 0) (ν : ℕ) :
    let v := pullback.fst D.f s
    let as := pullback.snd a v
    let Js := pullback.snd J (pullback.fst a v)
    let hs' := pullback.snd h (pullback.fst J (pullback.fst a v))
    let m := (Scheme.pointSmallEtale s).sheafFiber.map
      ((RfShriek.higher a D.f 2).map (shriekGenMap ℓ J h ν))
    (∀ z : Hfin ℓ (pullback J (pullback.fst a v)) ν 0, ∃ c : Hfin ℓ (Spec (.of Ω)) ν 0,
      pullbackFin ℓ hs' ν 0 z = pullbackFin ℓ (hs' ≫ Js ≫ as ≫ pullback.snd D.f s) ν 0 c) →
      Finite (Set.range m) ∧ Nat.card (Set.range m) ≤ ℓ ^ (ν + 1) := by
  intro v as Js hs' m H
  obtain ⟨hproper, Zc, i, hi, e, he, hsm⟩ := elemFib_geometric_fibre_data D a s
  have hit := isPullback_iterated J a D.f s
  have : IsAffine (pullback J (pullback.fst a v)) := IsAffine.of_isIso hit.isoPullback.hom
  have hunit : IsUnit (ℓ : Ω) := by
    simpa only [map_natCast] using hℓ.map (Spec.preimage s).hom
  apply finite_range_stalk_higher_shriekGenMap_of_fibre ℓ (K := K) D a J h s hs ν
  exact finite_range_fibreAug_of_constant_h0 ℓ
    (isUnit_iff_ne_zero.mp hunit) (pullback.snd D.f s) i as e he Js hs' ν H

end WeilConjectures.Etale
end

end
