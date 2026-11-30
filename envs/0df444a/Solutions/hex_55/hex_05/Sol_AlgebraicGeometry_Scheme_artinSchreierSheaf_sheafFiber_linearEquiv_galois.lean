-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.artinSchreierSheaf_sheafFiber_linearEquiv_galois
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-11-28T02:20:00.134272+00:00
-- url     : https://prove2.me/submissions/1c289e2b-b8dc-4846-ac5e-b91ed5e7352c

import Mathlib
import Definitions.hex_44.hex_e7.Def_RPLib_FX_EtLpsi_002

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace LpsiSol

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0
  RamanujanPetersson.EtLpsi

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin
  GalCover.grp GalCover.fG GalCover.act GalCover.gal RamanujanPetersson.K0.transAct

theorem asBase_eq (Fq : Type) [Field Fq] [Fintype Fq] (B0 : Subalgebra Fq Fq[X])
    (hB0 : ∀ P : Fq[X], P ∈ B0 ↔ ∀ c : Fq, P.comp (X + C c) = P) : B0 = asBase Fq :=
  Subalgebra.ext fun P => (hB0 P).trans
    ⟨fun h c => (h (Multiplicative.toAdd c) : _), fun h c => (h (Multiplicative.ofAdd c) : _)⟩

section Iso

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
  (L0 : Sheaf (SX (asBase Fq)).smallEtaleTopology (ModuleCat.{0} Λ))
  (ι0 : L0.obj ⟶ (SV (asCover Fq) Λ Λ).obj)
  (hι0 : ∀ U, Function.Injective (ι0.app U).hom)
  (hL0 : ∀ (U : (SX (asBase Fq)).Etale) s, s ∈ LinearMap.range (ι0.app (op U)).hom ↔
    s ∈ eqSecSub (SV (asCover Fq) Λ Λ) (aS (asCover Fq) Λ Λ) (bS (asCover Fq) Λ (asRep Fq Λ ψ)) U)

/-- the section-wise equivalence `L0(U) ≃ F_V(U)`. -/
def secEquiv (U : (SX (asBase Fq)).Etaleᵒᵖ) :
    L0.obj.obj U ≃ₗ[Λ] eqSecSub (SV (asCover Fq) Λ Λ) (aS (asCover Fq) Λ Λ) (bS (asCover Fq) Λ (asRep Fq Λ ψ))
      U.unop :=
  LinearEquiv.ofBijective ((ι0.app U).hom.codRestrict _ fun x => (hL0 U.unop _).1 ⟨x, rfl⟩)
    ⟨fun x x' h => hι0 U (congrArg Subtype.val h), fun ⟨s, hs⟩ => by
      obtain ⟨x, hx⟩ := (hL0 U.unop s).2 hs
      exact ⟨x, Subtype.ext hx⟩⟩

/-- **`L0 ≅ L_ψ`** (the lib's `FV`). -/
def isoL0 : L0 ≅ Lu Fq Λ ψ :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun U => (secEquiv Fq Λ ψ L0 ι0 hι0 hL0 U).toModuleIso) (fun {U V} f => by
      ext x
      apply Subtype.ext
      change (ι0.app V).hom ((L0.obj.map f).hom x) = ((SV (asCover Fq) Λ Λ).obj.map f).hom ((ι0.app U).hom x)
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ι0.naturality]))

end Iso


theorem toLE_trans {R : Type} [Ring R] {X Y Z : ModuleCat.{0} R} (i : X ≅ Y) (j : Y ≅ Z) (x : X) :
    (i ≪≫ j).toLinearEquiv x = j.hom.hom (i.hom.hom x) := rfl

theorem fin_gen {R : Type} [CommRing R] {X Y : ModuleCat.{0} R} (i : X ≅ Y) (j : Y ≅ ModuleCat.of R R)
    (A : X ⟶ X) (B : Y ⟶ Y) (k k' : R) (hnat : i.hom ≫ B = A ≫ i.hom)
    (hj : ∀ y, j.hom.hom (B.hom y) = k * j.hom.hom y) (hk : k = k') (x x' : X) (hx : x' = A.hom x) :
    (i ≪≫ j).toLinearEquiv x' = k' * (i ≪≫ j).toLinearEquiv x := by
  subst hx hk
  have h2 := congrArg (fun m => m.hom x) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  change j.hom.hom (i.hom.hom (A.hom x)) = k * j.hom.hom (i.hom.hom x)
  rw [← h2]
  exact hj _

set_option maxHeartbeats 400000 in
/-- The lib-side core: `e = stalkF (pull g iso) ≫ stalkL` and the germ action. -/
theorem core (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
    (L0 : Sheaf (SX (asBase Fq)).smallEtaleTopology (ModuleCat.{0} Λ)) (iso : L0 ≅ Lu Fq Λ ψ)
    (S : Scheme.{0}) (g : S ⟶ SX (asBase Fq)) (Ω : Type) [Field Ω] [IsSepClosed Ω]
    (p : Spec (.of Ω) ⟶ S) (y : Ω) (hy : y ^ Fintype.card Fq - y = ptHom Fq (p ≫ g) (asPA Fq)) :
    ∃ e : ((⟨Ω, p⟩ : GeomPt S).stalkF Λ).obj ((pull g Λ).obj L0) ≃ₗ[Λ] Λ,
      ∀ (τ : Spec (.of Ω) ⟶ Spec (.of Ω)), τ ≫ p = p →
        ∀ c : Fq, (Spec.preimage (p ≫ g)).hom (algebraMap Fq (asBase Fq) c) = y - (Spec.preimage τ).hom y →
        ∀ (U : S.Etale) (a b : Over.mk p ⟶ (Scheme.Etale.forget _).obj U), b.left = τ ≫ a.left →
        ∀ z, e ((Scheme.pointSmallEtale p).toPresheafFiber U b ((pull g Λ).obj L0).obj z) =
          ψ c * e ((Scheme.pointSmallEtale p).toPresheafFiber U a ((pull g Λ).obj L0).obj z) := by
  let s : GeomPt S := ⟨Ω, p⟩
  have hl : liftAt Fq (s.pt ≫ g) y ≫ pr (asCover Fq) = (s.map g).pt := liftAt_pr Fq hy
  refine ⟨((s.stalkF Λ).mapIso ((pull g Λ).mapIso iso) ≪≫
    stalkL Fq Λ ψ g s (liftAt Fq (s.pt ≫ g) y) hl).toLinearEquiv, ?_⟩
  intro τ hτ c hc U a b hab z
  have hgerm : (Scheme.pointSmallEtale p).toPresheafFiber U b ((pull g Λ).obj L0).obj z =
      ((s.stalkAut Λ τ hτ).app ((pull g Λ).obj L0)).hom
        ((Scheme.pointSmallEtale p).toPresheafFiber U a ((pull g Λ).obj L0).obj z) := by
    have hb : b = (s.autHom τ hτ).hom.app U a := Over.OverMorphism.ext hab
    rw [hb]
    exact (GeomPt.stalkAut_toPresheafFiber s Λ τ hτ ((pull g Λ).obj L0) U a z).symm
  have hact : actOfL (s.map g) (liftAt Fq (s.pt ≫ g) y) hl τ (map_aut g s hτ) =
      Multiplicative.ofAdd (-c) := by
    refine (actOfL_liftAt_iff Fq (s.map g) hy τ (map_aut g s hτ) _).2 ?_
    have hc' : ptι Fq (s.pt ≫ g) c = y - EtLpsi.autHom τ y := hc
    show EtLpsi.autHom τ y = y + ptι Fq (s.pt ≫ g) (-c)
    rw [map_neg, hc']
    ring
  have hfac : ψ (-deckVal Fq (actOfL (s.map g) (liftAt Fq (s.pt ≫ g) y) hl τ (map_aut g s hτ))) = ψ c := by
    rw [hact]
    show ψ (-(-c)) = ψ c
    rw [neg_neg]
  exact fin_gen ((s.stalkF Λ).mapIso ((pull g Λ).mapIso iso)) (stalkL Fq Λ ψ g s (liftAt Fq (s.pt ≫ g) y) hl)
    ((s.stalkAut Λ τ hτ).app ((pull g Λ).obj L0)) ((s.stalkAut Λ τ hτ).app ((pull g Λ).obj (Lu Fq Λ ψ)))
    _ _ ((s.stalkAut Λ τ hτ).naturality ((pull g Λ).map iso.hom))
    (fun x => stalkL_stalkAut Fq Λ ψ g s (liftAt Fq (s.pt ≫ g) y) hl hτ x) hfac _ _ hgerm

end LpsiSol


set_option maxHeartbeats 400000 in
open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0
  RamanujanPetersson.EtLpsi LpsiSol in
attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin
  GalCover.grp GalCover.fG GalCover.act GalCover.gal in
theorem LpsiSol.main
    (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
    (B0 : Subalgebra Fq Fq[X]) (hB0 : ∀ P : Fq[X], P ∈ B0 ↔ ∀ c : Fq, P.comp (X + C c) = P)
    [hπ : Etale (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X])))]
    (t : ∀ (_ : Fq) (U : (Spec (.of B0)).Etale),
      (MorphismProperty.Over.map (P := @Etale) ⊤ hπ).obj
          ((MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤)
            (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X])))).obj U) ⟶
        (MorphismProperty.Over.map (P := @Etale) ⊤ hπ).obj
          ((MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤)
            (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X])))).obj U))
    (ht : ∀ (c : Fq) (U : (Spec (.of B0)).Etale),
      (t c U).left ≫ pullback.fst U.hom (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X]))) =
          pullback.fst U.hom (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X]))) ∧
        (t c U).left ≫ pullback.snd U.hom (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X]))) =
          pullback.snd U.hom (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X]))) ≫
            Spec.map (CommRingCat.ofHom (Polynomial.compRingHom (X + C c))))
    (L0 : Sheaf (Spec (.of B0)).smallEtaleTopology (ModuleCat.{0} Λ))
    (ι0 : L0.obj ⟶ (MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤)
        (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X])))).op ⋙
        (MorphismProperty.Over.map (P := @Etale) ⊤ hπ).op ⋙
        ((constantSheaf (Spec (.of B0)).smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ)).obj)
    (hι0 : ∀ U, Function.Injective (ι0.app U).hom)
    (hL0 : ∀ (U : (Spec (.of B0)).Etale) s, s ∈ LinearMap.range (ι0.app (op U)).hom ↔
      ∀ c : Fq,
        (((constantSheaf (Spec (.of B0)).smallEtaleTopology (ModuleCat.{0} Λ)).obj
            (ModuleCat.of Λ Λ)).obj.map (t c U).op).hom s =
          (((constantSheaf (Spec (.of B0)).smallEtaleTopology (ModuleCat.{0} Λ)).map
            (ModuleCat.ofHom (ψ c • LinearMap.id))).hom.app _).hom s)
    (S : Scheme.{0}) (g : S ⟶ Spec (.of B0))
    (E : (Spec (.of B0)).Etale ⥤ S.Etale) (hE : E = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) g)
    [E.IsContinuous (Spec (.of B0)).smallEtaleTopology S.smallEtaleTopology]
    [(E.sheafPushforwardContinuous (ModuleCat.{0} Λ) (Spec (.of B0)).smallEtaleTopology
      S.smallEtaleTopology).IsRightAdjoint]
    (Ω : Type) [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ S) (y : Ω)
    (hy : ∀ T : B0, (T : Fq[X]) = X ^ Fintype.card Fq - X →
      y ^ Fintype.card Fq - y = (Spec.preimage (p ≫ g)).hom T) :
    ∃ e : ((Scheme.pointSmallEtale p).sheafFiber (A := ModuleCat.{0} Λ)).obj
        ((E.sheafPullback (ModuleCat.{0} Λ) (Spec (.of B0)).smallEtaleTopology S.smallEtaleTopology).obj L0) ≃ₗ[Λ] Λ,
      ∀ (τ : Spec (.of Ω) ⟶ Spec (.of Ω)), τ ≫ p = p →
        ∀ c : Fq, (Spec.preimage (p ≫ g)).hom (algebraMap Fq B0 c) = y - (Spec.preimage τ).hom y →
        ∀ (U : S.Etale) (a b : Over.mk p ⟶ (Scheme.Etale.forget _).obj U), b.left = τ ≫ a.left →
        ∀ z, e ((Scheme.pointSmallEtale p).toPresheafFiber U b
            ((E.sheafPullback (ModuleCat.{0} Λ) (Spec (.of B0)).smallEtaleTopology S.smallEtaleTopology).obj L0).obj z) =
          ψ c * e ((Scheme.pointSmallEtale p).toPresheafFiber U a
            ((E.sheafPullback (ModuleCat.{0} Λ) (Spec (.of B0)).smallEtaleTopology S.smallEtaleTopology).obj L0).obj z) := by
  have hB := asBase_eq Fq B0 hB0
  subst hB
  subst hE
  have htE : ∀ (c : Fq) (U : (SX (asBase Fq)).Etale), t c U = tE (asCover Fq) (Multiplicative.ofAdd c) U := by
    intro c U
    apply MorphismProperty.Over.Hom.ext
    refine pullback.hom_ext ?_ ?_
    · exact (ht c U).1.trans (tL_fst (asCover Fq) (Multiplicative.ofAdd c) U).symm
    · exact (ht c U).2.trans (tL_snd (asCover Fq) (Multiplicative.ofAdd c) U).symm
  have hρ : ∀ c : Fq, ModuleCat.ofHom (ψ c • LinearMap.id) =
      ModuleCat.ofHom (asRep Fq Λ ψ (Multiplicative.ofAdd c)⁻¹) := by
    intro c
    ext x
    simp only [ModuleCat.hom_ofHom, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, asRep_apply]
    show ψ c * 1 = ψ (-(-c)) * 1
    rw [neg_neg]
  have hmem : ∀ (U : (SX (asBase Fq)).Etale) s, s ∈ LinearMap.range (ι0.app (op U)).hom ↔
      s ∈ eqSecSub (SV (asCover Fq) Λ Λ) (aS (asCover Fq) Λ Λ) (bS (asCover Fq) Λ (asRep Fq Λ ψ)) U := by
    intro U s
    refine (hL0 U s).trans (Iff.trans ?_ (mem_eqSecSub (SV (asCover Fq) Λ Λ) (aS (asCover Fq) Λ Λ)
      (bS (asCover Fq) Λ (asRep Fq Λ ψ)) s).symm)
    constructor
    · intro h i
      have h1 := h (Multiplicative.toAdd i)
      rw [htE, hρ] at h1
      exact h1
    · intro h c
      rw [htE, hρ]
      exact h (Multiplicative.ofAdd c)
  exact core Fq Λ ψ L0 (isoL0 Fq Λ ψ L0 ι0 hι0 hmem) S g Ω p y (hy (asPA Fq) rfl)

end

theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
    (B0 : Subalgebra Fq Fq[X]) (hB0 : ∀ P : Fq[X], P ∈ B0 ↔ ∀ c : Fq, P.comp (X + C c) = P)
    [hπ : Etale (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X])))]
    (t : ∀ (_ : Fq) (U : (Spec (.of B0)).Etale),
      (MorphismProperty.Over.map (P := @Etale) ⊤ hπ).obj
          ((MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤)
            (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X])))).obj U) ⟶
        (MorphismProperty.Over.map (P := @Etale) ⊤ hπ).obj
          ((MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤)
            (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X])))).obj U))
    (ht : ∀ (c : Fq) (U : (Spec (.of B0)).Etale),
      (t c U).left ≫ pullback.fst U.hom (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X]))) =
          pullback.fst U.hom (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X]))) ∧
        (t c U).left ≫ pullback.snd U.hom (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X]))) =
          pullback.snd U.hom (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X]))) ≫
            Spec.map (CommRingCat.ofHom (Polynomial.compRingHom (X + C c))))
    (L0 : Sheaf (Spec (.of B0)).smallEtaleTopology (ModuleCat.{0} Λ))
    (ι0 : L0.obj ⟶ (MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤)
        (Spec.map (CommRingCat.ofHom (algebraMap B0 Fq[X])))).op ⋙
        (MorphismProperty.Over.map (P := @Etale) ⊤ hπ).op ⋙
        ((constantSheaf (Spec (.of B0)).smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ)).obj)
    (hι0 : ∀ U, Function.Injective (ι0.app U).hom)
    (hL0 : ∀ (U : (Spec (.of B0)).Etale) s, s ∈ LinearMap.range (ι0.app (op U)).hom ↔
      ∀ c : Fq,
        (((constantSheaf (Spec (.of B0)).smallEtaleTopology (ModuleCat.{0} Λ)).obj
            (ModuleCat.of Λ Λ)).obj.map (t c U).op).hom s =
          (((constantSheaf (Spec (.of B0)).smallEtaleTopology (ModuleCat.{0} Λ)).map
            (ModuleCat.ofHom (ψ c • LinearMap.id))).hom.app _).hom s)
    (S : Scheme.{0}) (g : S ⟶ Spec (.of B0))
    (E : (Spec (.of B0)).Etale ⥤ S.Etale) (hE : E = MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) g)
    [E.IsContinuous (Spec (.of B0)).smallEtaleTopology S.smallEtaleTopology]
    [(E.sheafPushforwardContinuous (ModuleCat.{0} Λ) (Spec (.of B0)).smallEtaleTopology
      S.smallEtaleTopology).IsRightAdjoint]
    (Ω : Type) [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ S) (y : Ω)
    (hy : ∀ T : B0, (T : Fq[X]) = X ^ Fintype.card Fq - X →
      y ^ Fintype.card Fq - y = (Spec.preimage (p ≫ g)).hom T) :
    ∃ e : ((Scheme.pointSmallEtale p).sheafFiber (A := ModuleCat.{0} Λ)).obj
        ((E.sheafPullback (ModuleCat.{0} Λ) (Spec (.of B0)).smallEtaleTopology S.smallEtaleTopology).obj L0) ≃ₗ[Λ] Λ,
      ∀ (τ : Spec (.of Ω) ⟶ Spec (.of Ω)), τ ≫ p = p →
        ∀ c : Fq, (Spec.preimage (p ≫ g)).hom (algebraMap Fq B0 c) = y - (Spec.preimage τ).hom y →
        ∀ (U : S.Etale) (a b : Over.mk p ⟶ (Scheme.Etale.forget _).obj U), b.left = τ ≫ a.left →
        ∀ z, e ((Scheme.pointSmallEtale p).toPresheafFiber U b
            ((E.sheafPullback (ModuleCat.{0} Λ) (Spec (.of B0)).smallEtaleTopology S.smallEtaleTopology).obj L0).obj z) =
          ψ c * e ((Scheme.pointSmallEtale p).toPresheafFiber U a
            ((E.sheafPullback (ModuleCat.{0} Λ) (Spec (.of B0)).smallEtaleTopology S.smallEtaleTopology).obj L0).obj z) := by
  exact LpsiSol.main Fq Λ ψ B0 hB0 t ht L0 ι0 hι0 hL0 S g E hE Ω p y hy
