-- Prove2me | solution 1 for PoincareFormalization.isZero_singularHomology_ulift_iff
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-14T03:51:56.350235+00:00
-- url     : https://prove2.me/submissions/6b6e5bda-3899-4463-bd19-5f947e5474b4

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Ring.ULift

set_option autoImplicit false

open CategoryTheory Limits Opposite AlgebraicTopology

namespace UniverseSingularHomology

abbrev Smp (k : ℕ) : Type := ↥(stdSimplex ℝ (Fin (k + 1)))

noncomputable def faceMap {k l : ℕ} (g : Fin (k + 1) → Fin (l + 1)) : C(Smp k, Smp l) :=
  ⟨stdSimplex.map g, stdSimplex.continuous_map g⟩

lemma faceMap_id (k : ℕ) : faceMap (id : Fin (k + 1) → Fin (k + 1)) = ContinuousMap.id _ := by
  ext x : 1
  exact stdSimplex.map_id_apply x

lemma faceMap_comp {k l m : ℕ} (g : Fin (k + 1) → Fin (l + 1)) (h : Fin (l + 1) → Fin (m + 1)) :
    (faceMap h).comp (faceMap g) = faceMap (h ∘ g) := by
  ext x : 1
  exact stdSimplex.map_comp_apply g h x

section AnyUniverse

universe v

noncomputable abbrev Chains (S : Type v) [Ring S] (Y : Type v) [TopologicalSpace Y] :
    ChainComplex (ModuleCat.{v} S) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{v} S)).obj (ModuleCat.of S S)).obj (TopCat.of Y)

noncomputable abbrev FChains (S : Type v) [Ring S] (Y : Type v) [TopologicalSpace Y] :
    ChainComplex (ModuleCat.{v} S) ℕ :=
  (alternatingFaceMapComplex (ModuleCat.{v} S)).obj
    (TopCat.toSSet.{v}.obj (TopCat.of Y) ⋙ ModuleCat.free.{v} S)

noncomputable def coyonedaIsoForget (S : Type v) [Ring S] :
    coyoneda.obj (op (ModuleCat.of S S)) ≅ forget (ModuleCat.{v} S) :=
  NatIso.ofComponents
    (fun M => Equiv.toIso
      { toFun := fun f => f.hom (1 : S)
        invFun := fun m => ModuleCat.ofHom (LinearMap.toSpanSingleton S M m)
        left_inv := fun f => ModuleCat.hom_ext (LinearMap.ext_ring (by simp))
        right_inv := fun m => by simp })
    (fun _ => by ext; rfl)

noncomputable def sigmaConstIsoFree (S : Type v) [Ring S] :
    sigmaConst.obj (ModuleCat.of S S) ≅ ModuleCat.free.{v} S :=
  (sigmaConstAdj (ModuleCat.of S S)).leftAdjointUniq
    ((ModuleCat.adj.{v} S).ofNatIsoRight (coyonedaIsoForget S).symm)

noncomputable def chainsIso (S : Type v) [Ring S] (Y : Type v) [TopologicalSpace Y] :
    Chains S Y ≅ FChains S Y :=
  (alternatingFaceMapComplex (ModuleCat.{v} S)).mapIso
    (Functor.isoWhiskerLeft (TopCat.toSSet.{v}.obj (TopCat.of Y)) (sigmaConstIsoFree S))

noncomputable def singSSet (Y : Type v) [TopologicalSpace Y] : SSet.{v} where
  obj k := C(Smp k.unop.len, Y)
  map f := ↾(fun φ => φ.comp (faceMap f.unop.toOrderHom))
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    change φ.comp (faceMap id) = φ
    rw [faceMap_id]
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    change φ.comp (faceMap (g.unop ≫ f.unop).toOrderHom) =
      (φ.comp (faceMap f.unop.toOrderHom)).comp (faceMap g.unop.toOrderHom)
    rw [ContinuousMap.comp_assoc, faceMap_comp]
    rfl

noncomputable def singIso (Y : Type v) [TopologicalSpace Y] :
    TopCat.toSSet.{v}.obj (TopCat.of Y) ≅ singSSet Y :=
  NatIso.ofComponents (fun k => Equiv.toIso ((TopCat.of Y).toSSetObjEquiv k)) (fun _ => rfl)

noncomputable abbrev GChains (S : Type v) [Ring S] (Y : Type v) [TopologicalSpace Y] :
    ChainComplex (ModuleCat.{v} S) ℕ :=
  (alternatingFaceMapComplex (ModuleCat.{v} S)).obj (singSSet Y ⋙ ModuleCat.free.{v} S)

noncomputable def fgIso (S : Type v) [Ring S] (Y : Type v) [TopologicalSpace Y] :
    FChains S Y ≅ GChains S Y :=
  (alternatingFaceMapComplex (ModuleCat.{v} S)).mapIso
    (Functor.isoWhiskerRight (singIso Y) (ModuleCat.free.{v} S))

noncomputable def cgIso (S : Type v) [Ring S] (Y : Type v) [TopologicalSpace Y] :
    Chains S Y ≅ GChains S Y :=
  chainsIso S Y ≪≫ fgIso S Y

abbrev Ch (S : Type v) [Ring S] (k : ℕ) (Y : Type v) [TopologicalSpace Y] : Type v :=
  C(Smp k, Y) →₀ S

noncomputable abbrev bd (S : Type v) [Ring S] (Y : Type v) [TopologicalSpace Y] (k : ℕ) :
    Ch S (k + 1) Y →ₗ[S] Ch S k Y :=
  ((GChains S Y).d (k + 1) k).hom

lemma bd_single {S : Type v} [Ring S] {Y : Type v} [TopologicalSpace Y]
    (k : ℕ) (η : C(Smp (k + 1), Y)) (r : S) :
    bd S Y k (Finsupp.single η r) =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.single (η.comp (faceMap i.succAbove)) r := by
  have hd : bd S Y k =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.lmapDomain S S (fun τ : C(Smp (k + 1), Y) => τ.comp (faceMap i.succAbove)) := by
    rw [bd, show (GChains S Y).d (k + 1) k = _ from AlternatingFaceMapComplex.obj_d_eq _ k]
    simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul]
    rfl
  rw [hd, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma isZero_singularHomology_succ_iff (S : Type v) [Ring S] (m : ℕ)
    (Y : Type v) [TopologicalSpace Y] :
    IsZero (((singularHomologyFunctor (ModuleCat.{v} S) (m + 1)).obj
      (ModuleCat.of S S)).obj (TopCat.of Y)) ↔
    (∀ z : Ch S (m + 1) Y, bd S Y m z = 0 → ∃ w : Ch S (m + 2) Y, bd S Y (m + 1) w = z) := by
  let hIso : (((singularHomologyFunctor (ModuleCat.{v} S) (m + 1)).obj
      (ModuleCat.of S S)).obj (TopCat.of Y)) ≅ (GChains S Y).homology (m + 1) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} S) (ComplexShape.down ℕ) (m + 1)).mapIso
      (cgIso S Y)
  have h1 : IsZero (((singularHomologyFunctor (ModuleCat.{v} S) (m + 1)).obj
      (ModuleCat.of S S)).obj (TopCat.of Y)) ↔ IsZero ((GChains S Y).homology (m + 1)) :=
    ⟨fun h => IsZero.of_iso h hIso.symm, fun h => IsZero.of_iso h hIso⟩
  rw [h1, ← (GChains S Y).exactAt_iff_isZero_homology (m + 1),
    (GChains S Y).exactAt_iff' (m + 2) (m + 1) m
      (ChainComplex.prev ℕ (m + 1)) (ChainComplex.next_nat_succ m),
    ShortComplex.moduleCat_exact_iff]
  rfl

end AnyUniverse

section ULiftBridge

universe u

def domEquiv (X : Type) [TopologicalSpace X] (k : ℕ) :
    C(Smp k, ULift.{u} X) ≃ C(Smp k, X) where
  toFun η := (⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} X, X)).comp η
  invFun η := (⟨ULift.up, continuous_uliftUp⟩ : C(X, ULift.{u} X)).comp η
  left_inv η := by ext a; rfl
  right_inv η := by ext a; rfl

def valAddEquiv (R : Type) [Ring R] : ULift.{u} R ≃+ R where
  toFun r := r.down
  invFun r := ULift.up r
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

noncomputable def mapRangeAddEquiv {α : Type*} (R : Type) [Ring R] :
    (α →₀ ULift.{u} R) ≃+ (α →₀ R) where
  toFun c := Finsupp.mapRange (valAddEquiv.{u} R) (map_zero _) c
  invFun c := Finsupp.mapRange (valAddEquiv.{u} R).symm (map_zero _) c
  left_inv c := by
    ext a
    simp only [Finsupp.mapRange_apply]
    rfl
  right_inv c := by
    ext a
    simp only [Finsupp.mapRange_apply]
    rfl
  map_add' c₁ c₂ := Finsupp.mapRange_add (map_add (valAddEquiv.{u} R)) c₁ c₂

noncomputable def chainAddEquiv (R : Type) [Ring R] (X : Type) [TopologicalSpace X] (k : ℕ) :
    Ch.{u} (ULift.{u} R) k (ULift.{u} X) ≃+ Ch.{0} R k X :=
  (Finsupp.domCongr (domEquiv.{u} X k)).trans (mapRangeAddEquiv.{u} R)

lemma chainAddEquiv_single (R : Type) [Ring R] (X : Type) [TopologicalSpace X]
    (k : ℕ) (η : C(Smp k, ULift.{u} X)) (r : ULift.{u} R) :
    chainAddEquiv.{u} R X k (Finsupp.single η r) =
      Finsupp.single (domEquiv.{u} X k η) (valAddEquiv.{u} R r) := by
  change Finsupp.mapRange (valAddEquiv.{u} R) (map_zero _)
      (Finsupp.equivMapDomain (domEquiv.{u} X k) (Finsupp.single η r)) = _
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_single, Finsupp.mapRange_single]

lemma domEquiv_comp_faceMap (X : Type) [TopologicalSpace X] {k l : ℕ}
    (η : C(Smp l, ULift.{u} X)) (g : Fin (k + 1) → Fin (l + 1)) :
    domEquiv.{u} X k (η.comp (faceMap g)) = (domEquiv.{u} X l η).comp (faceMap g) := by
  ext a
  rfl

lemma chainAddEquiv_bd (R : Type) [Ring R] (X : Type) [TopologicalSpace X]
    (k : ℕ) (c : Ch.{u} (ULift.{u} R) (k + 1) (ULift.{u} X)) :
    chainAddEquiv.{u} R X k (bd.{u} (ULift.{u} R) (ULift.{u} X) k c) =
      bd.{0} R X k (chainAddEquiv.{u} R X (k + 1) c) := by
  refine Finsupp.induction_linear c ?_ ?_ ?_
  · simp
  · intro c₁ c₂ ih₁ ih₂
    simp only [map_add, ih₁, ih₂]
  · intro η r
    rw [bd_single, map_sum, chainAddEquiv_single, bd_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, chainAddEquiv_single, domEquiv_comp_faceMap, Finsupp.smul_single]

end ULiftBridge

end UniverseSingularHomology

theorem solution.{u}
    (R : Type) [Ring R] (n : ℕ) (hn : 1 ≤ n) (X : Type) [TopologicalSpace X] :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} R)) n).obj
      (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).obj (TopCat.of (ULift.{u} X))) ↔
    IsZero (((singularHomologyFunctor (ModuleCat.{0} R) n).obj
      (ModuleCat.of R R)).obj (TopCat.of X)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [UniverseSingularHomology.isZero_singularHomology_succ_iff.{u} (ULift.{u} R) m (ULift.{u} X),
    UniverseSingularHomology.isZero_singularHomology_succ_iff.{0} R m X]
  let e1 := UniverseSingularHomology.chainAddEquiv.{u} R X (m + 1)
  let e2 := UniverseSingularHomology.chainAddEquiv.{u} R X (m + 2)
  let e0 := UniverseSingularHomology.chainAddEquiv.{u} R X m
  constructor
  · intro hU z₀ hz₀
    have hbd : UniverseSingularHomology.bd.{u} (ULift.{u} R) (ULift.{u} X) m (e1.symm z₀) = 0 := by
      apply e0.injective
      rw [UniverseSingularHomology.chainAddEquiv_bd, e1.apply_symm_apply, hz₀, map_zero]
    obtain ⟨w_u, hw_u⟩ := hU (e1.symm z₀) hbd
    refine ⟨e2 w_u, ?_⟩
    rw [← UniverseSingularHomology.chainAddEquiv_bd, hw_u, e1.apply_symm_apply]
  · intro h0 z_u hz_u
    have hbd : UniverseSingularHomology.bd.{0} R X m (e1 z_u) = 0 := by
      rw [← UniverseSingularHomology.chainAddEquiv_bd, hz_u, map_zero]
    obtain ⟨w₀, hw₀⟩ := h0 (e1 z_u) hbd
    refine ⟨e2.symm w₀, ?_⟩
    apply e1.injective
    rw [UniverseSingularHomology.chainAddEquiv_bd, e2.apply_symm_apply, hw₀]
