-- Prove2me | solution 1 for WeilConjectures.Etale.exists_perfect_finite_level_pairings_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T13:16:10.941724+00:00
-- url     : https://prove2.me/submissions/dcd55880-de46-4bd4-b73d-34c1c39fcb20

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_d8.hex_9e.Def_WeilConjectures_Etale_ConstructibleTorsionBasic
import Definitions.hex_0f.hex_05.Def_WeilConjectures_Etale_GeomCurveSystems
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_a8.hex_19.Def_WeilConjectures_PoincareDuality_CurveTraceExtDual
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement
import Definitions.hex_b2.hex_49.Def_WeilConjectures_ProjectiveProper
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence
import Theorems.hex_b7.hex_cb.Thm_AlgebraicGeometry_frobenius_pullback_top_cohomology
import Theorems.hex_9e.hex_5f.Thm_WeilConjectures_Duality_exists_proper_trace_duality
import Theorems.hex_b3.hex_0d.Thm_WeilConjectures_PoincareDuality_extQEquiv_level
import Theorems.hex_b1.hex_44.Thm_WeilConjectures_PoincareDuality_extQEquiv_pullback
import Theorems.hex_88.hex_a7.Thm_WeilConjectures_PoincareDuality_locallyProjective_geomToSpec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_perfect_finite_level_pairings_frobenius`

SGA 4½ (Arcata) VI 3.1; SGA 4, Exp. XVIII, 3.2.6.2. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Assembly (iotaLam)

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Pullback

variable {X Y : Scheme.{0}} (g : Y ⟶ X)

end Pullback

section ExtQEquiv

open WeilConjectures.Etale.ExtTors WeilConjectures.PoincareDuality.ExtQ

variable (X : Scheme.{0})

end ExtQEquiv

/-- **(Milne, LEC 14.20; SGA 4 XVIII 3.2.6.)** `Ext^s_X(Λ_ν, Q) ≅ H^s(X, Λ_ν)`, compatibly with the levels and with every
endomorphism `g` of `X`. -/
theorem exists_extQ_equiv (X : Scheme.{0}) :
    ∃ e : ∀ ν s, Ext (const X (Lam.{0} ℓ ν)) (qSh ℓ X) s ≃+ Hfin ℓ X ν s,
      (∀ ν s (y : Ext (const X (Lam.{0} ℓ (ν + 1))) (qSh ℓ X) s),
        e ν s ((Ext.mk₀ ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map
          (iotaLam.{0} ℓ ν))).comp y (zero_add s)) = redH ℓ X ν s (e (ν + 1) s y)) ∧
      (∀ (g : X ⟶ X) ν s (y : Ext (const X (Lam.{0} ℓ ν)) (qSh ℓ X) s),
        e ν s (pullbackExt g (Lam.{0} ℓ ν) (qAb ℓ) s y) = pullbackFin ℓ g ν s (e ν s y)) :=
  ⟨extQEquiv ℓ X, extQEquiv_level ℓ X, extQEquiv_pullback ℓ X⟩

end WeilConjectures.PoincareDuality

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Assembly (iotaLam iotaLam_redLam redLam_iotaLam)

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Frobenius

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k))

end Frobenius

universe w' v' u'

/-- Abstract lemma: conjugating a Yoneda product by `mk₀` maps, when the two intermediate isomorphisms cancel
(`v ≫ v' = 𝟙`). -/
theorem ext_mk₀_conj_comp_aux {C : Type u'} [Category.{v'} C] [Abelian C] [HasExt.{w'} C]
    {X X' Y Y' Z Z' : C} (u : X' ⟶ X) (v : Y ⟶ Y') (v' : Y' ⟶ Y) (w : Z ⟶ Z')
    (hv : v ≫ v' = 𝟙 Y) {i s m : ℕ} (h : i + s = m) (a : Ext X Y i) (b : Ext Y Z s) :
    (Ext.mk₀ u).comp ((a.comp b h).comp (Ext.mk₀ w) (add_zero m)) (zero_add m) =
      ((Ext.mk₀ u).comp (a.comp (Ext.mk₀ v) (add_zero i)) (zero_add i)).comp
        ((Ext.mk₀ v').comp (b.comp (Ext.mk₀ w) (add_zero s)) (zero_add s)) h := by
  rw [Ext.comp_assoc _ _ _ (zero_add i) h (by omega)]
  congr 1
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, hv, Ext.mk₀_id_comp,
    Ext.comp_assoc_of_third_deg_zero]

/-- `g^*` commutes with the Yoneda product `H^i(X, Λ) × Ext^s(Λ, Q) → H^{i+s}(X, Q)`. -/
theorem pullbackH_comp {X : Scheme.{0}} (g : X ⟶ X) (ν i s m : ℕ) (h : i + s = m)
    (x : Hfin ℓ X ν i) (y : Ext (const X (Lam.{0} ℓ ν)) (qSh ℓ X) s) :
    pullbackH g (qAb ℓ) m (cupProper ℓ (const X (Lam.{0} ℓ ν)) i s m h x y) =
      cupProper ℓ (const X (Lam.{0} ℓ ν)) i s m h (pullbackFin ℓ g ν i x)
        (pullbackExt g (Lam.{0} ℓ ν) (qAb ℓ) s y) := by
  simp only [cupProper, Ext.bilinearComp_apply_apply, pullbackH, pullbackFin, pullbackExt,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Ext.mapExactFunctor_comp]
  exact ext_mk₀_conj_comp_aux _ _ _ _ (Iso.hom_inv_id _) h _ _

/-- Abstract lemma: if `r ≫ ι = k • 𝟙`, then `(x ∘ r) ∘ (ι ∘ y) = k • (x ∘ y)`. -/
theorem ext_comp_mk₀_nsmul_aux {C : Type u'} [Category.{v'} C] [Abelian C] [HasExt.{w'} C]
    {X Y Y' Z : C} (k : ℕ) (r : Y ⟶ Y') (ι : Y' ⟶ Y) (hri : r ≫ ι = k • 𝟙 Y) {i s m : ℕ}
    (h : i + s = m) (x : Ext X Y i) (y : Ext Y Z s) :
    (x.comp (Ext.mk₀ r) (add_zero i)).comp ((Ext.mk₀ ι).comp y (zero_add s)) h =
      k • x.comp y h := by
  have hm : Ext.mk₀ (k • 𝟙 Y) = k • Ext.mk₀ (𝟙 Y) := by
    clear hri
    induction k with
    | zero => simp only [zero_smul, Ext.mk₀_zero]
    | succ k ih => rw [succ_nsmul, Ext.mk₀_add, ih, succ_nsmul]
  have h1 : (k • Ext.mk₀ (𝟙 Y)).comp y (zero_add s) = k • y := by
    rw [← Ext.bilinearComp_apply_apply, map_nsmul, AddMonoidHom.nsmul_apply,
      Ext.bilinearComp_apply_apply, Ext.mk₀_id_comp]
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, hri, hm, h1]
  exact (Ext.bilinearComp X Y Z i s m h x).map_nsmul k y

/-- Compatibility with the levels: for `x ∈ H^i(X, Λ_{ν+1})` and `y ∈ Ext^s(Λ_{ν+1}, Q)`,
`red(x) ∘ (inc^* y) = ℓ · (x ∘ y)` (since `red ∘ inc` is multiplication by `ℓ` on `Λ_{ν+1}`). -/
theorem redH_comp_incLam {X : Scheme.{0}} (ν i s m : ℕ) (h : i + s = m)
    (x : Hfin ℓ X (ν + 1) i) (y : Ext (const X (Lam.{0} ℓ (ν + 1))) (qSh ℓ X) s) :
    cupProper ℓ (const X (Lam.{0} ℓ ν)) i s m h (redH ℓ X ν i x)
        ((Ext.mk₀ ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (iotaLam.{0} ℓ ν))).comp y
          (zero_add s)) =
      ℓ • cupProper ℓ (const X (Lam.{0} ℓ (ν + 1))) i s m h x y :=
  ext_comp_mk₀_nsmul_aux ℓ _ _ (by rw [← Functor.map_comp, redLam_iotaLam, iotaLam_redLam,
    Functor.map_nsmul, CategoryTheory.Functor.map_id]) h x y

end WeilConjectures.PoincareDuality

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Assembly (iotaLam)

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The constant sheaf `Λ_ν = ℤ/ℓ^{ν+1}` is finite locally constant. -/
lemma isFiniteLocallyConstant_constLam (X : Scheme.{0}) (ν : ℕ) :
    IsFiniteLocallyConstant (const X (Lam.{0} ℓ ν)) := by
  have : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have : Finite (ToType (Lam.{0} ℓ ν)) :=
    inferInstanceAs (Finite (ULift.{1} (ZMod (ℓ ^ (ν + 1)))))
  exact isFiniteLocallyConstant_constant X (Lam.{0} ℓ ν)

/-- The constant sheaf `Λ_ν` is killed by `ℓ^{ν+1}`. -/
lemma constLam_torsion (X : Scheme.{0}) (ν : ℕ) :
    ∃ N : ℕ, (ℓ ^ N) • 𝟙 (const X (Lam.{0} ℓ ν)) = 0 := by
  refine ⟨ν + 1, ?_⟩
  have h : (ℓ ^ (ν + 1)) • 𝟙 (Lam.{0} ℓ ν) = 0 := by
    ext x
    change ((ℓ ^ (ν + 1)) • x : ULift.{1} (ZMod (ℓ ^ (ν + 1)))) = 0
    apply ULift.ext
    change (ℓ ^ (ν + 1)) • x.down = 0
    rw [nsmul_eq_mul]
    simp
  rw [← (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map_id, ← Functor.map_nsmul, h,
    Functor.map_zero]

section Assembly

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k))

/-- **Poincaré duality at finite level, with Frobenius** (assembly of the proper case of Poincaré duality, the
identification `Ext^s(Λ_ν, Q) ≅ H^s(Λ_ν)`, the action of Frobenius on top cohomology and the compatibilities of the
cup product with pullback and with the levels; SGA 4½ (Arcata) VI 3.1, SGA 4 XVIII 3.2.6.2). -/
theorem _root_.solution (n : ℕ) [SmoothOfRelativeDimension n f] [GeometricallyIrreducible f]
    (hproj : WeilConjectures.IsProjectiveOver k f) (hℓ : ℓ ≠ p) :
    ∃ pairQ : ∀ ν i, Hfin ℓ (geom f) ν i →+ Hfin ℓ (geom f) ν (2 * n - i) →+ QlZl ℓ,
      (∀ ν i, i ≤ 2 * n → Function.Bijective (fun y ↦ (pairQ ν i).flip y)) ∧
      (∀ ν i, i ≤ 2 * n → ∀ x y, pairQ ν i (redH ℓ (geom f) ν i x) (redH ℓ (geom f) ν (2 * n - i) y)
        = ℓ • pairQ (ν + 1) i x y) ∧
      (∀ ν i, i ≤ 2 * n → ∀ x y, pairQ ν i (pullbackFin ℓ (geomFrob p f) ν i x)
        (pullbackFin ℓ (geomFrob p f) ν (2 * n - i) y) = (Nat.card k ^ n) • pairQ ν i x y) := by
  have : IsProper f := WeilConjectures.isProper_of_isProjectiveOver f hproj
  have : SmoothOfRelativeDimension n (geomToSpec f) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback
      (IsPullback.of_hasPullback f (toBase k)) inferInstance
  have hℓ' : (ℓ : AlgebraicClosure k) ≠ 0 := natCast_ne_zero_algebraicClosure p hℓ
  obtain ⟨Tr, hTr⟩ := WeilConjectures.Duality.exists_proper_trace_duality ℓ hℓ' (geomToSpec f)
    (locallyProjective_geomToSpec f hproj) n
  obtain ⟨e, hlev, hfr⟩ := exists_extQ_equiv ℓ (geom f)
  let P : ∀ ν i, i ≤ 2 * n →
      (Hfin ℓ (geom f) ν i →+ Hfin ℓ (geom f) ν (2 * n - i) →+ QlZl ℓ) := fun ν i hi ↦
    ((cupProper ℓ (const (geom f) (Lam.{0} ℓ ν)) i (2 * n - i) (2 * n)
      (Nat.add_sub_cancel' hi)).compr₂ Tr).compl₂ (e ν (2 * n - i)).symm.toAddMonoidHom
  have hP : ∀ ν i (hi : i ≤ 2 * n) x y, P ν i hi x y =
      Tr (cupProper ℓ (const (geom f) (Lam.{0} ℓ ν)) i (2 * n - i) (2 * n)
        (Nat.add_sub_cancel' hi) x ((e ν (2 * n - i)).symm y)) := fun _ _ _ _ _ ↦ rfl
  refine ⟨fun ν i ↦ if hi : i ≤ 2 * n then P ν i hi else 0, fun ν i hi ↦ ?_,
    fun ν i hi x y ↦ ?_, fun ν i hi x y ↦ ?_⟩
  ·
    simp only [dif_pos hi]
    have hD := hTr (const (geom f) (Lam.{0} ℓ ν)) (isFiniteLocallyConstant_constLam ℓ _ ν)
      (constLam_torsion ℓ _ ν) i (2 * n - i) (Nat.add_sub_cancel' hi)
    have : (fun y ↦ (P ν i hi).flip y) = (fun y' ↦ Tr.comp
        ((cupProper ℓ (const (geom f) (Lam.{0} ℓ ν)) i (2 * n - i) (2 * n)
          (Nat.add_sub_cancel' hi)).flip y')) ∘ (e ν (2 * n - i)).symm := by
      funext y
      ext x
      exact hP ν i hi x y
    rw [this]
    exact hD.comp (e ν (2 * n - i)).symm.bijective
  ·
    simp only [dif_pos hi]
    rw [hP ν i hi, hP (ν + 1) i hi]
    have hy : (e ν (2 * n - i)).symm (redH ℓ (geom f) ν (2 * n - i) y) =
        (Ext.mk₀ ((constantSheaf (smallEtaleSiteTopology (geom f)) Ab.{1}).map
          (iotaLam.{0} ℓ ν))).comp ((e (ν + 1) (2 * n - i)).symm y) (zero_add _) := by
      rw [AddEquiv.symm_apply_eq, hlev, AddEquiv.apply_symm_apply]
    rw [hy, redH_comp_incLam, map_nsmul]
  ·
    simp only [dif_pos hi]
    rw [hP ν i hi, hP ν i hi]
    have hy : (e ν (2 * n - i)).symm (pullbackFin ℓ (geomFrob p f) ν (2 * n - i) y) =
        pullbackExt (geomFrob p f) (Lam.{0} ℓ ν) (qAb ℓ) (2 * n - i) ((e ν (2 * n - i)).symm y) := by
      rw [AddEquiv.symm_apply_eq, hfr, AddEquiv.apply_symm_apply]
    rw [hy, ← pullbackH_comp, AlgebraicGeometry.frobenius_pullback_top_cohomology ℓ p f n hproj hℓ, map_nsmul]

end Assembly

end WeilConjectures.PoincareDuality
