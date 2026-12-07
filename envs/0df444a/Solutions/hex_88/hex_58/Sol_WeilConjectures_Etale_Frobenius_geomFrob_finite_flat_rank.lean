-- Prove2me | solution 1 for WeilConjectures.Etale.Frobenius.geomFrob_finite_flat_rank
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T13:06:11.146978+00:00
-- url     : https://prove2.me/submissions/39959820-5102-4b6a-a16b-8ebbdc74c6de

import Mathlib
import Definitions.hex_c9.hex_de.Def_WeilConjectures_Etale_FrobeniusRelative
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius
import Definitions.hex_8a.hex_50.Def_FiniteFields_Schemes_GeneralFrobeniusNaturality
import Theorems.hex_02.hex_ad.Thm_FiniteFields_Schemes_qPowerFrobenius_comp
import Theorems.hex_a6.hex_0d.Thm_AlgebraicGeometry_isReduced_of_smooth_of_field

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Frobenius.geomFrob_finite_flat_rank`

Stacks 33.36.10–11 (0CCF, 0CCG) and Milne, Lectures on Étale Cohomology, 27.1: iterate the prime Frobenius,
multiplying its degrees by the tower law; compute the degree on an affine domain and transport the rank through open
restriction and base change. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements
of the nodes it uses; the auxiliary lemmas are inlined.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Schemes
open private FiniteFields.Schemes.qPowerFrobenius_app from Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius

namespace WeilConjectures.Etale.Frobenius

set_option backward.isDefEq.respectTransparency.types false

private theorem ringRank_eq {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    (f : R →+* S) (hf : f.Finite) (hp : f.Flat) (x : PrimeSpectrum R) :
    f.finrank x = letI := f.toAlgebra; Module.finrank R S := by
  algebraize [f]
  change Module.rankAtStalk S x = Module.finrank R S
  exact (x.asIdeal.finrank_fiber_eq_rankAtStalk (M := S)).symm.trans
    (x.asIdeal.finrank_fiber_eq_finrank (M := S))

private theorem ringRank_comp {R S T : Type} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [CommRing T] [IsDomain T]
    (f : R →+* S) (g : S →+* T) (hf : f.Finite) (hF : f.Flat)
    (hg : g.Finite) (hG : g.Flat) (hi : Function.Injective g) (x : PrimeSpectrum R) (y : PrimeSpectrum S) :
    (g.comp f).finrank x = f.finrank x * g.finrank y := by
  rw [ringRank_eq (g.comp f) (hg.comp hf) (hF.comp hG), ringRank_eq f hf hF,
    ringRank_eq g hg hG]
  algebraize [f, g, g.comp f]
  haveI : FaithfulSMul S T := (faithfulSMul_iff_algebraMap_injective S T).2 hi
  exact (Module.finrank_mul_finrank' (R := R) (S := S) T).symm

private theorem affineRank {X : Scheme.{0}} [IsAffine X] (F : X ⟶ X)
    [IsFinite F] [Flat F] (x : X) :
    F.finrank x = F.appTop.hom.finrank (X.isoSpec.hom x) := by
  have sq : IsPullback X.isoSpec.hom F (Spec.map F.appTop) X.isoSpec.hom :=
    .of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality F⟩
  haveI : IsFinite (Spec.map F.appTop) := (IsFinite.SpecMap_iff _).2 F.finite_appTop
  haveI : Flat (Spec.map F.appTop) := Flat.SpecMap_iff.2 F.flat_appTop
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ sq x).trans
    (congrFun (Scheme.Hom.finrank_SpecMap_eq_finrank F.finite_appTop F.flat_appTop) _)

variable (p : ℕ) [Fact p.Prime] {X : Scheme.{0}} (s : X ⟶ Spec (.of (ZMod p)))

private theorem primePower_zero : primePower p s 0 = 𝟙 X := by
  apply Scheme.Hom.ext'
  apply LocallyRingedSpace.Hom.ext'
  apply PresheafedSpace.hext
  · rfl
  · apply heq_of_eq
    apply NatTrans.ext
    ext U
    rename_i a
    erw [primePower_app, pow_zero, pow_one]
    rfl

private theorem primePower_comp (m e : ℕ) :
    primePower p s m ≫ primePower p s e = primePower p s (m + e) := by
  exact congrArg CommaMorphism.left (qPowerFrobenius_comp p (Over.mk s) m e)

private theorem primePower_finite_flat (hF : IsFinite (primePower p s 1))
    (hP : Flat (primePower p s 1)) (m : ℕ) :
    IsFinite (primePower p s m) ∧ Flat (primePower p s m) := by
  induction m with
  | zero => rw [primePower_zero]; exact ⟨inferInstance, inferInstance⟩
  | succ m ih =>
    letI := ih.1
    letI := ih.2
    letI := hF
    letI := hP
    rw [← primePower_comp p s m 1]
    exact ⟨inferInstance, inferInstance⟩

private theorem primePower_appTop_injective [IsIntegral X] (m : ℕ) :
    Function.Injective (primePower p s m).appTop.hom := by
  let h := (Scheme.ΓSpecIso (.of (ZMod p))).inv ≫ s.appTop
  letI : CharP Γ(X, ⊤) p := charP_of_injective_ringHom h.hom.injective p
  intro x y hxy
  apply iterateFrobenius_inj Γ(X, ⊤) p m
  change x ^ (p ^ m) = y ^ (p ^ m)
  exact (primePower_app p s m ⊤ x).symm.trans (hxy.trans (primePower_app p s m ⊤ y))

private theorem primePower_rank_affine [IsAffine X] [IsIntegral X]
    (hF : IsFinite (primePower p s 1)) (hP : Flat (primePower p s 1)) (d : ℕ)
    (hd : ∀ x : X, (primePower p s 1).finrank x = d) (m : ℕ) :
    ∀ x : X, (primePower p s m).finrank x = d ^ m := by
  letI := hF
  letI := hP
  induction m with
  | zero =>
    intro x
    rw [primePower_zero, Scheme.Hom.finrank_eq_one_of_isIso, pow_zero] <;> rfl
  | succ m ih =>
    intro x
    let a := primePower p s 1
    let b := primePower p s m
    letI := (primePower_finite_flat p s hF hP m).1
    letI := (primePower_finite_flat p s hF hP m).2
    have hr : b.appTop.hom.finrank (X.isoSpec.hom x) = d ^ m :=
      (affineRank b x).symm.trans (ih x)
    have h1 : a.appTop.hom.finrank (X.isoSpec.hom x) = d :=
      (affineRank a x).symm.trans (hd x)
    rw [← primePower_comp p s m 1]
    change (b ≫ a).finrank x = _
    rw [affineRank, Scheme.Hom.comp_appTop]
    change (b.appTop.hom.comp a.appTop.hom).finrank (X.isoSpec.hom x) = _
    rw [ringRank_comp a.appTop.hom b.appTop.hom a.finite_appTop a.flat_appTop
      b.finite_appTop b.flat_appTop (primePower_appTop_injective p s m) _ (X.isoSpec.hom x), h1, hr, pow_succ']

private theorem primePower_open_square {V : Scheme.{0}} (i : V ⟶ X)
    [IsOpenImmersion i] (m : ℕ) :
    IsPullback i (primePower p (i ≫ s) m) (primePower p s m) i := by
  let a : Over.mk (i ≫ s) ⟶ Over.mk s := Over.homMk i rfl
  have h := congrArg CommaMorphism.left (qPowerFrobenius_naturality p a m)
  change primePower p (i ≫ s) m ≫ i = i ≫ primePower p s m at h
  exact (IsOpenImmersion.isPullback _ i i _ h.symm rfl).flip

private theorem primePower_rank [IsIntegral X]
    (hF : IsFinite (primePower p s 1)) (hP : Flat (primePower p s 1)) (d : ℕ)
    (hd : ∀ x : X, (primePower p s 1).finrank x = d) (m : ℕ) (x : X) :
    (primePower p s m).finrank x = d ^ m := by
  letI := hF
  letI := hP
  obtain ⟨R, i, hi, y, rfl⟩ := X.exists_Spec_apply_eq x
  letI := hi
  letI : Nonempty (Spec R) := ⟨y⟩
  haveI : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion i
  let sq := primePower_open_square p s i 1
  have hfin : IsFinite (primePower p (i ≫ s) 1) := MorphismProperty.of_isPullback sq hF
  have hflat : Flat (primePower p (i ≫ s) 1) := MorphismProperty.of_isPullback sq hP
  letI := (primePower_finite_flat p s hF hP m).1
  letI := (primePower_finite_flat p s hF hP m).2
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ (primePower_open_square p s i m)]
  exact primePower_rank_affine p (i ≫ s) hfin hflat d
    (fun t => (Scheme.Hom.finrank_of_isPullback _ _ _ _ sq t).trans (hd (i t))) m y

private theorem qPower_eq_primePower {k : Type} [Field k] [Finite k] [CharP k p]
    (f : X ⟶ Spec (.of k)) (e : ℕ) (he : Nat.card k = p ^ e) :
    qPowerFrobenius p (Over.mk f) 1 = primePower p (primeStructure p f) e := by
  apply Scheme.Hom.ext'
  apply LocallyRingedSpace.Hom.ext'
  apply PresheafedSpace.hext
  · rfl
  · apply heq_of_eq
    apply NatTrans.ext
    ext U
    rename_i a
    erw [FiniteFields.Schemes.qPowerFrobenius_app]
    erw [primePower_app]
    rw [pow_one, he]

/-- The degree calculation of Stacks 33.36.10–11 for the literal
base-changed finite-field Frobenius used in the cohomological pullback. -/
theorem _root_.solution {k : Type} [Field k] [Finite k] [CharP k p]
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) (n : ℕ) [SmoothOfRelativeDimension n f]
    [GeometricallyIrreducible f] :
    IsFinite (geomFrob p f) ∧ Flat (geomFrob p f) ∧
      ∀ x : geom f, (geomFrob p f).finrank x = Nat.card k ^ n := by
  letI := Fintype.ofFinite k
  obtain ⟨e, _, he⟩ := FiniteField.card k p
  have hcard : Nat.card k = p ^ (e : ℕ) := by simpa only [Nat.card_eq_fintype_card] using he
  haveI : Smooth f := SmoothOfRelativeDimension.smooth n f
  haveI : IrreducibleSpace Y := GeometricallyIrreducible.irreducibleSpace_of_subsingleton f
  haveI : IsReduced Y := AlgebraicGeometry.isReduced_of_smooth_of_field f
  haveI : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  let F := qPowerFrobenius p (Over.mk f) 1
  have hF : F = primePower p (primeStructure p f) e := qPower_eq_primePower p f e hcard
  obtain ⟨hfin, hflat, hr⟩ := primeFrob_finite_flat_rank p f n
  have hf : IsFinite F ∧ Flat F := by
    rw [hF]
    exact primePower_finite_flat p (primeStructure p f) hfin hflat e
  letI := hf.1
  letI := hf.2
  have sq : IsPullback (pullback.fst f (toBase k)) (geomFrob p f) F
      (pullback.fst f (toBase k)) := by
    refine IsPullback.of_bot ?_ ?_ (.of_hasPullback f (toBase k))
    · rw [geomFrobPow_toSpec, show F ≫ f = f from frob_comp p f 1]
      exact .of_hasPullback f (toBase k)
    · exact (pullback.lift_fst _ _ _).symm
  refine ⟨MorphismProperty.of_isPullback sq hf.1, MorphismProperty.of_isPullback sq hf.2, fun x => ?_⟩
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ sq, hF,
    primePower_rank p (primeStructure p f) hfin hflat _ hr, hcard, ← pow_mul, ← pow_mul, Nat.mul_comm n (e : ℕ)]

end WeilConjectures.Etale.Frobenius

end
