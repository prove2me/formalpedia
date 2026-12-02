-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cyclic_threefold_core
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:11:19.481488+00:00
-- url     : https://prove2.me/submissions/76bd5161-01d9-458a-ab33-468931b21fb6

import Definitions.hex_b0.hex_e3.Def_HodgeComputerFPT_Cyclic_Threefold

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u v

section CoreProofs

private lemma awayι_eq_cast {A : Type u} [CommRing A]
    {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {m : ℕ} (hm : 0 < m)
    {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 m) (h : x = y) :
    Proj.awayι 𝒜 y hy hm =
      Spec.map (CommRingCat.ofHom (awayEquivOfEq (𝒜 := 𝒜) h).toRingHom) ≫
        Proj.awayι 𝒜 x hx hm := by
  subst h; simp [awayEquivOfEq, Spec.map_id]

private lemma projBasicOpenSecEquiv_awayEquivOfEq {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m : ℕ} {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 m) (hm : 0 < m) (hxy : x = y)
    (z : ProjSecAway e₀ x) :
    projBasicOpenSecEquiv e₀ hy hm (awayEquivOfEq (𝒜 := 𝒜) hxy z : ProjSecAway e₀ y) =
      secRes (sProj e₀) (le_of_eq (congrArg (Proj.basicOpen 𝒜) hxy.symm))
        (projBasicOpenSecEquiv e₀ hx hm z) := by
  subst hxy
  change projBasicOpenSecEquiv e₀ hx hm z =
    secRes (sProj e₀) (le_refl _) (projBasicOpenSecEquiv e₀ hx hm z)
  rw [secRes_id]; rfl

private lemma awayι_comp_map_of_eq {A : Type u} [CommRing A] {σA : Type u} [SetLike σA A]
    [AddSubgroupClass σA A] (𝒜 : ℕ → σA) [GradedRing 𝒜]
    (φ : 𝒜 →+*ᵍ 𝒜) (hφ : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {m : ℕ} (hm : 0 < m) {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 m) (hxy : φ x = y) :
    Proj.awayι 𝒜 y hy hm ≫ Proj.map φ hφ =
      Spec.map (CommRingCat.ofHom (awayEquivOfEq (𝒜 := 𝒜) hxy).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ x)) ≫
        Proj.awayι 𝒜 x hx hm := by
  have h := Proj.awayι_comp_map φ hφ hm x hx
  subst hxy
  simpa [awayEquivOfEq, Spec.map_id] using h

private lemma away_cast_map_mk {A : Type u} [CommRing A] {σA : Type u} [SetLike σA A]
    [AddSubgroupClass σA A] (𝒜 : ℕ → σA) [GradedRing 𝒜] (φ : 𝒜 →+*ᵍ 𝒜)
    {d : ℕ} {f y : A} (hf : f ∈ 𝒜 d) (hy : y ∈ 𝒜 d) (hfy : φ f = y)
    {n : ℕ} (a : A) (ha : a ∈ 𝒜 (n • d)) :
    awayEquivOfEq (𝒜 := 𝒜) hfy
      (HomogeneousLocalization.Away.map φ f (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)) =
    HomogeneousLocalization.Away.mk 𝒜 hy n (φ a) (φ.map_mem ha) := by
  subst hfy
  apply HomogeneousLocalization.val_injective
  simp [awayEquivOfEq, HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]

section P3Proofs
variable (R : Type u) [CommRing R]

lemma sigmaP3_comp_sP3 : sigmaP3 R ≫ sP3 R = sP3 R := by
  rw [sP3, sProj]
  let hcover : (P3 R).OpenCover :=
    { I₀ := Fin 4
      X := fun i => Spec (CommRingCat.of (HomogeneousLocalization.Away (P3Grad R) (MvPolynomial.X i)))
      f := fun i => Proj.awayι (P3Grad R) (MvPolynomial.X i) (mem_P3Grad_X R i) Nat.zero_lt_one
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, fun i => Proj.instIsOpenImmersionAwayι (P3Grad R) (MvPolynomial.X i)
          (mem_P3Grad_X R i) Nat.zero_lt_one⟩
        have hx : x ∈ ⨆ i : Fin 4, p3Open R i := by rw [iSup_p3Open_eq_top R]; trivial
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
        have hrange : (Proj.awayι (P3Grad R) (MvPolynomial.X i) (mem_P3Grad_X R i) Nat.zero_lt_one).opensRange =
            p3Open R i := Proj.opensRange_awayι (P3Grad R) _ _ _
        rw [← hrange] at hi
        exact ⟨i, hi⟩ }
  apply hcover.hom_ext
  intro (i : Fin 4)
  change Proj.awayι (P3Grad R) (MvPolynomial.X i) (mem_P3Grad_X R i) Nat.zero_lt_one ≫
      (sigmaP3 R ≫ Proj.toSpecZero (P3Grad R) ≫ Spec.map (CommRingCat.ofHom (p3ZeroEquiv R).toRingHom)) =
    Proj.awayι (P3Grad R) (MvPolynomial.X i) (mem_P3Grad_X R i) Nat.zero_lt_one ≫
      (Proj.toSpecZero (P3Grad R) ≫ Spec.map (CommRingCat.ofHom (p3ZeroEquiv R).toRingHom))
  have hsym : sigmaP3Graded R (sigmaP3Graded R (MvPolynomial.X i)) = MvPolynomial.X i :=
    (sigmaP3Poly R).left_inv (MvPolynomial.X i)
  have hL := awayι_comp_map_of_eq (P3Grad R) (sigmaP3Graded R)
    (irrelevant_le_map_of_graded_bij (sigmaP3Graded R) (sigmaP3Graded_bijective R))
    Nat.zero_lt_one ((sigmaP3Graded R).map_mem (mem_P3Grad_X R i)) (mem_P3Grad_X R i) hsym
  rw [← Category.assoc, sigmaP3, hL, Category.assoc, Category.assoc,
      Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  change (awayEquivOfEq (𝒜 := P3Grad R) hsym).toRingHom
    (HomogeneousLocalization.Away.map (sigmaP3Graded R) (sigmaP3Graded R (MvPolynomial.X i))
      (HomogeneousLocalization.fromZeroRingHom (P3Grad R)
        (Submonoid.powers (sigmaP3Graded R (MvPolynomial.X i))) (p3ZeroEquiv R c))) =
    HomogeneousLocalization.fromZeroRingHom (P3Grad R) (Submonoid.powers (MvPolynomial.X i)) (p3ZeroEquiv R c)
  have hmap : HomogeneousLocalization.Away.map (sigmaP3Graded R) (sigmaP3Graded R (MvPolynomial.X i))
      (HomogeneousLocalization.fromZeroRingHom (P3Grad R)
        (Submonoid.powers (sigmaP3Graded R (MvPolynomial.X i))) (p3ZeroEquiv R c)) =
      HomogeneousLocalization.fromZeroRingHom (P3Grad R)
        (Submonoid.powers (sigmaP3Graded R (sigmaP3Graded R (MvPolynomial.X i)))) (p3ZeroEquiv R c) := by
    apply HomogeneousLocalization.val_injective
    change (HomogeneousLocalization.map (sigmaP3Graded R) _
      (HomogeneousLocalization.mk ⟨0, p3ZeroEquiv R c, 1, one_mem _⟩)).val =
      (HomogeneousLocalization.mk ⟨0, p3ZeroEquiv R c, 1, one_mem _⟩).val
    rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
    have hC : sigmaP3Graded R (p3ZeroEquiv R c : MvPolynomial (Fin 4) R) = (p3ZeroEquiv R c : MvPolynomial (Fin 4) R) := by
      change sigmaP3Poly R (algebraMap R _ c) = MvPolynomial.C c
      rw [AlgEquiv.commutes]; rfl
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    have h1 : ((1 : P3Grad R 0) : MvPolynomial (Fin 4) R) = 1 := rfl
    simp only [OneMemClass.coe_one, one_mul, h1, map_one, hC]
  have hcast : ∀ {a b : MvPolynomial (Fin 4) R} (hab : a = b),
      (awayEquivOfEq (𝒜 := P3Grad R) hab).toRingHom
        (HomogeneousLocalization.fromZeroRingHom (P3Grad R) (Submonoid.powers a) (p3ZeroEquiv R c)) =
      HomogeneousLocalization.fromZeroRingHom (P3Grad R) (Submonoid.powers b) (p3ZeroEquiv R c) := by
    intro a b hab; subst hab; rfl
  rw [hmap, hcast hsym]

end P3Proofs

section ThreefoldCoreProofs

variable (K : Type u) [Field K] [CharZero K]
variable (H : MvPolynomial (Fin 4) K) (hH : H.IsHomogeneous 6)

omit [CharZero K] in
private lemma ofBase_homog_mem_of_X_mem (I : Ideal (CubicExt (A := MvPolynomial (Fin 4) K) H))
    (hX : ∀ i : Fin 4, CubicExt.ofBase (K := K) (h := H) (MvPolynomial.X i) ∈ I)
    {d : ℕ} (hd : 0 < d) (p : MvPolynomial (Fin 4) K) (hp : p.IsHomogeneous d) :
    CubicExt.ofBase (K := K) (h := H) p ∈ I := by
  rw [p.as_sum, map_sum]
  refine Ideal.sum_mem I fun m hm => ?_
  have hm_deg := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum] at hm_deg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hm_deg
  have hne : m ≠ 0 := fun h0 => by rw [h0] at hm_deg; simp at hm_deg; omega
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, m i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hji : i = j
    · subst hji; simp only [↓reduceIte]; omega
    · simp only [hji, ↓reduceIte, tsub_zero, add_zero]
  have hm_split : MvPolynomial.monomial m (p.coeff m) =
      MvPolynomial.monomial (m - Finsupp.single i 1) (p.coeff m) * MvPolynomial.X i := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hadd]
  rw [hm_split, map_mul]
  exact Ideal.mul_mem_left I _ (hX i)

private lemma irrelevant_le_of_mem_X_and_u
    (I : Ideal (CubicExt (A := MvPolynomial (Fin 4) K) H))
    (hX : ∀ i : Fin 4, CubicExt.ofBase (K := K) (h := H) (MvPolynomial.X i) ∈ I)
    (hu : CubicExt.uElem (h := H) ∈ I) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    (HomogeneousIdeal.irrelevant (cyclicGrading K H)).toIdeal ≤ I := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  classical
  intro x hx
  have h0 : (DirectSum.decompose (cyclicGrading K H) x 0 : CubicExt H) = 0 := by
    have := (HomogeneousIdeal.mem_irrelevant_iff (cyclicGrading K H) x).mp hx
    simpa [GradedRing.proj_apply] using this
  have hx_sum : x = ∑ d ∈ (DirectSum.decompose (cyclicGrading K H) x).support,
      (DirectSum.decompose (cyclicGrading K H) x d : CubicExt H) :=
    (DirectSum.sum_support_decompose (cyclicGrading K H) x).symm
  rw [hx_sum]
  refine Ideal.sum_mem I fun d hd => ?_
  have hd_pos : 0 < d := by
    by_contra h0'; have hd0 : d = 0 := by omega
    subst hd0
    exact (DFinsupp.mem_support_iff.mp hd) (Subtype.ext h0)
  let y : CubicExt H := (DirectSum.decompose (cyclicGrading K H) x d : CubicExt H)
  have hy_mem : y ∈ cyclicGrading K H d := (DirectSum.decompose (cyclicGrading K H) x d).2
  have hy_decomp : y = CubicExt.ofBase (K := K) (h := H) y.p0 +
      CubicExt.ofBase (K := K) (h := H) y.p1 * CubicExt.uElem +
      CubicExt.ofBase (K := K) (h := H) y.p2 * CubicExt.uElem ^ 2 := by
    apply CubicExt.ext <;> simp [CubicExt.ofBase, CubicExt.uElem, pow_two,
      CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2]
  change y ∈ I
  rw [hy_decomp]
  refine Ideal.add_mem I (Ideal.add_mem I ?_ ?_) ?_
  · exact ofBase_homog_mem_of_X_mem K H I hX hd_pos y.p0 hy_mem.1
  · exact Ideal.mul_mem_left I _ hu
  · rw [pow_two, ← mul_assoc]; exact Ideal.mul_mem_left I _ hu

lemma iSup_tkOpen4_eq_top : ⨆ i : Fin 4, tkOpen4 K H hH i = ⊤ := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  by_contra hnot
  push Not at hnot
  have hX : ∀ i : Fin 4, CubicExt.ofBase (K := K) (h := H) (MvPolynomial.X i) ∈ x.asHomogeneousIdeal.toIdeal := by
    intro i
    change CubicExt.ofBase (K := K) (h := H) (MvPolynomial.X i) ∈ x.asHomogeneousIdeal
    by_contra hnot'
    exact hnot i (by simpa [tkOpen4, Proj.mem_basicOpen, ofBaseGraded, CubicExt.ofBase] using hnot')
  have hH_mem : CubicExt.ofBase (K := K) (h := H) H ∈ x.asHomogeneousIdeal.toIdeal :=
    ofBase_homog_mem_of_X_mem K H x.asHomogeneousIdeal.toIdeal hX (by omega) H hH
  have hu3 : (CubicExt.uElem (h := H)) ^ 3 ∈ x.asHomogeneousIdeal.toIdeal := by
    rw [CubicExt.uElem_cube]
    exact neg_mem hH_mem
  have hu : CubicExt.uElem (h := H) ∈ x.asHomogeneousIdeal.toIdeal :=
    x.isPrime.mem_of_pow_mem 3 hu3
  exact x.not_irrelevant_le (irrelevant_le_of_mem_X_and_u K H hH x.asHomogeneousIdeal.toIdeal hX hu)

lemma piTK_glue_compat (i j : Fin 4) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    Limits.pullback.fst
        (Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
          (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) Nat.zero_lt_one)
        (Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X j))
          (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K j)) Nat.zero_lt_one) ≫
      (Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i))) ≫
        Proj.awayι (P3Grad K) (MvPolynomial.X i) (mem_P3Grad_X K i) Nat.zero_lt_one) =
    Limits.pullback.snd
        (Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X i))
          (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) Nat.zero_lt_one)
        (Proj.awayι (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X j))
          (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K j)) Nat.zero_lt_one) ≫
      (Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X j))) ≫
        Proj.awayι (P3Grad K) (MvPolynomial.X j) (mem_P3Grad_X K j) Nat.zero_lt_one) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  let iso := Proj.pullbackAwayιIso (cyclicGrading K H)
    (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) Nat.zero_lt_one
    (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K j)) Nat.zero_lt_one rfl
  change Limits.pullback.fst (Proj.awayι (cyclicGrading K H) _ _ _) (Proj.awayι (cyclicGrading K H) _ _ _) ≫ _ =
    Limits.pullback.snd (Proj.awayι (cyclicGrading K H) _ _ _) (Proj.awayι (cyclicGrading K H) _ _ _) ≫ _
  rw [← cancel_epi iso.inv,
      Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  let gL : HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * MvPolynomial.X j) →+*
      HomogeneousLocalization.Away (cyclicGrading K H)
        (ofBaseGraded K H (MvPolynomial.X i) * ofBaseGraded K H (MvPolynomial.X j)) :=
    (awayEquivOfEq (𝒜 := cyclicGrading K H)
      (map_mul (ofBaseGraded K H) (MvPolynomial.X i) (MvPolynomial.X j))).toRingHom.comp
      (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i * MvPolynomial.X j))
  have hL : CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)) ≫
      CommRingCat.ofHom (HomogeneousLocalization.awayMap (cyclicGrading K H)
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K j)) rfl) =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap (P3Grad K)
        (mem_P3Grad_X K j) rfl) ≫
      CommRingCat.ofHom gL := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (P3Grad K) (mem_P3Grad_X K i)
    apply HomogeneousLocalization.val_injective
    have hmul_eq : ofBaseGraded K H (MvPolynomial.X i * MvPolynomial.X j) =
        ofBaseGraded K H (MvPolynomial.X i) * ofBaseGraded K H (MvPolynomial.X j) :=
      map_mul (ofBaseGraded K H) _ _
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, gL]
    rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
        HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.map_mk]
    have hcast_mk : ∀ {x y : CubicExt H} (hxy : x = y) {m : ℕ} (hx : x ∈ cyclicGrading K H m)
        (hy : y ∈ cyclicGrading K H m) (k : ℕ) (b : CubicExt H) (hb : b ∈ cyclicGrading K H (k • m)),
        (awayEquivOfEq (𝒜 := cyclicGrading K H) hxy).toRingHom (HomogeneousLocalization.Away.mk (cyclicGrading K H) hx k b hb) =
          HomogeneousLocalization.Away.mk (cyclicGrading K H) hy k b hb := by
      intro x y hxy; subst hxy; intro _ _ _ _ _ _; rfl
    rw [hcast_mk hmul_eq
          ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) (mem_P3Grad_X K j)))
          (SetLike.mul_mem_graded (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
            (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K j))),
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
    simp only [map_mul, map_pow]
  have hR : CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X j)) ≫
      CommRingCat.ofHom (HomogeneousLocalization.awayMap (cyclicGrading K H)
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) (mul_comm _ _)) =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap (P3Grad K)
        (mem_P3Grad_X K i) (mul_comm _ _)) ≫
      CommRingCat.ofHom gL := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (P3Grad K) (mem_P3Grad_X K j)
    apply HomogeneousLocalization.val_injective
    have hmul_eq : ofBaseGraded K H (MvPolynomial.X i * MvPolynomial.X j) =
        ofBaseGraded K H (MvPolynomial.X i) * ofBaseGraded K H (MvPolynomial.X j) :=
      map_mul (ofBaseGraded K H) _ _
    have hcast_mk : ∀ {x y : CubicExt H} (hxy : x = y) {m : ℕ} (hx : x ∈ cyclicGrading K H m)
        (hy : y ∈ cyclicGrading K H m) (k : ℕ) (b : CubicExt H) (hb : b ∈ cyclicGrading K H (k • m)),
        (awayEquivOfEq (𝒜 := cyclicGrading K H) hxy).toRingHom (HomogeneousLocalization.Away.mk (cyclicGrading K H) hx k b hb) =
          HomogeneousLocalization.Away.mk (cyclicGrading K H) hy k b hb := by
      intro x y hxy; subst hxy; intro _ _ _ _ _ _; rfl
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, gL]
    rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
        HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.map_mk,
        hcast_mk hmul_eq
          ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K i) (mem_P3Grad_X K j)))
          (SetLike.mul_mem_graded (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i))
            (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K j))),
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
    simp only [map_mul, map_pow]
  change Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X i)) ≫
      CommRingCat.ofHom (HomogeneousLocalization.awayMap (cyclicGrading K H)
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K j)) rfl)) ≫ _ =
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (ofBaseGraded K H) (MvPolynomial.X j)) ≫
      CommRingCat.ofHom (HomogeneousLocalization.awayMap (cyclicGrading K H)
        (ofBase_mem_cyclicGrading K H (mem_P3Grad_X K i)) (mul_comm _ _))) ≫ _
  rw [hL, hR, Spec.map_comp_assoc, Spec.map_comp_assoc,
      Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

lemma omegaTK_pow_three (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    omegaTK K H hH ζ hζ ≫ omegaTK K H hH ζ hζ ≫ omegaTK K H hH ζ hζ =
      𝟙 (CyclicThreefold K H hH) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hζ3 := zeta_cube hζ
  have hcomp : (omegaGraded K H ζ hζ).comp ((omegaGraded K H ζ hζ).comp (omegaGraded K H ζ hζ)) =
      GradedRingHom.id (cyclicGrading K H) := by
    apply GradedRingHom.ext; intro x
    apply CubicExt.ext
    · rfl
    · change ζ • (ζ • (ζ • x.p1)) = x.p1
      rw [smul_smul, smul_smul, show ζ * ζ * ζ = ζ ^ 3 by ring, hζ3, one_smul]
    · change ζ ^ 2 • (ζ ^ 2 • (ζ ^ 2 • x.p2)) = x.p2
      rw [smul_smul, smul_smul, show ζ ^ 2 * ζ ^ 2 * ζ ^ 2 = (ζ ^ 3) ^ 2 by ring, hζ3, one_pow, one_smul]
  rw [omegaTK, ← Proj.map_comp, ← Proj.map_comp]
  have hcongr : ∀ {f g : cyclicGrading K H →+*ᵍ cyclicGrading K H} (h : f = g) hf hg,
      Proj.map f hf = Proj.map g hg := by intro f g h hf hg; subst h; rfl
  exact (hcongr hcomp _ _).trans Proj.map_id

lemma sigmaTK_sq (hσH : sigmaP3Poly K H = H) :
    sigmaTK K H hH hσH ≫ sigmaTK K H hH hσH = 𝟙 (CyclicThreefold K H hH) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hcomp : (sigmaGraded K H hσH).comp (sigmaGraded K H hσH) = GradedRingHom.id (cyclicGrading K H) := by
    apply GradedRingHom.ext; intro x
    exact (sigmaCubicAut K H hσH).left_inv x
  rw [sigmaTK, ← Proj.map_comp]
  have hcongr : ∀ {f g : cyclicGrading K H →+*ᵍ cyclicGrading K H} (h : f = g) hf hg,
      Proj.map f hf = Proj.map g hg := by intro f g h hf hg; subst h; rfl
  exact (hcongr hcomp _ _).trans Proj.map_id

lemma omegaTK_comm_sigmaTK (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (hσH : sigmaP3Poly K H = H) :
    omegaTK K H hH ζ hζ ≫ sigmaTK K H hH hσH = sigmaTK K H hH hσH ≫ omegaTK K H hH ζ hζ := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hcomp : (omegaGraded K H ζ hζ).comp (sigmaGraded K H hσH) =
      (sigmaGraded K H hσH).comp (omegaGraded K H ζ hζ) := by
    apply GradedRingHom.ext; intro x
    apply CubicExt.ext
    · rfl
    · exact (map_smul (sigmaP3Poly K) ζ x.p1).symm
    · exact (map_smul (sigmaP3Poly K) (ζ ^ 2) x.p2).symm
  rw [omegaTK, sigmaTK, ← Proj.map_comp, ← Proj.map_comp]
  have hcongr : ∀ {f g : cyclicGrading K H →+*ᵍ cyclicGrading K H} (h : f = g) hf hg,
      Proj.map f hf = Proj.map g hg := by intro f g h hf hg; subst h; rfl
  exact hcongr hcomp _ _

lemma uInAway_cube (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    (uInAway K H hH i G hG) ^ 3 =
      -(projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H)
        (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) (hInAway K H hH i G hG)) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  apply HomogeneousLocalization.val_injective
  rw [ProjSecAway.val_pow, ProjSecAway.val_neg]
  dsimp only [uInAway, hInAway]
  rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk,
      Localization.mk_pow, Localization.neg_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow,
    map_mul, map_pow, mul_pow, CubicExt.uElem_cube]
  rw [show algebraMap (MvPolynomial (Fin 4) K) (CubicExt H) H = ofBaseGraded K H H from rfl]
  ring

end ThreefoldCoreProofs

section SmoothCoverCoreProofs

variable {K : Type u} [Field K] [CharZero K]
variable {H : MvPolynomial (Fin 4) K}

omit [CharZero K] in
lemma pderiv_isHomog_five (hH : H.IsHomogeneous 6) (j : Fin 4) :
    (MvPolynomial.pderiv j H).IsHomogeneous 5 := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : H.coeff (m + Finsupp.single j 1) ≠ 0 := by
    intro h0; simp [h0] at hm
  have h6 := hH hne
  rw [Finsupp.weight_apply, Finsupp.sum] at h6 ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h6 ⊢
  have hsum : ∑ i ∈ (m + Finsupp.single j 1).support, (m + Finsupp.single j 1 : Fin 4 →₀ ℕ) i =
      (∑ i ∈ m.support, m i) + 1 := by
    have hfin : ∀ s : Fin 4 →₀ ℕ, ∑ i ∈ s.support, s i = ∑ i : Fin 4, s i := fun s =>
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
    rw [hfin, hfin]
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
    simp
  omega

/-- Euler's identity for homogeneous polynomials in `K[x₀, x₁, x₂, x₃]`. -/
lemma euler_identity_poly {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d) :
    ∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.pderiv k P = (d : K) • P := by
  ext m
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  have hterm : ∀ k : Fin 4,
      (MvPolynomial.X k * MvPolynomial.pderiv k P).coeff m = (m k : K) * P.coeff m := fun k => by
    rw [MvPolynomial.coeff_X_mul']
    split_ifs with hmk
    · have hm_pos : 1 ≤ m k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmk)
      rw [MvPolynomial.coeff_pderiv]
      have hadd : m - Finsupp.single k 1 + Finsupp.single k 1 = m := by
        ext j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte]; omega
        · simp only [hkj, ↓reduceIte, tsub_zero, add_zero]
      rw [hadd]
      have hm1 : (m - Finsupp.single k 1 : Fin 4 →₀ ℕ) k + 1 = m k := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [show (((m - Finsupp.single k 1 : Fin 4 →₀ ℕ) k : K) + 1) =
            ((((m - Finsupp.single k 1 : Fin 4 →₀ ℕ) k + 1 : ℕ) : K)) by push_cast; rfl,
          hm1, mul_comm]
    · have hm0 : m k = 0 := Finsupp.notMem_support_iff.mp hmk
      simp [hm0]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hPm : P.coeff m = 0
  · simp [hPm]
  · have hdeg := hP hPm
    rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have hsum : ∑ k : Fin 4, m k = d := by
      rw [← hdeg]
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => Finsupp.notMem_support_iff.mp hk)
    rw [← Nat.cast_sum, hsum]

omit [CharZero K] in
lemma w16Factor_mem (hH : H.IsHomogeneous 6) (p : Fin 4 × Fin 4) :
    w16Factor H p ∈ P3Grad K (w16FactorDeg p) := by
  unfold w16Factor w16FactorDeg
  split_ifs
  · exact hH
  · exact pderiv_isHomog_five hH p.2

omit [CharZero K] in
lemma w16Poly_mem (hH : H.IsHomogeneous 6) (a : Fin 16) :
    w16Poly H a ∈ P3Grad K (w16PolyDeg a) :=
  SetLike.mul_mem_graded (mem_P3Grad_X K (w16Pair a).1)
    (w16Factor_mem hH (w16Pair a))

lemma smoothCover16_covers (hS : SmoothSextic K H) :
    (⨆ a : Fin 16, Proj.basicOpen (P3Grad K) (w16Poly H a)) = ⊤ := by
  refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
  by_contra hnot
  push Not at hnot
  have hx_cov : x ∈ ⨆ i : Fin 4, p3Open K i := by rw [iSup_p3Open_eq_top K]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx_cov
  have hi_not : MvPolynomial.X i ∉ x.asHomogeneousIdeal.toIdeal := by
    simpa [p3Open, Proj.mem_basicOpen] using hi
  have hfactor_mem : ∀ j : Fin 4, w16Factor H (i, j) ∈ x.asHomogeneousIdeal.toIdeal := by
    intro j
    have ha := hnot (finProdFinEquiv (m := 4) (n := 4) (i, j))
    simp only [Proj.mem_basicOpen, not_not, w16Poly, w16Pair, Equiv.symm_apply_apply] at ha
    exact (x.isPrime.mem_or_mem ha).resolve_left hi_not
  have hH_mem : H ∈ x.asHomogeneousIdeal.toIdeal := by
    simpa [w16Factor] using hfactor_mem i
  have hpd_ne : ∀ j : Fin 4, j ≠ i → MvPolynomial.pderiv j H ∈ x.asHomogeneousIdeal.toIdeal := by
    intro j hji
    have h := hfactor_mem j
    simpa [w16Factor, Ne.symm hji] using h
  have hpd_i : MvPolynomial.pderiv i H ∈ x.asHomogeneousIdeal.toIdeal := by
    have heul := euler_identity_poly H hS.isHomog
    have hsum_mem : ∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.pderiv k H ∈
        x.asHomogeneousIdeal.toIdeal := by
      rw [heul, MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ hH_mem
    have hrest_mem : ∑ k ∈ Finset.univ.erase i, MvPolynomial.X k * MvPolynomial.pderiv k H ∈
        x.asHomogeneousIdeal.toIdeal :=
      Ideal.sum_mem _ fun k hk =>
        Ideal.mul_mem_left _ _ (hpd_ne k (Finset.ne_of_mem_erase hk))
    have hXi_pd : MvPolynomial.X i * MvPolynomial.pderiv i H ∈ x.asHomogeneousIdeal.toIdeal := by
      have hsplit : ∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.pderiv k H =
          MvPolynomial.X i * MvPolynomial.pderiv i H +
            ∑ k ∈ Finset.univ.erase i, MvPolynomial.X k * MvPolynomial.pderiv k H :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
      have hsub := Ideal.sub_mem _ hsum_mem hrest_mem
      rw [hsplit, add_sub_cancel_right] at hsub
      exact hsub
    exact (x.isPrime.mem_or_mem hXi_pd).resolve_left hi_not
  have hspan : Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H) ≤
      x.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hji : j = i
    · subst hji; exact hpd_i
    · exact hpd_ne j hji
  obtain ⟨D, hD⟩ := hS.jac_irrel
  exact hi_not (x.isPrime.mem_of_pow_mem D (hspan (hD i)))

section ReynoldsCoreProofs
variable {C : KComplex.{u, v} K}

lemma reynoldsProj_mem_eigen (ω : KChainMap C C) (hω3 : ω.comp (ω.comp ω) = KChainMap.id C)
    (μ : K) (hμ3 : μ ^ 3 = 1) (n : ℤ) (x : C.obj n) :
    (reynoldsProj ω μ).f n x ∈ eigenSubmodule C ω μ n := by
  rw [mem_eigenSubmodule_iff, reynoldsProj_apply, map_smul, map_add, map_add, map_smul, map_smul]
  have h3 : ω.f n (ω.f n (ω.f n x)) = x := by
    have h := LinearMap.congr_fun (congrArg (fun φ => φ.f n) hω3) x
    simpa [KChainMap.comp, KChainMap.id] using h
  rw [h3]
  simp only [smul_add, smul_smul]
  rw [show μ * (3 : K)⁻¹ = (3 : K)⁻¹ * μ by ring,
      show μ * ((3 : K)⁻¹ * μ ^ 2) = (3 : K)⁻¹ * μ ^ 3 by ring, hμ3, mul_one,
      show μ * ((3 : K)⁻¹ * μ) = (3 : K)⁻¹ * μ ^ 2 by ring]
  abel

lemma reynoldsProj_fix_eigen (ω : KChainMap C C) (_hω3 : ω.comp (ω.comp ω) = KChainMap.id C)
    (μ : K) (hμ3 : μ ^ 3 = 1) (n : ℤ) (x : eigenSubmodule C ω μ n) :
    (reynoldsProj ω μ).f n x.1 = x.1 := by
  have hx1 : ω.f n x.1 = μ • x.1 := (mem_eigenSubmodule_iff C ω μ n x.1).mp x.2
  have hx2 : ω.f n (ω.f n x.1) = μ ^ 2 • x.1 := by rw [hx1, map_smul, hx1, smul_smul, sq]
  change (3 : K)⁻¹ • (x.1 + μ ^ 2 • ω.f n x.1 + μ • ω.f n (ω.f n x.1)) = x.1
  rw [hx2, hx1, smul_smul, smul_smul, show μ ^ 2 * μ = μ ^ 3 by ring, show μ * μ ^ 2 = μ ^ 3 by ring,
      hμ3, one_smul]
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hsum : x.1 + x.1 + x.1 = (3 : K) • x.1 := by
    rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  rw [hsum, smul_smul, inv_mul_cancel₀ h3, one_smul]

end ReynoldsCoreProofs

end SmoothCoverCoreProofs

end CoreProofs

end FptCyclicHomotopy

end

universe u v

theorem solution : FptCyclicHomotopy.CyclicThreefoldCoreProp.{u, v} where
  sigmaP3_comp_sP3 := @FptCyclicHomotopy.sigmaP3_comp_sP3.{u}
  iSup_tkOpen4_eq_top := @FptCyclicHomotopy.iSup_tkOpen4_eq_top.{u}
  piTK_glue_compat := @FptCyclicHomotopy.piTK_glue_compat.{u}
  omegaTK_pow_three := @FptCyclicHomotopy.omegaTK_pow_three.{u}
  sigmaTK_sq := @FptCyclicHomotopy.sigmaTK_sq.{u}
  omegaTK_comm_sigmaTK := @FptCyclicHomotopy.omegaTK_comm_sigmaTK.{u}
  uInAway_cube := @FptCyclicHomotopy.uInAway_cube.{u}
  pderiv_isHomog_five := fun {_K} _ _ => FptCyclicHomotopy.pderiv_isHomog_five.{u}
  euler_identity_poly := @FptCyclicHomotopy.euler_identity_poly.{u}
  smoothCover16_covers := @FptCyclicHomotopy.smoothCover16_covers.{u}
  reynoldsProj_mem_eigen := @FptCyclicHomotopy.reynoldsProj_mem_eigen.{u, v}
  reynoldsToEigen_comp_incl := @FptCyclicHomotopy.reynoldsProj_fix_eigen.{u, v}
