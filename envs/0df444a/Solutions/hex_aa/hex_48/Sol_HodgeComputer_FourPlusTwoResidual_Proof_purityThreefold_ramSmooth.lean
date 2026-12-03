-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramSmooth
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:59:03.267948+00:00
-- url     : https://prove2.me/submissions/ba9bfa98-d8b4-479b-a732-743bd842a07b

import Definitions.hex_c9.hex_8a.Def_HodgeComputerFPT_PurityThreefold_RamBaseAPI
import Theorems.hex_12.hex_26.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityThreefold_ramLevel2b

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section RamSmoothProof

variable {K : Type u} [Field K] [CharZero K]

private theorem specSupportVanishes_ramified {h f g : Poly3 K}
    (hfg : IsRelPrime f g) (hhg : IsRelPrime h g) :
    let R₂ := Localization.Away (CyclicAffine3.ofBase (h := h) h.derivative)
    SpecSupportVanishes K R₂
      ![awayMap (CyclicAffine3.ofBase (h := h) h.derivative) (CyclicAffine3.ofBase (h * f)),
        awayMap (CyclicAffine3.ofBase (h := h) h.derivative) (CyclicAffine3.ofBase g)] 4 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_ramLevel2b.{u}).specSupportVanishes_ramified hfg hhg

def poly3Perm (σ : Fin 3 ≃ Fin 3) : Poly3 K ≃ₐ[K] Poly3 K :=
  ((mvPoly3Equiv K).symm.trans (MvPolynomial.renameEquiv K σ)).trans (mvPoly3Equiv K)

/-- `K`-algebra isomorphism `CyclicAffine3 K h ≃ₐ[K] CyclicAffine3 K (poly3Perm σ h)`. -/
def cyclicAffine3Perm (σ : Fin 3 ≃ Fin 3) (h : Poly3 K) :
    CyclicAffine3 K h ≃ₐ[K] CyclicAffine3 K (poly3Perm σ h) where
  toFun x := ⟨poly3Perm σ x.p0, poly3Perm σ x.p1, poly3Perm σ x.p2⟩
  invFun y := ⟨(poly3Perm σ).symm y.p0, (poly3Perm σ).symm y.p1, (poly3Perm σ).symm y.p2⟩
  left_inv x := by apply CyclicAffine3.ext <;> exact (poly3Perm σ).symm_apply_apply _
  right_inv y := by apply CyclicAffine3.ext <;> exact (poly3Perm σ).apply_symm_apply _
  map_mul' x y := by
    have hsub : ∀ p q : Poly3 K, poly3Perm σ (p - q) = poly3Perm σ p - poly3Perm σ q := fun p q => by
      have hpq : p - q = p + -q := sub_eq_add_neg p q
      have hnq : poly3Perm σ (-q) + poly3Perm σ q = 0 := by
        rw [← map_add, show -q + q = 0 by ring, map_zero]
      have hneg : poly3Perm σ (-q) = -(poly3Perm σ q) := by
        calc poly3Perm σ (-q) = (poly3Perm σ (-q) + poly3Perm σ q) - poly3Perm σ q := by ring
          _ = 0 - poly3Perm σ q := congrArg (· - _) hnq
          _ = -(poly3Perm σ q) := by ring
      have hsub' : poly3Perm σ p - poly3Perm σ q = poly3Perm σ p + -(poly3Perm σ q) := by ring
      rw [hpq, map_add, hneg, ← hsub']
    apply CyclicAffine3.ext <;>
      simp [CyclicAffine3.mul_p0, CyclicAffine3.mul_p1, CyclicAffine3.mul_p2, hsub, map_add, map_mul]
  map_add' x y := by apply CyclicAffine3.ext <;> simp
  commutes' c := by
    apply CyclicAffine3.ext
    · exact (poly3Perm σ).commutes c
    · exact map_zero (poly3Perm σ)
    · exact map_zero (poly3Perm σ)

omit [CharZero K] in
lemma isRelPrime_algEquiv {R A B : Type u} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {a b : A} (hab : IsRelPrime a b) :
    IsRelPrime (e a) (e b) := by
  intro d hda hdb
  have hda' : e.symm d ∣ a := by
    obtain ⟨q, hq⟩ := hda
    exact ⟨e.symm q, by rw [← map_mul, ← hq, e.symm_apply_apply]⟩
  have hdb' : e.symm d ∣ b := by
    obtain ⟨q, hq⟩ := hdb
    exact ⟨e.symm q, by rw [← map_mul, ← hq, e.symm_apply_apply]⟩
  have hu := (hab hda' hdb').map e.toRingHom
  change IsUnit (e (e.symm d)) at hu
  rwa [e.apply_symm_apply] at hu

omit [CharZero K] in
lemma poly3Perm_pderiv2_swap (r : Fin 3) (h : MvPolynomial (Fin 3) K) :
    (poly3Perm (Equiv.swap r 2) (mvPoly3Equiv K h)).derivative =
      poly3Perm (Equiv.swap r 2) (mvPoly3Equiv K (MvPolynomial.pderiv r h)) := by
  rw [← poly3PDeriv_two_eq]
  change mvPoly3Equiv K (MvPolynomial.pderiv 2
      ((mvPoly3Equiv K).symm (mvPoly3Equiv K (MvPolynomial.rename (Equiv.swap r 2)
        ((mvPoly3Equiv K).symm (mvPoly3Equiv K h)))))) =
    mvPoly3Equiv K (MvPolynomial.rename (Equiv.swap r 2)
      ((mvPoly3Equiv K).symm (mvPoly3Equiv K (MvPolynomial.pderiv r h))))
  simp only [AlgEquiv.symm_apply_apply]
  congr 1
  have hren := MvPolynomial.pderiv_rename (Equiv.swap r 2).injective r h
  rwa [Equiv.swap_apply_left] at hren

/-- Ramified chart purity on `D(∂_r h)` for any coordinate `r : Fin 3` via `Equiv.swap r 2`. -/
private lemma specSupportVanishes_ramified_coord (r : Fin 3)
    {h f g : MvPolynomial (Fin 3) K} (hfg : IsRelPrime f g) (hhg : IsRelPrime h g) :
    let h3 := mvPoly3Equiv K h
    let dr : CyclicAffine3 K h3 := CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv r h))
    SpecSupportVanishes K (Localization.Away dr)
      (awayMap dr ∘ ![CyclicAffine3.ofBase (h3 * mvPoly3Equiv K f),
        CyclicAffine3.ofBase (mvPoly3Equiv K g)]) 4 := by
  dsimp only
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap r 2
  let h3 := mvPoly3Equiv K h
  let f3 := mvPoly3Equiv K f
  let g3 := mvPoly3Equiv K g
  let dr : CyclicAffine3 K h3 := CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv r h))
  let h' : Poly3 K := poly3Perm σ h3
  let f' : Poly3 K := poly3Perm σ f3
  let g' : Poly3 K := poly3Perm σ g3
  let d2 : CyclicAffine3 K h' := CyclicAffine3.ofBase h'.derivative
  let eC : CyclicAffine3 K h' ≃ₐ[K] CyclicAffine3 K h3 := (cyclicAffine3Perm σ h3).symm
  have heC_d2 : eC d2 = dr := by
    apply CyclicAffine3.ext
    · change (poly3Perm σ).symm h'.derivative = mvPoly3Equiv K (MvPolynomial.pderiv r h)
      rw [show h'.derivative = poly3Perm σ (mvPoly3Equiv K (MvPolynomial.pderiv r h)) from
        poly3Perm_pderiv2_swap r h, (poly3Perm σ).symm_apply_apply]
    · simp [eC, cyclicAffine3Perm, d2, dr]
    · simp [eC, cyclicAffine3Perm, d2, dr]
  have heC_ofBase : ∀ q : Poly3 K, eC (CyclicAffine3.ofBase (poly3Perm σ q)) =
      CyclicAffine3.ofBase q := fun q => by
    apply CyclicAffine3.ext
    · exact (poly3Perm σ).symm_apply_apply q
    · simp [eC, cyclicAffine3Perm]
    · simp [eC, cyclicAffine3Perm]
  have hto_u : IsUnit ((awayMap dr).comp eC.toRingHom d2) := by
    change IsUnit (awayMap dr (eC d2))
    rw [heC_d2]; exact IsLocalization.Away.algebraMap_isUnit dr
  have hinv_u : IsUnit ((awayMap d2).comp eC.symm.toRingHom dr) := by
    change IsUnit (awayMap d2 (eC.symm dr))
    rw [← heC_d2, eC.symm_apply_apply]; exact IsLocalization.Away.algebraMap_isUnit d2
  let toLoc : Localization.Away d2 →+* Localization.Away dr :=
    IsLocalization.Away.lift d2 hto_u
  let invLoc : Localization.Away dr →+* Localization.Away d2 :=
    IsLocalization.Away.lift dr hinv_u
  have hleft : ∀ z : Localization.Away d2, invLoc (toLoc z) = z := fun z => by
    have hcomp : invLoc.comp toLoc = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers d2)
      ext x
      change invLoc (toLoc (awayMap d2 x)) = awayMap d2 x
      have h1 : toLoc (awayMap d2 x) = awayMap dr (eC x) :=
        IsLocalization.Away.lift_eq d2 hto_u x
      have h2 : invLoc (awayMap dr (eC x)) = awayMap d2 (eC.symm (eC x)) :=
        IsLocalization.Away.lift_eq dr hinv_u (eC x)
      rw [h1, h2, eC.symm_apply_apply]
    exact RingHom.congr_fun hcomp z
  have hright : ∀ z : Localization.Away dr, toLoc (invLoc z) = z := fun z => by
    have hcomp : toLoc.comp invLoc = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers dr)
      ext x
      change toLoc (invLoc (awayMap dr x)) = awayMap dr x
      have h1 : invLoc (awayMap dr x) = awayMap d2 (eC.symm x) :=
        IsLocalization.Away.lift_eq dr hinv_u x
      have h2 : toLoc (awayMap d2 (eC.symm x)) = awayMap dr (eC (eC.symm x)) :=
        IsLocalization.Away.lift_eq d2 hto_u (eC.symm x)
      rw [h1, h2, eC.apply_symm_apply]
    exact RingHom.congr_fun hcomp z
  let eLoc : Localization.Away d2 ≃ₐ[K] Localization.Away dr :=
    { toFun := toLoc
      invFun := invLoc
      left_inv := hleft
      right_inv := hright
      map_mul' := toLoc.map_mul
      map_add' := toLoc.map_add
      commutes' := fun c => by
        dsimp only [toLoc]
        change IsLocalization.Away.lift d2 hto_u
            (algebraMap (CyclicAffine3 K h') (Localization.Away d2)
              (algebraMap K (CyclicAffine3 K h') c)) =
          awayMap dr (algebraMap K (CyclicAffine3 K h3) c)
        rw [IsLocalization.Away.lift_eq d2 hto_u]
        change awayMap dr (eC (algebraMap K (CyclicAffine3 K h') c)) = _
        rw [eC.commutes c] }
  have hfg' : IsRelPrime f' g' :=
    isRelPrime_algEquiv (poly3Perm σ) (isRelPrime_algEquiv (mvPoly3Equiv K) hfg)
  have hhg' : IsRelPrime h' g' :=
    isRelPrime_algEquiv (poly3Perm σ) (isRelPrime_algEquiv (mvPoly3Equiv K) hhg)
  have hvan := SpecSupportVanishes.algEquiv eLoc (specSupportVanishes_ramified hfg' hhg')
  have hcomp : (⇑eLoc ∘ ![awayMap d2 (CyclicAffine3.ofBase (h' * f')),
      awayMap d2 (CyclicAffine3.ofBase g')]) =
      (awayMap dr ∘ ![CyclicAffine3.ofBase (h3 * f3), CyclicAffine3.ofBase g3]) := by
    funext k
    fin_cases k
    · change IsLocalization.Away.lift d2 hto_u
          (algebraMap (CyclicAffine3 K h') (Localization.Away d2)
            (CyclicAffine3.ofBase (poly3Perm σ h3 * poly3Perm σ f3))) =
        awayMap dr (CyclicAffine3.ofBase (h3 * f3))
      rw [← map_mul (poly3Perm σ), IsLocalization.Away.lift_eq d2 hto_u]
      change awayMap dr (eC (CyclicAffine3.ofBase (poly3Perm σ (h3 * f3)))) = _
      rw [heC_ofBase]
    · change IsLocalization.Away.lift d2 hto_u
          (algebraMap (CyclicAffine3 K h') (Localization.Away d2)
            (CyclicAffine3.ofBase (poly3Perm σ g3))) =
        awayMap dr (CyclicAffine3.ofBase g3)
      rw [IsLocalization.Away.lift_eq d2 hto_u]
      change awayMap dr (eC (CyclicAffine3.ofBase (poly3Perm σ g3))) = _
      rw [heC_ofBase]
  rwa [hcomp] at hvan

/-- **Smooth Affine Triple Cover Codimension-2 Purity:** on `CyclicAffine3 K (mvPoly3Equiv K h)`,
if `1 ∈ Ideal.span {u, ∂₀ h, ∂₁ h, ∂₂ h}` and `IsRelPrime f g`, `IsRelPrime h g`, then supported
cohomology along `V(ofBase (h * f), ofBase g)` vanishes locally below degree 4! -/
theorem specSupportVanishes_cyclicAffine3_of_smooth
    {h f g : MvPolynomial (Fin 3) K} (hfg : IsRelPrime f g) (hhg : IsRelPrime h g)
    (hsmooth : (1 : CyclicAffine3 K (mvPoly3Equiv K h)) ∈
      Ideal.span (Set.range
        ![CyclicAffine3.uGen (K := K) (h := mvPoly3Equiv K h),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 0 h)),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 1 h)),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 2 h))])) :
    let h3 := mvPoly3Equiv K h
    SpecSupportVanishes K (CyclicAffine3 K h3)
      ![CyclicAffine3.ofBase (mvPoly3Equiv K (h * f)),
        CyclicAffine3.ofBase (mvPoly3Equiv K g)] 4 := by
  dsimp only
  let h3 := mvPoly3Equiv K h
  let f3 := mvPoly3Equiv K f
  let g3 := mvPoly3Equiv K g
  let C := CyclicAffine3 K h3
  let aCov : Fin 4 → C :=
    ![CyclicAffine3.uGen,
      CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 0 h)),
      CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 1 h)),
      CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 2 h))]
  have hcov : (1 : C) ∈
      Ideal.span (Set.range ![CyclicAffine3.ofBase (h3 * f3), CyclicAffine3.ofBase g3]) ⊔
      Ideal.span (Set.range aCov) := Ideal.mem_sup_right hsmooth
  have hhf : mvPoly3Equiv K (h * f) = h3 * f3 := map_mul (mvPoly3Equiv K) h f
  rw [hhf]
  refine SpecSupportVanishes.of_cover aCov hcov fun j => ?_
  fin_cases j
  · -- `j = 0`: Étale open `D(uGen)` → Part 1 (`specSupportVanishes_etale3`)!
    change SpecSupportVanishes K (Localization.Away (CyclicAffine3.uGen (K := K) (h := h3)))
      (awayMap CyclicAffine3.uGen ∘ ![CyclicAffine3.ofBase (h3 * f3), CyclicAffine3.ofBase g3]) 4
    let Eu := CyclicAffine3.etaleDataRu h3
    have hu_u : IsUnit (awayMap (CyclicAffine3.uGen (K := K) (h := h3)) CyclicAffine3.uGen) :=
      IsLocalization.Away.algebraMap_isUnit CyclicAffine3.uGen
    have hh_u : IsUnit (Eu.φ h3) := by
      have hcube : -(Eu.φ h3) = (awayMap CyclicAffine3.uGen CyclicAffine3.uGen) ^ 3 := by
        change -(awayMap _ (CyclicAffine3.ofBase h3)) = _
        rw [← map_pow, CyclicAffine3.uGen_cube, map_neg]
      have hneg : IsUnit (-(Eu.φ h3)) := hcube ▸ hu_u.pow 3
      simpa using hneg.mul isUnit_one.neg
    have hzl : ∀ p : PrimeSpectrum (Localization.Away (CyclicAffine3.uGen (K := K) (h := h3))),
        (∀ k : Fin 2, ![Eu.φ f3, Eu.φ g3] k ∈ p.asIdeal) ↔
        (∀ k : Fin 2, (awayMap CyclicAffine3.uGen ∘
          ![CyclicAffine3.ofBase (h3 * f3), CyclicAffine3.ofBase g3]) k ∈ p.asIdeal) := fun p => by
      constructor
      · intro h2 k; fin_cases k
        · change Eu.φ (h3 * f3) ∈ p.asIdeal; rw [map_mul]; exact p.asIdeal.mul_mem_left _ (h2 0)
        · exact h2 1
      · intro h2 k; fin_cases k
        · have hm : Eu.φ h3 * Eu.φ f3 ∈ p.asIdeal := by rw [← map_mul]; exact h2 0
          exact (p.isPrime.mem_or_mem hm).resolve_left fun hu =>
            p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hu hh_u)
        · exact h2 1
    exact SpecSupportVanishes.of_zeroLocus_eq hzl
      (specSupportVanishes_etale3 Eu (isRelPrime_algEquiv (mvPoly3Equiv K) hfg))
  · exact specSupportVanishes_ramified_coord 0 hfg hhg
  · exact specSupportVanishes_ramified_coord 1 hfg hhg
  · exact specSupportVanishes_ramified_coord 2 hfg hhg

end RamSmoothProof

end FptCech

end

universe u

theorem solution : FptCech.PurityThreefoldRamSmoothBundle.{u} where
  specSupportVanishes_cyclicAffine3_of_smooth := FptCech.specSupportVanishes_cyclicAffine3_of_smooth
