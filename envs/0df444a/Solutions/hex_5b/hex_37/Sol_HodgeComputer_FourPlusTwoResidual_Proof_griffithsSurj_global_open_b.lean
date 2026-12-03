-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_global_open_b
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:42:29.965448+00:00
-- url     : https://prove2.me/submissions/1c3ce81d-bbb0-4c45-941a-3ac8c85b6dd0

import Definitions.hex_dc.hex_d5.Def_HodgeComputerFPT_GriffithsSurj_OpenZeta

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section GlobalOpenBProofs

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

omit [CharZero K] in
private lemma deRhamAlgMap_square {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f₁ : B →ₐ[K] D) (f₂ : A →ₐ[K] B) (g₁ : C →ₐ[K] D) (g₂ : A →ₐ[K] C)
    (h : f₁.comp f₂ = g₁.comp g₂) (x : DeRhamAlg K A) :
    deRhamAlgMap f₁ (deRhamAlgMap f₂ x) = deRhamAlgMap g₁ (deRhamAlgMap g₂ x) := by
  change ((deRhamAlgMap f₁).comp (deRhamAlgMap f₂)) x = ((deRhamAlgMap g₁).comp (deRhamAlgMap g₂)) x
  rw [← deRhamAlgMap_comp, ← deRhamAlgMap_comp, h]

omit [CharZero K] in
private lemma deRhamAlgMap_smul_alg {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (a : A) (x : DeRhamAlg K A) :
    deRhamAlgMap f (a • x) = f a • deRhamAlgMap f x := by
  rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def]

omit [CharZero K] in
private lemma deRhamAlgMap_u_smul_comm {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {hA : A} {hB : B}
    (φ : CubicExt hA →ₐ[K] CubicExt hB) (f : A →ₐ[K] B)
    (hu : φ (CubicExt.uElem (h := hA)) = CubicExt.uElem (h := hB))
    (hcomp : φ.comp (CubicExt.ofBase (K := K) (h := hA)) =
      (CubicExt.ofBase (K := K) (h := hB)).comp f)
    (x : DeRhamAlg K A) :
    deRhamAlgMap φ (CubicExt.uElem (h := hA) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hA)) x) =
      CubicExt.uElem (h := hB) • deRhamAlgMap (CubicExt.ofBase (K := K) (h := hB)) (deRhamAlgMap f x) := by
  rw [deRhamAlgMap_smul_alg, hu]
  exact congrArg (CubicExt.uElem (h := hB) • ·)
    (deRhamAlgMap_square φ (CubicExt.ofBase (K := K) (h := hA))
      (CubicExt.ofBase (K := K) (h := hB)) f hcomp x)

omit [CharZero K] in
private lemma deRhamMap_square {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (f₁ : B →ₐ[K] D) (f₂ : A →ₐ[K] B) (g₁ : C →ₐ[K] D) (g₂ : A →ₐ[K] C)
    (h : f₁.comp f₂ = g₁.comp g₂) (p : ℕ) (x : deRhamModule K A p) :
    deRhamMap f₁ p (deRhamMap f₂ p x) = deRhamMap g₁ p (deRhamMap g₂ p x) :=
  Subtype.ext (deRhamAlgMap_square f₁ f₂ g₁ g₂ h x.1)

omit [CharZero K] in
private lemma interiorContraction_deRhamAlgMap_of_eq {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B)
    (φA : KaehlerDifferential K A →ₗ[A] A) (φB : KaehlerDifferential K B →ₗ[B] B)
    (hφ : ∀ η : KaehlerDifferential K A, φB (kaehlerMap f η) = f (φA η))
    (x : DeRhamAlg K A) :
    interiorContraction φB (deRhamAlgMap f x) = deRhamAlgMap f (interiorContraction φA x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap, interiorContraction_algebraMap, map_zero]
  | ι η =>
    rw [deRhamAlgMap_ι, interiorContraction_ι, interiorContraction_ι, deRhamAlgMap_algebraMap, hφ η]
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul u v hu hv =>
    rw [map_mul, interiorContraction_mul, interiorContraction_mul,
        map_add, map_mul, map_mul, deRhamAlgMap_parity, hu, hv]

omit [CharZero K] in
private lemma lieDeriv_deRhamAlgMap_of_eq {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B)
    (φA : KaehlerDifferential K A →ₗ[A] A) (φB : KaehlerDifferential K B →ₗ[B] B)
    (hφ : ∀ η : KaehlerDifferential K A, φB (kaehlerMap f η) = f (φA η))
    (x : DeRhamAlg K A) :
    lieDeriv φB (deRhamAlgMap f x) = deRhamAlgMap f (lieDeriv φA x) := by
  rw [lieDeriv_apply, lieDeriv_apply, map_add, ← deRhamAlgMap_totalDiff,
      interiorContraction_deRhamAlgMap_of_eq f φA φB hφ,
      interiorContraction_deRhamAlgMap_of_eq f φA φB hφ, deRhamAlgMap_totalDiff]

omit [CharZero K] in
private lemma interiorContraction_lieDeriv_deRhamAlgMap_zero {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (j : A →ₐ[K] B)
    (φB : KaehlerDifferential K B →ₗ[B] B)
    (hD : ∀ a : A, φB (KaehlerDifferential.D K B (j a)) = 0)
    (y : DeRhamAlg K A) :
    interiorContraction φB (deRhamAlgMap j y) = 0 ∧ lieDeriv φB (deRhamAlgMap j y) = 0 := by
  have hcontr0 : ∀ z : DeRhamAlg K A, interiorContraction φB (deRhamAlgMap j z) = 0 := by
    intro z
    induction z using ExteriorAlgebra.induction with
    | algebraMap a => rw [deRhamAlgMap_algebraMap, interiorContraction_algebraMap]
    | ι η =>
      rw [deRhamAlgMap_ι, interiorContraction_ι]
      have hη0 : φB (kaehlerMap j η) = 0 := by
        let _ : Algebra A B := j.toRingHom.toAlgebra
        let f : KaehlerDifferential K A →ₗ[A] B :=
          { toFun := fun w => φB (kaehlerMap j w)
            map_add' := fun u v => by rw [map_add, map_add]
            map_smul' := fun a w => by
              rw [kaehlerMap_smul, map_smul]; rfl }
        have hfD : ∀ a : A, f (KaehlerDifferential.D K A a) = 0 := fun a => by
          change φB (kaehlerMap j (KaehlerDifferential.D K A a)) = 0
          rw [kaehlerMap_D, hD a]
        have hspan : η ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        refine Submodule.span_induction (p := fun w _ => f w = 0) ?_ ?_ ?_ ?_ hspan
        · rintro _ ⟨a, rfl⟩; exact hfD a
        · exact map_zero f
        · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
        · intro a u _ hu; rw [map_smul, hu, smul_zero]
      rw [hη0, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | mul u v hu hv => rw [map_mul, interiorContraction_mul, hu, hv, zero_mul, mul_zero, add_zero]
  refine ⟨hcontr0 y, ?_⟩
  rw [lieDeriv_apply, hcontr0 y, map_zero, add_zero, ← deRhamAlgMap_totalDiff, hcontr0]

private lemma eulerCoordH_kaehlerMap (ω : KaehlerDifferential K (Poly4 K)) :
    eulerCoordH H (kaehlerMap (toPolyLoc H) ω) = toPolyLoc H (eulerCoordS ω) := by
  conv_lhs => rw [← (polyBasis (K := K)).sum_repr ω]
  conv_rhs => rw [← (polyBasis (K := K)).sum_repr ω]
  simp only [map_sum, kaehlerMap_smul, map_smul, kaehlerMap_toPolyLoc_polyBasis,
    eulerCoordH_locBasis, eulerCoordS_polyBasis, smul_eq_mul, map_mul]

/-- Euler `K`-derivation `E_H = ∑ x_i ∂/∂x_i` on `PolyLoc H`. -/
private def eulerDerivLoc (H : Poly4 K) : Derivation K (PolyLoc H) (PolyLoc H) where
  toFun a := eulerCoordH H (KaehlerDifferential.D K (PolyLoc H) a)
  map_add' a b := by rw [map_add, map_add]
  map_smul' c a := by rw [Derivation.map_smul, LinearMap.map_smul_of_tower]; rfl
  map_one_eq_zero' := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Derivation.map_one_eq_zero, map_zero]
  leibniz' a b := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Derivation.leibniz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma eulerDerivLoc_toPolyLoc_homog {d : ℕ} {P : Poly4 K} (hP : P.IsHomogeneous d) :
    eulerDerivLoc H (toPolyLoc H P) = (d : K) • toPolyLoc H P := by
  change eulerCoordH H (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H P)) = _
  rw [← kaehlerMap_D (toPolyLoc H), eulerCoordH_kaehlerMap, eulerCoordS_D_homog hP, map_smul]

private lemma eulerDerivLoc_invH (hH : H.IsHomogeneous 6) :
    eulerDerivLoc H (invH H) = (-6 : K) • invH H := by
  have h0 := congrArg (eulerDerivLoc H) (invH_mul_toPolyLoc_H H)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, eulerDerivLoc_toPolyLoc_homog hH] at h0
  have h1 := congrArg (invH H * ·) h0
  rw [mul_zero, mul_add, smul_eq_mul, smul_eq_mul] at h1
  have h2 : invH H * (invH H * (((6 : ℕ) : K) • toPolyLoc H H)) = ((6 : ℕ) : K) • invH H := by
    rw [mul_smul_comm, mul_smul_comm, invH_mul_toPolyLoc_H, mul_one]
  have h3 : invH H * (toPolyLoc H H * eulerDerivLoc H (invH H)) = eulerDerivLoc H (invH H) := by
    rw [← mul_assoc, invH_mul_toPolyLoc_H, one_mul]
  rw [h2, h3] at h1
  have h4 := eq_neg_of_add_eq_zero_right h1
  simpa using h4

private lemma eulerDerivLoc_invH_pow_mul (hH : H.IsHomogeneous 6) (n d : ℕ) {P : Poly4 K}
    (hP : P.IsHomogeneous d) :
    eulerDerivLoc H ((invH H) ^ n * toPolyLoc H P) =
      (((d : ℤ) - 6 * (n : ℤ) : ℤ) : K) • ((invH H) ^ n * toPolyLoc H P) := by
  have hpow : eulerDerivLoc H ((invH H) ^ n) = (-((6 * n : ℕ) : K)) • (invH H) ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Derivation.leibniz, ih, eulerDerivLoc_invH hH, smul_eq_mul, smul_eq_mul,
          mul_smul_comm, mul_smul_comm, mul_comm (invH H) ((invH H) ^ m), ← add_smul, ← pow_succ]
      congr 1; push_cast; ring
  rw [Derivation.leibniz, hpow, eulerDerivLoc_toPolyLoc_homog hP, smul_eq_mul, smul_eq_mul,
      mul_smul_comm, mul_smul_comm, mul_comm (toPolyLoc H P), ← add_smul]
  congr 1; push_cast; ring

/-- Euler `K`-derivation `E_cub ⟨a₀, a₁, a₂⟩ = ⟨E_H a₀, E_H a₁ + 2 a₁, E_H a₂ + 4 a₂⟩` on `CubicExt (toPolyLoc H H)`. -/
private def eulerDerivCub (hH : H.IsHomogeneous 6) :
    Derivation K (CubicExt (toPolyLoc H H)) (CubicExt (toPolyLoc H H)) where
  toFun x := ⟨eulerDerivLoc H x.p0,
    eulerDerivLoc H x.p1 + (2 : K) • x.p1,
    eulerDerivLoc H x.p2 + (4 : K) • x.p2⟩
  map_add' x y := by
    apply CubicExt.ext <;> simp [CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2, map_add, smul_add] <;> abel
  map_smul' c x := by
    apply CubicExt.ext <;>
      simp [smul_add, smul_comm c]
  map_one_eq_zero' := by
    apply CubicExt.ext <;> simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2]
  leibniz' x y := by
    have hH6 : eulerDerivLoc H (toPolyLoc H H) = (6 : K) • toPolyLoc H H :=
      eulerDerivLoc_toPolyLoc_homog hH
    apply CubicExt.ext
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, CubicExt.mul_p0, CubicExt.add_p0,
        smul_eq_mul, map_add, map_sub, Derivation.leibniz, hH6, Algebra.smul_def, map_ofNat]
      ring
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, CubicExt.mul_p1, CubicExt.add_p1,
        smul_eq_mul, map_add, map_sub, Derivation.leibniz, hH6, Algebra.smul_def, map_ofNat]
      ring
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, CubicExt.mul_p2, CubicExt.add_p2,
        smul_eq_mul, map_add, Derivation.leibniz, Algebra.smul_def, map_ofNat]
      ring

private lemma eulerDerivCub_valToCubicLoc (hH : H.IsHomogeneous 6)
    (z : letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
         ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H H)) :
    eulerDerivCub hH (valToCubicLoc hH z) = 0 := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  obtain ⟨n, x, hx, rfl⟩ := z.mk_surjective (cyclicGrading K H)
    ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH))
  rw [valToCubicLoc_mk]
  obtain ⟨h0, h1, h2⟩ := hx
  apply CubicExt.ext
  · change eulerDerivLoc H ((invH H) ^ n * toPolyLoc H x.p0) = 0
    have h0' : x.p0.IsHomogeneous (6 * n) := by simpa [smul_eq_mul, mul_comm] using h0
    rw [eulerDerivLoc_invH_pow_mul hH n (6 * n) h0']
    simp
  · change eulerDerivLoc H ((invH H) ^ n * toPolyLoc H x.p1) + (2 : K) • ((invH H) ^ n * toPolyLoc H x.p1) = 0
    by_cases hn : 2 ≤ n • 6
    · simp only [hn, ↓reduceIte] at h1
      have h1' : x.p1.IsHomogeneous (6 * n - 2) := by simpa [smul_eq_mul, mul_comm] using h1
      rw [eulerDerivLoc_invH_pow_mul hH n (6 * n - 2) h1', ← add_smul]
      have hzero : (((((6 * n - 2 : ℕ) : ℤ) - 6 * (n : ℤ) : ℤ) : K) + (2 : K)) = 0 := by
        have hle : 2 ≤ 6 * n := by simpa [smul_eq_mul, mul_comm] using hn
        have hz : ((6 * n - 2 : ℕ) : ℤ) - 6 * (n : ℤ) + 2 = 0 := by omega
        exact_mod_cast hz
      rw [hzero, zero_smul]
    · simp only [hn, ↓reduceIte] at h1
      rw [h1, map_zero, mul_zero, map_zero, smul_zero, add_zero]
  · change eulerDerivLoc H ((invH H) ^ n * toPolyLoc H x.p2) + (4 : K) • ((invH H) ^ n * toPolyLoc H x.p2) = 0
    by_cases hn : 4 ≤ n • 6
    · simp only [hn, ↓reduceIte] at h2
      have h2' : x.p2.IsHomogeneous (6 * n - 4) := by simpa [smul_eq_mul, mul_comm] using h2
      rw [eulerDerivLoc_invH_pow_mul hH n (6 * n - 4) h2', ← add_smul]
      have hzero : (((((6 * n - 4 : ℕ) : ℤ) - 6 * (n : ℤ) : ℤ) : K) + (4 : K)) = 0 := by
        have hle : 4 ≤ 6 * n := by simpa [smul_eq_mul, mul_comm] using hn
        have hz : ((6 * n - 4 : ℕ) : ℤ) - 6 * (n : ℤ) + 4 = 0 := by omega
        exact_mod_cast hz
      rw [hzero, zero_smul]
    · simp only [hn, ↓reduceIte] at h2
      rw [h2, map_zero, mul_zero, map_zero, smul_zero, add_zero]

private def koszulApplyE : (l : List (Fin 4)) → (r : ℕ) →
    KoszulObj (l.map fun _ => (0 : Poly4 K)) (Poly4 K) r →
    KoszulObj (l.map fun _ => (0 : Poly4 K)) (Poly4 K) r
  | [], 0, p => eulerCoordS (KaehlerDifferential.D K (Poly4 K) p)
  | [], _ + 1, _ => PUnit.unit
  | _ :: tl, 0, x => koszulApplyE tl 0 x
  | _ :: tl, r' + 1, (x1, x2) => (koszulApplyE tl (r' + 1) x1, koszulApplyE tl r' x2)

omit [CharZero K] in
private lemma eulerLieS_koszulToExt (l : List (Fin 4)) (r : ℕ)
    (x : KoszulObj (l.map fun _ => (0 : Poly4 K)) (Poly4 K) r) :
    eulerLieS (koszulToExt (K := K) (fun _ => 0) l r x) =
      koszulToExt (K := K) (fun _ => 0) l r (koszulApplyE l r x) +
        (r : K) • koszulToExt (K := K) (fun _ => 0) l r x := by
  induction l generalizing r with
  | nil =>
    cases r with
    | zero =>
      rw [Nat.cast_zero, zero_smul, add_zero]
      exact lieDeriv_algebraMap (eulerCoordS (K := K)) x
    | succ r' =>
      change eulerLieS (0 : DeRhamAlg K (Poly4 K)) = 0 + _ • 0
      simp
  | cons i tl ih =>
    cases r with
    | zero => exact ih 0 x
    | succ r' =>
      rcases x with ⟨x1, x2⟩
      change eulerLieS (koszulToExt (fun _ => 0) tl (r' + 1) x1 +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt (fun _ => 0) tl r' x2) =
        (koszulToExt (fun _ => 0) tl (r' + 1) (koszulApplyE tl (r' + 1) x1) +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt (fun _ => 0) tl r' (koszulApplyE tl r' x2)) +
        ((r' + 1 : ℕ) : K) • (koszulToExt (fun _ => 0) tl (r' + 1) x1 +
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) * koszulToExt (fun _ => 0) tl r' x2)
      have hLi : eulerLieS (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i)) =
          ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i) := by
        rw [eulerLieS, lieDeriv_apply, polyBasis_apply, deRhamTotalDiff_ι_D, map_zero, zero_add,
            interiorContraction_ι, ← polyBasis_apply, eulerCoordS_polyBasis, deRhamTotalDiff_algebraMap,
            polyBasis_apply]
      rw [map_add, ih (r' + 1) x1, eulerLieS, lieDeriv_mul,
          show lieDeriv (eulerCoordS (K := K)) (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i)) = _ from hLi,
          show lieDeriv (eulerCoordS (K := K)) (koszulToExt (fun _ => 0) tl r' x2) = _ from ih r' x2,
          mul_add, mul_smul_comm, smul_add]
      push_cast
      simp only [add_smul, one_smul]
      abel

/-- If `eulerLieS β.1 = (w : K) • β.1` for a polynomial `q`-form `β`, then `β ∈ polyFormWeight K w q`! -/
private lemma mem_polyFormWeight_of_eulerLieS_eq {w : ℤ} {q : ℕ} {β : deRhamModule K (Poly4 K) q}
    (hL : eulerLieS β.1 = (w : K) • β.1) : β ∈ polyFormWeight K w q := by
  let x := extToKoszul (K := K) (fun _ => 0) allIdx4 q β.1
  have hβ_eq : β.1 = koszulToExt (K := K) (fun _ => 0) allIdx4 q x :=
    (congrArg Subtype.val ((polyDeRhamEquivKoszul (K := K) (fun _ => 0) q).left_inv β)).symm
  let c : K := ((w - (q : ℤ) : ℤ) : K)
  have hsub : (polyDeRhamEquivKoszul (K := K) (fun _ => 0) q).symm (koszulApplyE allIdx4 q x) =
      (polyDeRhamEquivKoszul (K := K) (fun _ => 0) q).symm ((MvPolynomial.C c : Poly4 K) • x) := by
    rw [map_smul]
    apply Subtype.ext
    change koszulToExt (fun _ => 0) allIdx4 q (koszulApplyE allIdx4 q x) =
      (MvPolynomial.C c : Poly4 K) • koszulToExt (fun _ => 0) allIdx4 q x
    have hsm : (MvPolynomial.C c : Poly4 K) • koszulToExt (fun _ => 0) allIdx4 q x =
        c • koszulToExt (fun _ => 0) allIdx4 q x :=
      algebraMap_smul (Poly4 K) c _
    rw [hsm]
    have h1 := eulerLieS_koszulToExt allIdx4 q x
    rw [← hβ_eq, hL] at h1
    dsimp only [c]
    push_cast
    rw [sub_smul, ← hβ_eq]
    exact eq_sub_of_add_eq h1.symm
  have hx_eq : koszulApplyE allIdx4 q x = (MvPolynomial.C c : Poly4 K) • x :=
    (polyDeRhamEquivKoszul (K := K) (fun _ => 0) q).symm.injective hsub
  have hall : ∀ (l : List (Fin 4)) (r : ℕ) (m : ℤ)
      (y : KoszulObj (l.map fun _ => (0 : Poly4 K)) (Poly4 K) r),
      koszulApplyE l r y = (MvPolynomial.C (m : K) : Poly4 K) • y →
      koszulAllInHomog (K := K) m (l.map fun _ => (0 : Poly4 K)) r y := by
    intro l
    induction l with
    | nil =>
      intro r m y hy
      cases r with
      | zero =>
        let y' : Poly4 K := y
        change y' ∈ homogSubZ K m
        have hcoeff : ∀ e : Fin 4 →₀ ℕ,
            ((Finsupp.weight (1 : Fin 4 → ℕ) e : ℕ) : K) * y'.coeff e = (m : K) * y'.coeff e := fun e => by
          have h1 := congrArg (fun p : Poly4 K => p.coeff e) hy
          change (eulerCoordS (KaehlerDifferential.D K (Poly4 K) y')).coeff e =
            (MvPolynomial.C (m : K) * y').coeff e at h1
          rw [MvPolynomial.coeff_C_mul] at h1
          rw [← h1]
          conv_rhs => rw [y'.as_sum, map_sum, map_sum, MvPolynomial.coeff_sum]
          conv_lhs => rw [y'.as_sum, MvPolynomial.coeff_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e' _ => ?_
          have hhom : (MvPolynomial.monomial e' (y'.coeff e')).IsHomogeneous (Finsupp.weight (1 : Fin 4 → ℕ) e') := by
            intro d hd
            rw [MvPolynomial.coeff_monomial] at hd
            by_cases h : e' = d
            · subst h; rfl
            · simp [h] at hd
          rw [eulerCoordS_D_homog hhom, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
              smul_eq_mul]
          split_ifs with he
          · subst he; rfl
          · simp
        unfold homogSubZ
        by_cases hm : 0 ≤ m
        · rw [if_pos hm]
          intro e he
          have h2 := hcoeff e
          have hcast : ((Finsupp.weight (1 : Fin 4 → ℕ) e : ℕ) : K) = (m : K) :=
            mul_right_cancel₀ he h2
          have hint : ((Finsupp.weight (1 : Fin 4 → ℕ) e : ℕ) : ℤ) = m := by exact_mod_cast hcast
          omega
        · rw [if_neg hm, Submodule.mem_bot]
          ext e
          rw [MvPolynomial.coeff_zero]
          by_contra he
          have h2 := hcoeff e
          have hcast : ((Finsupp.weight (1 : Fin 4 → ℕ) e : ℕ) : K) = (m : K) :=
            mul_right_cancel₀ he h2
          have hint : ((Finsupp.weight (1 : Fin 4 → ℕ) e : ℕ) : ℤ) = m := by exact_mod_cast hcast
          omega
      | succ _ => trivial
    | cons _ tl ih =>
      intro r m y hy
      cases r with
      | zero => exact ih 0 m y hy
      | succ r' =>
        rcases y with ⟨y1, y2⟩
        exact ⟨ih (r' + 1) m y1 (congrArg Prod.fst hy), ih r' m y2 (congrArg Prod.snd hy)⟩
  exact hall allIdx4 q (w - (q : ℤ)) x hx_eq

/-- Every localized `p`-form on `PolyLoc H` clears denominators to `(invH H)^k • β` for some polynomial `p`-form `β`! -/
private lemma exists_clear_denom_polyLoc (p : ℕ) (α : deRhamModule K (PolyLoc H) p) :
    ∃ (k : ℕ) (β : deRhamModule K (Poly4 K) p),
      α.1 = (invH H) ^ k • deRhamAlgMap (toPolyLoc H) β.1 := by
  refine exteriorPower_basis_add_induction (locBasis H) p
    (fun t => ∃ (k : ℕ) (β : deRhamModule K (Poly4 K) p), t = (invH H) ^ k • deRhamAlgMap (toPolyLoc H) β.1)
    ⟨0, 0, by simp⟩
    (fun u v ⟨ku, βu, hu⟩ ⟨kv, βv, hv⟩ => ?_)
    (fun a idx => ?_) α.2
  · refine ⟨ku + kv, H ^ kv • βu + H ^ ku • βv, ?_⟩
    rw [hu, hv, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul, map_add,
        Algebra.smul_def (H ^ kv), Algebra.smul_def (H ^ ku), map_mul, map_mul,
        deRhamAlgMap_algebraMap, deRhamAlgMap_algebraMap, ← Algebra.smul_def, ← Algebra.smul_def,
        smul_add, smul_smul, smul_smul, map_pow, map_pow]
    have h1 : (invH H) ^ (ku + kv) * (toPolyLoc H H) ^ kv = (invH H) ^ ku := by
      rw [pow_add, mul_assoc, ← mul_pow, invH_mul_toPolyLoc_H, one_pow, mul_one]
    have h2 : (invH H) ^ (ku + kv) * (toPolyLoc H H) ^ ku = (invH H) ^ kv := by
      rw [pow_add, mul_comm ((invH H) ^ ku), mul_assoc, ← mul_pow, invH_mul_toPolyLoc_H, one_pow, mul_one]
    rw [h1, h2]
  · obtain ⟨⟨P, _, k, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers H) a
    have ha_eq : a = (invH H) ^ k * toPolyLoc H P := by
      calc a = a * (toPolyLoc H H ^ k * (invH H) ^ k) := by
            rw [← mul_pow, toPolyLoc_H_mul_invH, one_pow, mul_one]
        _ = (a * algebraMap (Poly4 K) (PolyLoc H) (H ^ k)) * (invH H) ^ k := by
            rw [map_pow]; change _ = (a * (toPolyLoc H H) ^ k) * (invH H) ^ k; ring
        _ = (invH H) ^ k * toPolyLoc H P := by
            rw [ha]; change toPolyLoc H P * (invH H) ^ k = _; ring
    refine ⟨k, ⟨P • ExteriorAlgebra.ιMulti (Poly4 K) p (polyBasis (K := K) ∘ idx),
      Submodule.smul_mem _ P (ExteriorAlgebra.ιMulti_range _ p (Set.mem_range_self _))⟩, ?_⟩
    change a • ExteriorAlgebra.ιMulti (PolyLoc H) p (locBasis H ∘ idx) =
      (invH H) ^ k • deRhamAlgMap (toPolyLoc H) (P • ExteriorAlgebra.ιMulti (Poly4 K) p (polyBasis (K := K) ∘ idx))
    rw [ha_eq, Algebra.smul_def P, map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_ιMulti,
        ← Algebra.smul_def, smul_smul]
    congr 2; funext r; exact (kaehlerMap_toPolyLoc_polyBasis H (idx r)).symm

private def eulerCoordCub (hH : H.IsHomogeneous 6) :
    KaehlerDifferential K (CubicExt (toPolyLoc H H)) →ₗ[CubicExt (toPolyLoc H H)]
      CubicExt (toPolyLoc H H) :=
  (eulerDerivCub hH).liftKaehlerDifferential

private lemma eulerCoordCub_D (hH : H.IsHomogeneous 6) (x : CubicExt (toPolyLoc H H)) :
    eulerCoordCub hH (KaehlerDifferential.D K (CubicExt (toPolyLoc H H)) x) = eulerDerivCub hH x :=
  Derivation.liftKaehlerDifferential_comp_D (eulerDerivCub hH) x

private lemma eulerCoordCub_ofBase (hH : H.IsHomogeneous 6) (a : PolyLoc H) :
    eulerCoordCub hH (kaehlerMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H))
        (KaehlerDifferential.D K (PolyLoc H) a)) =
      CubicExt.ofBase (K := K) (h := toPolyLoc H H) (eulerDerivLoc H a) := by
  rw [kaehlerMap_D, eulerCoordCub_D]
  apply CubicExt.ext <;> simp [eulerDerivCub, CubicExt.ofBase]

private lemma eulerCoordCub_kaehlerMap_ofBase (hH : H.IsHomogeneous 6)
    (η : KaehlerDifferential K (PolyLoc H)) :
    eulerCoordCub hH (kaehlerMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) η) =
      CubicExt.ofBase (K := K) (h := toPolyLoc H H) (eulerCoordH H η) := by
  conv_lhs => rw [← (locBasis H).sum_repr η]
  conv_rhs => rw [← (locBasis H).sum_repr η]
  simp only [map_sum, map_smul, kaehlerMap_smul, smul_eq_mul, locBasis_apply, eulerCoordCub_ofBase]
  refine Finset.sum_congr rfl fun r _ => by rw [map_mul]; rfl

private lemma eulerContr_cub_ofBase (hH : H.IsHomogeneous 6) (x : DeRhamAlg K (PolyLoc H)) :
    interiorContraction (eulerCoordCub hH) (deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) x) =
      deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) (eulerContrH H x) :=
  interiorContraction_deRhamAlgMap_of_eq (CubicExt.ofBase (K := K) (h := toPolyLoc H H))
    (eulerCoordH H) (eulerCoordCub hH) (eulerCoordCub_kaehlerMap_ofBase hH) x

private lemma eulerLie_cub_ofBase (hH : H.IsHomogeneous 6) (x : DeRhamAlg K (PolyLoc H)) :
    lieDeriv (eulerCoordCub hH) (deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) x) =
      deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) (eulerLieH H x) :=
  lieDeriv_deRhamAlgMap_of_eq (CubicExt.ofBase (K := K) (h := toPolyLoc H H))
    (eulerCoordH H) (eulerCoordCub hH) (eulerCoordCub_kaehlerMap_ofBase hH) x

private lemma eulerCub_vanish_openTH (hH : H.IsHomogeneous 6)
    (y : DeRhamAlg K (Sec (sT K H hH) (openTH hH))) :
    interiorContraction (eulerCoordCub hH) (deRhamAlgMap (openTHToCubicLoc hH) y) = 0 ∧
      lieDeriv (eulerCoordCub hH) (deRhamAlgMap (openTHToCubicLoc hH) y) = 0 := by
  let : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  refine interiorContraction_lieDeriv_deRhamAlgMap_zero (openTHToCubicLoc hH) (eulerCoordCub hH) (fun s => ?_) y
  rw [eulerCoordCub_D]
  exact eulerDerivCub_valToCubicLoc hH ((openTHAwayEquiv hH).symm s)

omit [CharZero K] in
private lemma lieDeriv_smul_eigen {C : Type u} [CommRing C] [Algebra K C]
    (φ : KaehlerDifferential K C →ₗ[C] C) (u : C) (c : K)
    (hu : φ (KaehlerDifferential.D K C u) = c • u) (x : DeRhamAlg K C) :
    lieDeriv φ (u • x) = u • (c • x + lieDeriv φ x) := by
  rw [Algebra.smul_def, lieDeriv_mul, lieDeriv_algebraMap, hu,
      ← Algebra.smul_def, ← Algebra.smul_def, smul_add, smul_assoc, smul_comm u c]

lemma openTH_raw_eulerContr_zero (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    eulerContrH H ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm
      (openTHToCubEig hS ζ hζ p ω)).1 = 0 := by
  let α := (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p ω)
  have hα_cub : (deRhamMap (openTHToCubicLoc hS.isHomog) p ω.1).1 =
      CubicExt.uElem (h := toPolyLoc H H) • (deRhamMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) p α).1 :=
    (congrArg (fun z => z.1.1) ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).apply_symm_apply
      (openTHToCubEig hS ζ hζ p ω))).symm
  have hcontr_van : interiorContraction (eulerCoordCub hS.isHomog) (deRhamMap (openTHToCubicLoc hS.isHomog) p ω.1).1 = 0 :=
    (eulerCub_vanish_openTH hS.isHomog ω.1.1).1
  cases p with
  | zero => exact interiorContraction_mem_exteriorPower_zero (eulerCoordH H) α.2
  | succ p' =>
    let β : deRhamModule K (PolyLoc H) p' :=
      ⟨eulerContrH H α.1, interiorContraction_mem_exteriorPower (eulerCoordH H) α.2⟩
    have hβ0 : etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p' β = 0 := by
      apply Subtype.ext; apply Subtype.ext
      change CubicExt.uElem (h := toPolyLoc H H) •
          deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) (eulerContrH H α.1) = 0
      rw [← eulerContr_cub_ofBase hS.isHomog, ← map_smul, ← deRhamMap_coe, ← hα_cub, hcontr_van]
    exact congrArg Subtype.val ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p').injective
      (hβ0.trans (map_zero _).symm))

private lemma openTH_raw_eulerLie_eq (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    eulerLieH H ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm
      (openTHToCubEig hS ζ hζ p ω)).1 =
      (-2 : K) • ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm
        (openTHToCubEig hS ζ hζ p ω)).1 := by
  let α := (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p ω)
  have hα_cub : (deRhamMap (openTHToCubicLoc hS.isHomog) p ω.1).1 =
      CubicExt.uElem (h := toPolyLoc H H) • (deRhamMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) p α).1 :=
    (congrArg (fun z => z.1.1) ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).apply_symm_apply
      (openTHToCubEig hS ζ hζ p ω))).symm
  have hlie_van : lieDeriv (eulerCoordCub hS.isHomog) (deRhamMap (openTHToCubicLoc hS.isHomog) p ω.1).1 = 0 :=
    (eulerCub_vanish_openTH hS.isHomog ω.1.1).2
  have heulerContr0 : eulerContrH H α.1 = 0 := openTH_raw_eulerContr_zero hS ζ hζ p ω
  have hEu : eulerCoordCub hS.isHomog (KaehlerDifferential.D K _ (CubicExt.uElem (h := toPolyLoc H H))) =
      (2 : K) • CubicExt.uElem (h := toPolyLoc H H) := by
    rw [eulerCoordCub_D]; apply CubicExt.ext <;> simp [eulerDerivCub, CubicExt.uElem]
  have hL_eq : CubicExt.uElem (h := toPolyLoc H H) •
      deRhamAlgMap (CubicExt.ofBase (K := K) (h := toPolyLoc H H)) ((2 : K) • α.1 + eulerLieH H α.1) = 0 := by
    rw [map_add, map_smul, ← eulerLie_cub_ofBase hS.isHomog,
        ← lieDeriv_smul_eigen (eulerCoordCub hS.isHomog) (CubicExt.uElem (h := toPolyLoc H H)) (2 : K) hEu,
        ← deRhamMap_coe, ← hα_cub]
    exact hlie_van
  have hmem_L : (2 : K) • α.1 + eulerLieH H α.1 ∈ ⋀[PolyLoc H]^p (KaehlerDifferential K (PolyLoc H)) := by
    have hL_mem : eulerLieH H α.1 ∈ ⋀[PolyLoc H]^p (KaehlerDifferential K (PolyLoc H)) := by
      rw [eulerLieH, lieDeriv_apply, show interiorContraction (eulerCoordH H) α.1 = 0 from heulerContr0,
          map_zero, add_zero]
      exact interiorContraction_mem_exteriorPower (eulerCoordH H) (deRhamDiff K (PolyLoc H) p α).2
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ α.2) hL_mem
  have h0 : etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p ⟨(2 : K) • α.1 + eulerLieH H α.1, hmem_L⟩ = 0 :=
    Subtype.ext (Subtype.ext hL_eq)
  have hsum0 : (2 : K) • α.1 + eulerLieH H α.1 = 0 :=
    congrArg Subtype.val ((etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).injective
      (h0.trans (map_zero _).symm))
  rw [eq_neg_of_add_eq_zero_right hsum0, neg_smul]

lemma openTH_raw_mem_wtNegTwo (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p ω) ∈
      wtNegTwoSub H hS.isHomog p := by
  let α := (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p).symm (openTHToCubEig hS ζ hζ p ω)
  have heulerLie : eulerLieH H α.1 = (-2 : K) • α.1 := openTH_raw_eulerLie_eq hS ζ hζ p ω
  obtain ⟨k, β, hβ⟩ := exists_clear_denom_polyLoc p α
  have hL_invH_pow : eulerLieH H ((invH H) ^ k • deRhamAlgMap (toPolyLoc H) β.1) =
      (invH H) ^ k • deRhamAlgMap (toPolyLoc H) (eulerLieS β.1 - ((6 * k : ℕ) : K) • β.1) := by
    have hEpow : eulerCoordH H (KaehlerDifferential.D K (PolyLoc H) ((invH H) ^ k)) =
        (-((6 * k : ℕ) : K)) • (invH H) ^ k := by
      change eulerDerivLoc H ((invH H) ^ k) = (-((6 * k : ℕ) : K)) • (invH H) ^ k
      have h1 := eulerDerivLoc_invH_pow_mul hS.isHomog k 0 (MvPolynomial.isHomogeneous_one (Fin 4) K)
      rw [map_one, mul_one] at h1
      refine h1.trans (congrArg (· • (invH H) ^ k) ?_)
      push_cast; ring
    rw [eulerLieH, lieDeriv_smul_eigen (eulerCoordH H) ((invH H) ^ k) (-((6 * k : ℕ) : K)) hEpow]
    change (invH H) ^ k • ((-((6 * k : ℕ) : K)) • deRhamAlgMap (toPolyLoc H) β.1 +
        eulerLieH H (deRhamAlgMap (toPolyLoc H) β.1)) = _
    rw [eulerLieH_deRhamAlgMap, map_sub, map_smul, neg_smul, sub_eq_add_neg, add_comm]
  have hβ_L : eulerLieS β.1 = (((6 * (k : ℤ) - 2 : ℤ) : K)) • β.1 := by
    have h1 : (invH H) ^ k • deRhamAlgMap (toPolyLoc H) (eulerLieS β.1 - ((6 * k : ℕ) : K) • β.1) =
        (invH H) ^ k • deRhamAlgMap (toPolyLoc H) ((-2 : K) • β.1) := by
      rw [← hL_invH_pow, ← hβ, heulerLie, hβ, map_smul, smul_comm ((invH H) ^ k) (-2 : K)]
    have h2 := congrArg ((toPolyLoc H H) ^ k • ·) h1
    rw [smul_smul, smul_smul, ← mul_pow, toPolyLoc_H_mul_invH, one_pow, one_smul, one_smul] at h2
    have h3 := deRhamAlgMap_toPolyLoc_injective H (smoothSextic_ne_zero hS) h2
    have h4 := eq_add_of_sub_eq h3
    rw [h4, ← add_smul]
    congr 1; push_cast; ring
  exact ⟨k, β, mem_polyFormWeight_of_eulerLieS_eq hβ_L, hβ⟩

end GlobalOpenBProofs

end FptGriffithsSurj

end

universe u

theorem solution : FptGriffithsSurj.GriffithsGlobalOpenBProp.{u} where
  openTH_raw_eulerContr_zero := @FptGriffithsSurj.openTH_raw_eulerContr_zero.{u}
  openTH_raw_mem_wtNegTwo := @FptGriffithsSurj.openTH_raw_mem_wtNegTwo.{u}
