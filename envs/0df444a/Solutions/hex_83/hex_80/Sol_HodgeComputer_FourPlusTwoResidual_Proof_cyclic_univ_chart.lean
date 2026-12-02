-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cyclic_univ_chart
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:13:36.159105+00:00
-- url     : https://prove2.me/submissions/0ef8b5d8-ead9-477c-b388-6a10897b4027

import Definitions.hex_8a.hex_df.Def_HodgeComputerFPT_Cyclic_Global

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section UnivChartProofs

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

variable (K : Type u) [Field K] [CharZero K]
variable (H : MvPolynomial (Fin 4) K) (hH : H.IsHomogeneous 6)

lemma tkAwayXiGMap_bijective (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    Function.Bijective (tkAwayXiGMap K H hH i G hG) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  refine ⟨?_, ?_⟩
  · -- Injectivity via `IsLocalization.Away.lift` into `CubicExt (A := Localization.Away (X i * G))`!
    let B := Localization.Away (MvPolynomial.X i * G)
    let hB : B := algebraMap (MvPolynomial (Fin 4) K) B H
    let toB : CubicExt (A := MvPolynomial (Fin 4) K) H →+* CubicExt (A := B) hB :=
      (CubicExt.map (IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K) B)).toRingHom
    have htoB : ∀ p : MvPolynomial (Fin 4) K,
        toB (ofBaseGraded K H p) = CubicExt.ofBase (K := K) (h := hB) (algebraMap _ B p) := fun p => by
      apply CubicExt.ext
      · rfl
      · exact map_zero (algebraMap (MvPolynomial (Fin 4) K) B)
      · exact map_zero (algebraMap (MvPolynomial (Fin 4) K) B)
    have hu_unit : IsUnit (toB (ofBaseGraded K H (MvPolynomial.X i * G))) := by
      have h1 : IsUnit (algebraMap (MvPolynomial (Fin 4) K) B (MvPolynomial.X i * G)) :=
        IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X i * G)
      obtain ⟨v, hv⟩ := h1
      refine isUnit_iff_exists_inv.mpr ⟨CubicExt.ofBase (K := K) (h := hB) (v⁻¹ : Bˣ).1, ?_⟩
      rw [htoB, ← map_mul, ← hv, Units.mul_inv, map_one]
    let L : Localization.Away (ofBaseGraded K H (MvPolynomial.X i * G)) →+* CubicExt (A := B) hB :=
      IsLocalization.Away.lift (ofBaseGraded K H (MvPolynomial.X i * G)) hu_unit
    have hL_mk : ∀ (x : CubicExt (A := MvPolynomial (Fin 4) K) H) (n : ℕ),
        L (Localization.mk x ⟨(ofBaseGraded K H (MvPolynomial.X i * G)) ^ n, ⟨n, rfl⟩⟩) =
          ⟨Localization.mk x.p0 ⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩,
           Localization.mk x.p1 ⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩,
           Localization.mk x.p2 ⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩⟩ := by
      intro x n
      have hmul : L (Localization.mk x ⟨(ofBaseGraded K H (MvPolynomial.X i * G)) ^ n, ⟨n, rfl⟩⟩) *
          toB ((ofBaseGraded K H (MvPolynomial.X i * G)) ^ n) = toB x := by
        have hlift_eq : ∀ y : CubicExt H,
            L (algebraMap (CubicExt H) (Localization.Away (ofBaseGraded K H (MvPolynomial.X i * G))) y) = toB y :=
          fun y => IsLocalization.Away.lift_eq (S := Localization.Away (ofBaseGraded K H (MvPolynomial.X i * G)))
            (ofBaseGraded K H (MvPolynomial.X i * G)) hu_unit y
        rw [← hlift_eq ((ofBaseGraded K H (MvPolynomial.X i * G)) ^ n), ← map_mul]
        have hmk : (Localization.mk x ⟨(ofBaseGraded K H (MvPolynomial.X i * G)) ^ n, ⟨n, rfl⟩⟩ :
              Localization.Away (ofBaseGraded K H (MvPolynomial.X i * G))) *
            algebraMap (CubicExt H) (Localization.Away (ofBaseGraded K H (MvPolynomial.X i * G)))
              ((ofBaseGraded K H (MvPolynomial.X i * G)) ^ n) =
            algebraMap (CubicExt H) (Localization.Away (ofBaseGraded K H (MvPolynomial.X i * G))) x := by
          change Localization.mk x (⟨(ofBaseGraded K H (MvPolynomial.X i * G)) ^ n, ⟨n, rfl⟩⟩ :
                Submonoid.powers (ofBaseGraded K H (MvPolynomial.X i * G))) *
              Localization.mk ((ofBaseGraded K H (MvPolynomial.X i * G)) ^ n) 1 =
            Localization.mk x 1
          rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
        rw [hmk, hlift_eq]
      have hrhs : (⟨Localization.mk x.p0 ⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩,
            Localization.mk x.p1 ⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩,
            Localization.mk x.p2 ⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩⟩ : CubicExt (A := B) hB) *
          toB ((ofBaseGraded K H (MvPolynomial.X i * G)) ^ n) = toB x := by
        have hpow : toB ((ofBaseGraded K H (MvPolynomial.X i * G)) ^ n) =
            CubicExt.ofBase (K := K) (h := hB) (algebraMap _ B ((MvPolynomial.X i * G) ^ n)) := by
          rw [map_pow, htoB, ← map_pow, ← map_pow]
        rw [hpow]
        have hob0 : ∀ a : B, (CubicExt.ofBase (K := K) (h := hB) a).p0 = a := fun _ => rfl
        have hob1 : ∀ a : B, (CubicExt.ofBase (K := K) (h := hB) a).p1 = 0 := fun _ => rfl
        have hob2 : ∀ a : B, (CubicExt.ofBase (K := K) (h := hB) a).p2 = 0 := fun _ => rfl
        have hcancelB : ∀ p : MvPolynomial (Fin 4) K,
            (Localization.mk p ⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩ : B) *
              algebraMap (MvPolynomial (Fin 4) K) B ((MvPolynomial.X i * G) ^ n) =
              algebraMap (MvPolynomial (Fin 4) K) B p := fun p => by
          change (Localization.mk p (⟨(MvPolynomial.X i * G) ^ n, ⟨n, rfl⟩⟩ :
                Submonoid.powers (MvPolynomial.X i * G)) : B) *
              Localization.mk ((MvPolynomial.X i * G) ^ n) 1 =
            Localization.mk p 1
          rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
        apply CubicExt.ext <;>
          simp only [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, hob0, hob1, hob2,
            mul_zero, add_zero, zero_add, sub_zero, hcancelB] <;> rfl
      have hunit_eq : toB (ofBaseGraded K H (MvPolynomial.X i * G)) ^ n =
          toB ((ofBaseGraded K H (MvPolynomial.X i * G)) ^ n) := (map_pow toB _ n).symm
      exact (hu_unit.pow n).mul_right_cancel (by rw [hunit_eq]; exact hmul.trans hrhs.symm)
    have hL_pi : ∀ a : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G),
        L ((projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
            (MvPolynomial.X i * G) a).val) =
          CubicExt.ofBase (K := K) (h := hB) a.val := by
      intro a
      obtain ⟨n, p, hp, rfl⟩ := a.mk_surjective (P3Grad K)
        (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG)
      rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk, hL_mk]
      apply CubicExt.ext <;>
        simp [ofBaseGraded, CubicExt.ofBase, Localization.mk_zero]
    let ξ : B := Localization.mk G ⟨MvPolynomial.X i * G, ⟨1, pow_one _⟩⟩
    have hξX : ξ * algebraMap (MvPolynomial (Fin 4) K) B (MvPolynomial.X i) = 1 := by
      rw [← Localization.mk_one, show algebraMap (MvPolynomial (Fin 4) K) B (MvPolynomial.X i) =
        Localization.mk (MvPolynomial.X i) 1 from rfl, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp; ring⟩
    have hL_u : L (uInAway K H hH i G hG).val =
        CubicExt.ofBase (K := K) (h := hB) (ξ ^ 2) * CubicExt.uElem (h := hB) := by
      simp only [uInAway, HomogeneousLocalization.Away.val_mk]
      rw [hL_mk]
      have hξ2 : ξ ^ 2 = (Localization.mk (G ^ 2) ⟨(MvPolynomial.X i * G) ^ 2, ⟨2, rfl⟩⟩ : B) := by
        dsimp only [ξ]
        rw [Localization.mk_pow]
        rfl
      rw [hξ2]
      apply CubicExt.ext <;>
        simp [ofBaseGraded, CubicExt.ofBase, CubicExt.uElem, CubicExt.mul_p0, CubicExt.mul_p1,
          CubicExt.mul_p2, Localization.mk_zero]
    intro x y hxy
    have hLxy := congrArg (fun z : ProjSecAway (tkZeroEquiv K H) _ => L z.val) hxy
    have hLeval : ∀ z : CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG),
        L (tkAwayXiGMap K H hH i G hG z).val =
          ⟨z.p0.val, z.p1.val * ξ ^ 2, z.p2.val * ξ ^ 4⟩ := fun z => by
      have hmap : tkAwayXiGMap K H hH i G hG z =
          projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) z.p0 +
          projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) z.p1 * uInAway K H hH i G hG +
          projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) z.p2 * uInAway K H hH i G hG ^ 2 := rfl
      rw [hmap, ProjSecAway.val_add, ProjSecAway.val_add, ProjSecAway.val_mul, ProjSecAway.val_mul,
          ProjSecAway.val_pow, map_add L, map_add L, map_mul L, map_mul L, map_pow L,
          hL_pi, hL_pi, hL_pi, hL_u]
      have hob0 : ∀ a : B, (CubicExt.ofBase (K := K) (h := hB) a).p0 = a := fun _ => rfl
      have hob1 : ∀ a : B, (CubicExt.ofBase (K := K) (h := hB) a).p1 = 0 := fun _ => rfl
      have hob2 : ∀ a : B, (CubicExt.ofBase (K := K) (h := hB) a).p2 = 0 := fun _ => rfl
      apply CubicExt.ext <;>
        simp only [pow_two, CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2,
          CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, hob0, hob1, hob2,
          CubicExt.uElem, mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]; ring
    rw [hLeval x, hLeval y] at hLxy
    have hp0 : x.p0.val = y.p0.val := congrArg CubicExt.p0 hLxy
    have hp1 : x.p1.val * ξ ^ 2 = y.p1.val * ξ ^ 2 := congrArg CubicExt.p1 hLxy
    have hp2 : x.p2.val * ξ ^ 4 = y.p2.val * ξ ^ 4 := congrArg CubicExt.p2 hLxy
    have hp1' : x.p1.val = y.p1.val := by
      have h := congrArg (· * (algebraMap (MvPolynomial (Fin 4) K) B (MvPolynomial.X i)) ^ 2) hp1
      have hcancel : ξ ^ 2 * (algebraMap (MvPolynomial (Fin 4) K) B (MvPolynomial.X i)) ^ 2 = 1 := by
        rw [← mul_pow, hξX, one_pow]
      simpa [mul_assoc, hcancel] using h
    have hp2' : x.p2.val = y.p2.val := by
      have h := congrArg (· * (algebraMap (MvPolynomial (Fin 4) K) B (MvPolynomial.X i)) ^ 4) hp2
      have hcancel : ξ ^ 4 * (algebraMap (MvPolynomial (Fin 4) K) B (MvPolynomial.X i)) ^ 4 = 1 := by
        rw [← mul_pow, hξX, one_pow]
      simpa [mul_assoc, hcancel] using h
    exact CubicExt.ext (HomogeneousLocalization.val_injective _ hp0)
      (HomogeneousLocalization.val_injective _ hp1')
      (HomogeneousLocalization.val_injective _ hp2')
  · -- Surjectivity: `x / (X_i * G)^n = (x.p0 / (X_i * G)^n) + (x.p1 * X_i^2 / (X_i * G)^n) * uInAway + ...`!
    intro z
    have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + e) :=
      SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
    obtain ⟨n, x, hx, rfl⟩ := z.mk_surjective (cyclicGrading K H) ((ofBaseGraded K H).map_mem hXG)
    have hdeg0 : x.p0 ∈ P3Grad K (n • (1 + e)) := hx.1
    let a0 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
      HomogeneousLocalization.Away.mk (P3Grad K) hXG n x.p0 hdeg0
    have hdeg1 : x.p1 * (MvPolynomial.X i) ^ 2 ∈ P3Grad K (n • (1 + e)) := by
      have hx1 := hx.2.1
      split_ifs at hx1 with h2
      · have hX2 : (MvPolynomial.X i) ^ 2 ∈ P3Grad K 2 := by
          simpa using SetLike.pow_mem_graded 2 (mem_P3Grad_X K i)
        have hmul := SetLike.mul_mem_graded hx1 hX2
        rw [smul_eq_mul] at h2 hmul ⊢
        rw [Nat.sub_add_cancel h2] at hmul
        exact hmul
      · rw [hx1, zero_mul]; exact zero_mem _
    let a1 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
      HomogeneousLocalization.Away.mk (P3Grad K) hXG n (x.p1 * (MvPolynomial.X i) ^ 2) hdeg1
    have hdeg2 : x.p2 * (MvPolynomial.X i) ^ 4 ∈ P3Grad K (n • (1 + e)) := by
      have hx2 := hx.2.2
      split_ifs at hx2 with h4
      · have hX4 : (MvPolynomial.X i) ^ 4 ∈ P3Grad K 4 := by
          simpa using SetLike.pow_mem_graded 4 (mem_P3Grad_X K i)
        have hmul := SetLike.mul_mem_graded hx2 hX4
        rw [smul_eq_mul] at h4 hmul ⊢
        rw [Nat.sub_add_cancel h4] at hmul
        exact hmul
      · rw [hx2, zero_mul]; exact zero_mem _
    let a2 : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
      HomogeneousLocalization.Away.mk (P3Grad K) hXG n (x.p2 * (MvPolynomial.X i) ^ 4) hdeg2
    refine ⟨⟨a0, a1, a2⟩, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hmap : tkAwayXiGMap K H hH i G hG ⟨a0, a1, a2⟩ =
        projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) a0 +
        projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) a1 * uInAway K H hH i G hG +
        projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) a2 * uInAway K H hH i G hG ^ 2 := rfl
    rw [hmap, ProjSecAway.val_add, ProjSecAway.val_add, ProjSecAway.val_mul, ProjSecAway.val_mul,
        ProjSecAway.val_pow]
    dsimp only [uInAway, a0, a1, a2]
    rw [val_projAwayMapGraded, val_projAwayMapGraded, val_projAwayMapGraded,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        Localization.mk_pow, Localization.mk_mul, Localization.mk_mul]
    let B := Localization.Away (ofBaseGraded K H (MvPolynomial.X i * G))
    let g := ofBaseGraded K H (MvPolynomial.X i * G)
    have hu : IsUnit (algebraMap (CubicExt H) B g) := IsLocalization.Away.algebraMap_isUnit g
    apply (hu.pow (n + 4)).mul_right_cancel
    have hmk_mul : ∀ (y : CubicExt H) (k : ℕ) (hk : k ≤ n + 4) (s : Submonoid.powers g)
        (hs : (s : CubicExt H) = g ^ k),
        (Localization.mk y s : B) * algebraMap (CubicExt H) B g ^ (n + 4) =
          algebraMap (CubicExt H) B (y * g ^ (n + 4 - k)) := fun y k hk s hs => by
      rw [← map_pow, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
          Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, mul_one, hs]
      have hpow : g ^ k * g ^ (n + 4 - k) = g ^ (n + 4) := by rw [← pow_add, Nat.add_sub_of_le hk]
      calc y * g ^ (n + 4) = y * (g ^ k * g ^ (n + 4 - k)) := by rw [hpow]
        _ = g ^ k * (y * g ^ (n + 4 - k)) := by ring
    rw [add_mul, add_mul]
    rw [hmk_mul _ n (by omega) _ rfl,
        hmk_mul _ (n + 2) (by omega) _ (by simp only [Submonoid.coe_mul, ← pow_add]; rfl),
        hmk_mul _ (n + 4) (by omega) _ (by
          simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, ← pow_mul, ← pow_add]; rfl),
        hmk_mul _ n (by omega) _ rfl,
        ← map_add, ← map_add]
    congr 1
    have hx_decomp : x = ofBaseGraded K H x.p0 +
        ofBaseGraded K H x.p1 * CubicExt.uElem +
        ofBaseGraded K H x.p2 * CubicExt.uElem ^ 2 := by
      apply CubicExt.ext <;>
        simp [ofBaseGraded, CubicExt.ofBase, CubicExt.uElem, pow_two,
          CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2,
          CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2]
    have hg_eq : g = ofBaseGraded K H (MvPolynomial.X i) * ofBaseGraded K H G := map_mul _ _ _
    conv_rhs => rw [hx_decomp]
    rw [show n + 4 - n = 4 by omega, show n + 4 - (n + 2) = 2 by omega,
        show n + 4 - (n + 4) = 0 by omega, pow_zero, mul_one, hg_eq]
    simp only [map_mul, map_pow]
    ring

lemma tkAwayXiGMap_ofBase (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e)
    (a : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    tkAwayXiGMap K H hH i G hG (CubicExt.ofBase (K := K) a) =
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) a := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hob0 : (CubicExt.ofBase (K := K) (h := hInAway K H hH i G hG) a).p0 = a := rfl
  have hob1 : (CubicExt.ofBase (K := K) (h := hInAway K H hH i G hG) a).p1 = 0 := rfl
  have hob2 : (CubicExt.ofBase (K := K) (h := hInAway K H hH i G hG) a).p2 = 0 := rfl
  change projAwayMapGraded _ _ _ _ _ (CubicExt.ofBase a).p0 +
      projAwayMapGraded _ _ _ _ _ (CubicExt.ofBase a).p1 * _ +
      projAwayMapGraded _ _ _ _ _ (CubicExt.ofBase a).p2 * _ = _
  rw [hob0, hob1, hob2, map_zero, zero_mul, add_zero, zero_mul, add_zero]

lemma tkAwayXiGMap_deckAut (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e)
    (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    awayEquivOfEq (𝒜 := cyclicGrading K H) (omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i * G)).symm
        (tkAwayXiGMap K H hH i G hG (CubicExt.deckAut ζ (zeta_cube hζ) x)) =
      projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ)
        (ofBaseGraded K H (MvPolynomial.X i * G))
        (tkAwayXiGMap K H hH i G hG x) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hfix := omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i * G)
  let ω : ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G)) →ₐ[K]
      ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G)) :=
    { toRingHom := (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom.comp
        (HomogeneousLocalization.Away.map (omegaGraded K H ζ hζ)
          (ofBaseGraded K H (MvPolynomial.X i * G)))
      commutes' := fun c => by
        have h1 := (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
          (omegaGraded_zeroEquiv K H ζ hζ)
          (ofBaseGraded K H (MvPolynomial.X i * G))).commutes c
        have hcast : ∀ {a b : CubicExt H} (hab : a = b),
            awayEquivOfEq (𝒜 := cyclicGrading K H) hab
              (HomogeneousLocalization.fromZeroRingHom (cyclicGrading K H) (Submonoid.powers a) (tkZeroEquiv K H c)) =
            HomogeneousLocalization.fromZeroRingHom (cyclicGrading K H) (Submonoid.powers b) (tkZeroEquiv K H c) := by
          intro a b hab; subst hab; rfl
        exact (congrArg (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix) h1).trans (hcast hfix) }
  suffices h : tkAwayXiGMap K H hH i G hG (CubicExt.deckAut ζ (zeta_cube hζ) x) =
      ω (tkAwayXiGMap K H hH i G hG x) by
    have h2 := congrArg (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix.symm) h
    have hcancel : ∀ {a b : CubicExt H} (hab : a = b)
        (z : HomogeneousLocalization.Away (cyclicGrading K H) a),
        awayEquivOfEq (𝒜 := cyclicGrading K H) hab.symm
          (awayEquivOfEq (𝒜 := cyclicGrading K H) hab z) = z := by
      intro a b hab; subst hab; intro z; rfl
    exact h2.trans (hcancel hfix _)
  have hω_pi : ∀ a : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G),
      ω (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) a) =
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) a := fun a => by
    have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + e) :=
      SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
    obtain ⟨n, p, hp, rfl⟩ := a.mk_surjective (P3Grad K) hXG
    have h1 : projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) (HomogeneousLocalization.Away.mk (P3Grad K) hXG n p hp) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H)
          (ofBase_mem_cyclicGrading K H hXG)
          n (ofBaseGraded K H p) (ofBase_mem_cyclicGrading K H hp) := by
      apply HomogeneousLocalization.val_injective
      rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk]
    rw [h1]
    change awayEquivOfEq (𝒜 := cyclicGrading K H) hfix
      (HomogeneousLocalization.Away.map (omegaGraded K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X i * G))
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) (ofBase_mem_cyclicGrading K H hXG) n
          (ofBaseGraded K H p) (ofBase_mem_cyclicGrading K H hp))) = _
    rw [away_cast_map_mk (cyclicGrading K H) (omegaGraded K H ζ hζ)
      (ofBase_mem_cyclicGrading K H hXG) (ofBase_mem_cyclicGrading K H hXG) hfix]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.val_mk, omegaGraded_ofBaseGraded]
  have hω_u : ω (uInAway K H hH i G hG) = ζ • uInAway K H hH i G hG := by
    have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + e) :=
      SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
    let u0 : ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G)) :=
      uInAway K H hH i G hG
    have hL : ω u0 = HomogeneousLocalization.Away.mk (cyclicGrading K H) (ofBase_mem_cyclicGrading K H hXG) 2
        (omegaGraded K H ζ hζ (CubicExt.uElem (h := H) * ofBaseGraded K H (G ^ 2)))
        ((omegaGraded K H ζ hζ).map_mem (by
          have h1 := SetLike.mul_mem_graded (uElem_mem_cyclicGrading K H)
            (ofBase_mem_cyclicGrading K H (SetLike.pow_mem_graded 2 hG))
          simpa [smul_eq_mul, mul_add] using h1)) := by
      change awayEquivOfEq (𝒜 := cyclicGrading K H) hfix
        (HomogeneousLocalization.Away.map (omegaGraded K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X i * G))
          (HomogeneousLocalization.Away.mk (cyclicGrading K H) (ofBase_mem_cyclicGrading K H hXG) 2 _ _)) = _
      exact away_cast_map_mk (cyclicGrading K H) (omegaGraded K H ζ hζ)
        (ofBase_mem_cyclicGrading K H hXG) (ofBase_mem_cyclicGrading K H hXG) hfix _ _
    apply HomogeneousLocalization.val_injective
    change (ω u0).val =
      (algebraMap K (ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G))) ζ * u0).val
    rw [hL, ProjSecAway.val_mul, HomogeneousLocalization.Away.val_mk]
    dsimp only [u0, uInAway]
    rw [HomogeneousLocalization.Away.val_mk]
    have halg : (algebraMap K (ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * G))) ζ).val =
        Localization.mk (CubicExt.ofBase (K := K) (MvPolynomial.C ζ)) 1 := rfl
    rw [halg, Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    congr 1
    have ha0 : (algebraMap K (CubicExt H) ζ).p0 = MvPolynomial.C ζ := rfl
    have ha1 : (algebraMap K (CubicExt H) ζ).p1 = 0 := rfl
    have ha2 : (algebraMap K (CubicExt H) ζ).p2 = 0 := rfl
    apply CubicExt.ext <;>
      simp [omegaGraded, CubicExt.deckAut, CubicExt.uElem, ofBaseGraded, CubicExt.ofBase,
        CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, MvPolynomial.smul_eq_C_mul, ha0, ha1, ha2]
  change tkAwayXiGMap K H hH i G hG (CubicExt.deckAut ζ (zeta_cube hζ) x) =
    ω (tkAwayXiGMap K H hH i G hG x)
  have hmap : ∀ z : CubicExt (hInAway K H hH i G hG), tkAwayXiGMap K H hH i G hG z =
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) z.p0 +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) z.p1 * uInAway K H hH i G hG +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) z.p2 * uInAway K H hH i G hG ^ 2 :=
    fun _ => rfl
  rw [hmap, hmap, map_add ω, map_add ω, map_mul ω, map_mul ω, map_pow ω, hω_pi, hω_pi, hω_pi, hω_u]
  have hp1 : (CubicExt.deckAut ζ (zeta_cube hζ) x).p1 = ζ • x.p1 := rfl
  have hp2 : (CubicExt.deckAut ζ (zeta_cube hζ) x).p2 = ζ ^ 2 • x.p2 := rfl
  have hp0 : (CubicExt.deckAut ζ (zeta_cube hζ) x).p0 = x.p0 := rfl
  rw [hp0, hp1, hp2, map_smul, map_smul, smul_pow, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm]

/-- Compatibility of `tkAwayXiGEquivCubicExt` with further localization `G ↦ G * H`! -/
lemma tkAwayXiGMap_awayMap_H (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH))
        (show ofBaseGraded K H (MvPolynomial.X i * (G * H)) =
            ofBaseGraded K H (MvPolynomial.X i * G) * ofBaseGraded K H H by
          rw [← map_mul, mul_assoc])
        (tkAwayXiGMap K H hH i G hG x) =
      tkAwayXiGMap K H hH i (G * H) (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hH))
        ((CubicExt.map (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH) (mul_assoc _ _ _).symm) x).cast
          (by
            apply HomogeneousLocalization.val_injective
            dsimp only [hInAway]
            rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk,
                Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            exact ⟨1, by simp only [OneMemClass.coe_one, one_mul]; ring⟩)) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  change projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH)) _
      (tkAwayXiGMap K H hH i G hG x) =
    tkAwayXiGMap K H hH i (G * H) (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hH)) _
  have hpi : ∀ a : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G),
      projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH))
          (show ofBaseGraded K H (MvPolynomial.X i * (G * H)) =
              ofBaseGraded K H (MvPolynomial.X i * G) * ofBaseGraded K H H by
            rw [← map_mul, mul_assoc])
          (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
            (MvPolynomial.X i * G) a) =
        projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
          (MvPolynomial.X i * (G * H))
          (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH) (mul_assoc _ _ _).symm a) := fun a => by
    have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + e) :=
      SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
    obtain ⟨n, p, hp, rfl⟩ := a.mk_surjective (P3Grad K) hXG
    apply HomogeneousLocalization.val_injective
    have h1 : projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) (HomogeneousLocalization.Away.mk (P3Grad K) hXG n p hp) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H)
          ((ofBaseGraded K H).map_mem hXG)
          n (ofBaseGraded K H p) ((ofBaseGraded K H).map_mem hp) := by
      apply HomogeneousLocalization.val_injective
      rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk]
      rfl
    have h2 : projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH) (mul_assoc _ _ _).symm
        (HomogeneousLocalization.Away.mk (P3Grad K) hXG n p hp) =
        HomogeneousLocalization.Away.mk (P3Grad K)
          (SetLike.mul_mem_graded (mem_P3Grad_X K i) (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hH)))
          n (p * H ^ n) (by
            have hHn : H ^ n ∈ P3Grad K (n • 6) := SetLike.pow_mem_graded n (mem_P3Grad_of_isHomog K hH)
            have := SetLike.mul_mem_graded hp hHn
            simpa [smul_eq_mul, mul_add, add_assoc] using this) := by
      apply HomogeneousLocalization.val_injective
      rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    rw [h1, h2, val_projAwayMapAlg, val_projAwayMapGraded]
    have hnum : ofBaseGraded K H p * ofBaseGraded K H H ^ n = ofBaseGraded K H (p * H ^ n) := by
      rw [map_mul, map_pow]
    exact congrArg (fun num => Localization.mk num _) hnum
  have hu : projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH))
        (show ofBaseGraded K H (MvPolynomial.X i * (G * H)) =
            ofBaseGraded K H (MvPolynomial.X i * G) * ofBaseGraded K H H by
          rw [← map_mul, mul_assoc])
        (uInAway K H hH i G hG) =
      uInAway K H hH i (G * H) (SetLike.mul_mem_graded hG (mem_P3Grad_of_isHomog K hH)) := by
    apply HomogeneousLocalization.val_injective
    dsimp only [uInAway]
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk, map_mul, map_pow,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, map_mul, map_pow]
    suffices h : ((ofBaseGraded K H) (MvPolynomial.X i) * ((ofBaseGraded K H) G * (ofBaseGraded K H) H)) ^ 2 *
          (CubicExt.uElem * (ofBaseGraded K H) G ^ 2 * (ofBaseGraded K H) H ^ 2) =
        ((ofBaseGraded K H) (MvPolynomial.X i) * ((ofBaseGraded K H) G * (ofBaseGraded K H) H)) ^ 2 *
          (CubicExt.uElem * ((ofBaseGraded K H) G * (ofBaseGraded K H) H) ^ 2) from h
    ring
  let φ := projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH))
    (show ofBaseGraded K H (MvPolynomial.X i * (G * H)) =
        ofBaseGraded K H (MvPolynomial.X i * G) * ofBaseGraded K H H by
      rw [← map_mul, mul_assoc])
  change φ (tkAwayXiGMap K H hH i G hG x) = _
  have hmapL : tkAwayXiGMap K H hH i G hG x =
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) x.p0 +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) x.p1 * uInAway K H hH i G hG +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H) (MvPolynomial.X i * G) x.p2 * uInAway K H hH i G hG ^ 2 := rfl
  rw [hmapL, map_add φ, map_add φ, map_mul φ, map_mul φ, map_pow φ, hpi, hpi, hpi, hu]
  rfl

omit [CharZero K] in
/-- `ProjSecAway (p3ZeroEquiv K) (x_i · (G · H))` is `IsLocalization.Away (hInAway i G)`
over `ProjSecAway (p3ZeroEquiv K) (x_i · G)`! -/
theorem isLocalization_away_hInAway (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    letI : Algebra (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
        (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (G * H))) :=
      (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH) (mul_assoc (MvPolynomial.X i) G H).symm).toRingHom.toAlgebra
    IsLocalization.Away (hInAway K H hH i G hG)
      (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (G * H))) := by
  let _ : Algebra (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
      (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (G * H))) :=
    (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_of_isHomog K hH) (mul_assoc (MvPolynomial.X i) G H).symm).toRingHom.toAlgebra
  have hH' : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
  have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + e) :=
    SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
  have hXGH : MvPolynomial.X i * (G * H) ∈ P3Grad K (1 + (e + 6)) :=
    SetLike.mul_mem_graded (mem_P3Grad_X K i) (SetLike.mul_mem_graded hG hH')
  constructor; constructor
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    let invH : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (G * H)) :=
      HomogeneousLocalization.Away.mk (P3Grad K) hXGH 1 ((MvPolynomial.X i) ^ 7 * G)
        (by
          have hX7 : (MvPolynomial.X i) ^ 7 ∈ P3Grad K 7 := by
            simpa using SetLike.pow_mem_graded 7 (mem_P3Grad_X K i)
          have hmul := SetLike.mul_mem_graded hX7 hG
          simpa [one_smul, show 7 + e = 1 + (e + 6) by omega] using hmul)
    refine (isUnit_iff_exists_inv.mpr ⟨invH, ?_⟩).pow n
    apply HomogeneousLocalization.val_injective
    rw [ProjSecAway.val_mul, ProjSecAway.val_one]
    change (projAwayMapAlg (p3ZeroEquiv K) hH' (mul_assoc _ _ _).symm (hInAway K H hH i G hG)).val *
        invH.val = 1
    dsimp only [hInAway, invH]
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk,
        Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩
  · intro z
    obtain ⟨n, a, ha, hz⟩ := z.mk_surjective (P3Grad K) hXGH
    have haG : a * G ^ (6 * n) ∈ P3Grad K ((7 * n) • (1 + e)) := by
      have hG6n : G ^ (6 * n) ∈ P3Grad K (6 * n * e) := by
        simpa [smul_eq_mul] using SetLike.pow_mem_graded (6 * n) hG
      have hmul := SetLike.mul_mem_graded ha hG6n
      simpa [smul_eq_mul, show n * (1 + (e + 6)) + 6 * n * e = 7 * n * (1 + e) by ring] using hmul
    refine ⟨⟨HomogeneousLocalization.Away.mk (P3Grad K) hXG (7 * n) (a * G ^ (6 * n)) haG,
      ⟨(hInAway K H hH i G hG) ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hz_val : z.val = (HomogeneousLocalization.Away.mk (P3Grad K) hXGH n a ha).val :=
      congrArg HomogeneousLocalization.val hz.symm
    change (z * projAwayMapAlg (p3ZeroEquiv K) hH' (mul_assoc _ _ _).symm ((hInAway K H hH i G hG) ^ n)).val =
      (projAwayMapAlg (p3ZeroEquiv K) hH' (mul_assoc _ _ _).symm
        (HomogeneousLocalization.Away.mk (P3Grad K) hXG (7 * n) (a * G ^ (6 * n)) haG)).val
    rw [ProjSecAway.val_mul, hz_val, map_pow, ProjSecAway.val_pow]
    dsimp only [hInAway]
    rw [val_projAwayMapAlg, val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk,
        Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]; ring⟩
  · intro x y hxy
    obtain ⟨nx, ax, hax, hx⟩ := x.mk_surjective (P3Grad K) hXG
    obtain ⟨ny, ay, hay, hy⟩ := y.mk_surjective (P3Grad K) hXG
    have hx_val : x.val = (HomogeneousLocalization.Away.mk (P3Grad K) hXG nx ax hax).val :=
      congrArg HomogeneousLocalization.val hx.symm
    have hy_val : y.val = (HomogeneousLocalization.Away.mk (P3Grad K) hXG ny ay hay).val :=
      congrArg HomogeneousLocalization.val hy.symm
    have hval := congrArg HomogeneousLocalization.val hxy
    change (projAwayMapAlg (p3ZeroEquiv K) hH' (mul_assoc _ _ _).symm x).val =
      (projAwayMapAlg (p3ZeroEquiv K) hH' (mul_assoc _ _ _).symm y).val at hval
    rw [← hx, ← hy, val_projAwayMapAlg, val_projAwayMapAlg, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
    obtain ⟨⟨c, k, rfl⟩, hc⟩ := hval
    refine ⟨⟨(hInAway K H hH i G hG) ^ (k + nx + ny), ⟨k + nx + ny, rfl⟩⟩, ?_⟩
    apply HomogeneousLocalization.val_injective
    change ((hInAway K H hH i G hG) ^ (k + nx + ny) * x).val =
      ((hInAway K H hH i G hG) ^ (k + nx + ny) * y).val
    rw [ProjSecAway.val_mul, ProjSecAway.val_mul, hx_val, hy_val, ProjSecAway.val_pow]
    simp only [hInAway, HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨⟨(MvPolynomial.X i * G) ^ k, ⟨k, rfl⟩⟩, ?_⟩
    have hc' : (MvPolynomial.X i * G) ^ (k + ny) * H ^ (k + nx + ny) * ax =
        (MvPolynomial.X i * G) ^ (k + nx) * H ^ (k + nx + ny) * ay := by
      have h1 : (MvPolynomial.X i * (G * H)) ^ k *
          ((MvPolynomial.X i * (G * H)) ^ ny * (ax * H ^ nx)) =
        (MvPolynomial.X i * G) ^ (k + ny) * H ^ (k + nx + ny) * ax := by
        rw [show MvPolynomial.X i * (G * H) = (MvPolynomial.X i * G) * H by ring]
        simp only [mul_pow, pow_add]; ring
      have h2 : (MvPolynomial.X i * (G * H)) ^ k *
          ((MvPolynomial.X i * (G * H)) ^ nx * (ay * H ^ ny)) =
        (MvPolynomial.X i * G) ^ (k + nx) * H ^ (k + nx + ny) * ay := by
        rw [show MvPolynomial.X i * (G * H) = (MvPolynomial.X i * G) * H by ring]
        simp only [mul_pow, pow_add]; ring
      rw [← h1, ← h2]
      simpa using hc
    set m := k + nx + ny
    have hL : (MvPolynomial.X i * G) ^ k *
          ((MvPolynomial.X i * G) ^ (6 * m) * (MvPolynomial.X i * G) ^ ny *
            ((H * G ^ 6) ^ m * ax)) =
        ((MvPolynomial.X i * G) ^ (6 * m) * G ^ (6 * m)) *
          ((MvPolynomial.X i * G) ^ (k + ny) * H ^ m * ax) := by
      rw [show (H * G ^ 6) ^ m = H ^ m * G ^ (6 * m) by rw [mul_pow, ← pow_mul],
          show (MvPolynomial.X i * G) ^ (k + ny) = (MvPolynomial.X i * G) ^ k * (MvPolynomial.X i * G) ^ ny by rw [pow_add]]
      ring
    have hR : (MvPolynomial.X i * G) ^ k *
          ((MvPolynomial.X i * G) ^ (6 * m) * (MvPolynomial.X i * G) ^ nx *
            ((H * G ^ 6) ^ m * ay)) =
        ((MvPolynomial.X i * G) ^ (6 * m) * G ^ (6 * m)) *
          ((MvPolynomial.X i * G) ^ (k + nx) * H ^ m * ay) := by
      rw [show (H * G ^ 6) ^ m = H ^ m * G ^ (6 * m) by rw [mul_pow, ← pow_mul],
          show (MvPolynomial.X i * G) ^ (k + nx) = (MvPolynomial.X i * G) ^ k * (MvPolynomial.X i * G) ^ nx by rw [pow_add]]
      ring
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, ← pow_mul]
    exact hL.trans ((congrArg (((MvPolynomial.X i * G) ^ (6 * m) * G ^ (6 * m)) * ·) hc').trans hR.symm)

end UnivChartProofs

end FptCyclicHomotopy

end

universe u

theorem solution : FptCyclicHomotopy.CyclicUnivChartProp.{u} where
  tkAwayXiGMap_bijective := @FptCyclicHomotopy.tkAwayXiGMap_bijective.{u}
  tkAwayXiGMap_ofBase := @FptCyclicHomotopy.tkAwayXiGMap_ofBase.{u}
  tkAwayXiGMap_deckAut := @FptCyclicHomotopy.tkAwayXiGMap_deckAut.{u}
  tkAwayXiGMap_awayMap_H := @FptCyclicHomotopy.tkAwayXiGMap_awayMap_H.{u}
  isLocalization_away_hInAway := fun K _ _ => FptCyclicHomotopy.isLocalization_away_hInAway.{u} K
