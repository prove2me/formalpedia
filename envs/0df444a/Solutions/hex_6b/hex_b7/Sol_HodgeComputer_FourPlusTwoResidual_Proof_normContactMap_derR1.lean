-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_derR1
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:09:06.813258+00:00
-- url     : https://prove2.me/submissions/471694ad-fa3c-4634-abcc-2ada172026b3

import Definitions.hex_18.hex_8e.Def_HodgeComputerFPT_NormContactMap_R1

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

theorem locR0ToR1_bijective : Function.Bijective locR0ToR1 := by
  constructor
  · intro x y hxy
    obtain ⟨⟨a1, ⟨_, k1, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sOpenR0) x
    obtain ⟨⟨a2, ⟨_, k2, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sOpenR0) y
    dsimp only at hxy ⊢
    let m1 : Submonoid.powers sOpenR0 := ⟨sOpenR0 ^ k1, ⟨k1, rfl⟩⟩
    let m2 : Submonoid.powers sOpenR0 := ⟨sOpenR0 ^ k2, ⟨k2, rfl⟩⟩
    have hmul : r0ToR1 (a1 * sOpenR0 ^ k2) = r0ToR1 (a2 * sOpenR0 ^ k1) := by
      have h1 : algebraMap R0 (Localization.Away sOpenR0) a1 =
          IsLocalization.mk' (Localization.Away sOpenR0) a1 m1 *
            algebraMap R0 (Localization.Away sOpenR0) (sOpenR0 ^ k1) :=
        (IsLocalization.mk'_spec' (Localization.Away sOpenR0) a1 m1).symm.trans (mul_comm _ _)
      have h2 : algebraMap R0 (Localization.Away sOpenR0) a2 =
          IsLocalization.mk' (Localization.Away sOpenR0) a2 m2 *
            algebraMap R0 (Localization.Away sOpenR0) (sOpenR0 ^ k2) :=
        (IsLocalization.mk'_spec' (Localization.Away sOpenR0) a2 m2).symm.trans (mul_comm _ _)
      rw [← locR0ToR1_algebraMap, ← locR0ToR1_algebraMap]
      simp only [map_mul, h1, h2]
      change (locR0ToR1 (IsLocalization.mk' (Localization.Away sOpenR0) a1 m1) *
          locR0ToR1 (algebraMap R0 (Localization.Away sOpenR0) (sOpenR0 ^ k1))) *
          locR0ToR1 (algebraMap R0 (Localization.Away sOpenR0) (sOpenR0 ^ k2)) =
        (locR0ToR1 (IsLocalization.mk' (Localization.Away sOpenR0) a2 m2) *
          locR0ToR1 (algebraMap R0 (Localization.Away sOpenR0) (sOpenR0 ^ k2))) *
          locR0ToR1 (algebraMap R0 (Localization.Away sOpenR0) (sOpenR0 ^ k1))
      rw [hxy]; ring
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg (algebraMap R0 (Localization.Away sOpenR0)) (by
      change sOpenR0 ^ k2 * a1 = sOpenR0 ^ k1 * a2
      rw [mul_comm, mul_comm (sOpenR0 ^ k1), r0ToR1_injective hmul])
  · intro y
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers sOpen) y
    dsimp only
    obtain ⟨n, j, hnj⟩ := sOpen_clears_O0_to_R0 b
    let mjk : Submonoid.powers sOpenR0 := ⟨sOpenR0 ^ (j + k), ⟨j + k, rfl⟩⟩
    refine ⟨IsLocalization.mk' (Localization.Away sOpenR0) n mjk, ?_⟩
    apply r1ToLGamma_injective
    have hsne : (algebraMap O0Ring LGamma sOpen) ^ (j + k) ≠ 0 :=
      pow_ne_zero (j + k) (fun h0 => sOpen_ne_zero (o0_algebraMap_injective (h0.trans (map_zero _).symm)))
    apply mul_left_cancel₀ hsne
    have h1 := congrArg (fun u => r1ToLGamma (locR0ToR1 u))
      (IsLocalization.mk'_spec' (Localization.Away sOpenR0) n mjk)
    rw [map_mul, map_mul, locR0ToR1_algebraMap, locR0ToR1_algebraMap, map_pow, map_pow,
      r0ToR1_sOpenR0, r1ToLGamma_algebraMap, r1ToLGamma_r0ToR1] at h1
    have h2 := congrArg r1ToLGamma (IsLocalization.mk'_spec' R1 b (⟨sOpen ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers sOpen))
    rw [map_mul, r1ToLGamma_algebraMap, r1ToLGamma_algebraMap, map_pow] at h2
    rw [h1, ← hnj, pow_add, mul_assoc, h2]

theorem psiPoly_zVarsR1_eq_genericH :
    psiPoly zVarsR1 = MvPolynomial.map (algebraMap K R1) FptSymbols.genericH := by
  have hz : (fun j : Fin 45 => zPolyToR1 (zVars j)) = zVarsR1 := by
    funext j; simp [zVars, zPolyToR1]
  have h1 : MvPolynomial.map zPolyToR1 (psiPoly zVars) = psiPoly zVarsR1 := by
    rw [map_psiPoly, hz]
  rw [← h1, ← map_universalH_psiPullback, MvPolynomial.map_map]
  have hcomp : zPolyToR1.comp (psiPullback ℂ).toRingHom =
      (algebraMap K R1).comp (algebraMap FptSymbols.ParamPoly K) := by
    apply MvPolynomial.ringHom_ext
    · intro c; exact zPolyToR1_comp_psiPullback (MvPolynomial.C c)
    · intro e; exact zPolyToR1_comp_psiPullback (MvPolynomial.X e)
  rw [hcomp, ← MvPolynomial.map_map]
  rfl

/-- Elementary quotient-rule extension of any `R`-derivation `D : A → B` along an `R`-algebra
localization `A → S`, returning both the extended derivation and its agreement on `A`. -/
theorem exists_derivation_of_localization {R A S B : Type*} [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A S] [IsScalarTower R A S]
    (M : Submonoid A) [IsLocalization M S]
    (f : A →+* B) (hfM : ∀ m ∈ M, IsUnit (f m))
    (hfR : ∀ r : R, f (algebraMap R A r) = algebraMap R B r)
    (D : A → B) (hD_add : ∀ x y, D (x + y) = D x + D y)
    (hD_mul : ∀ x y, D (x * y) = f x * D y + f y * D x)
    (hD_alg : ∀ r : R, D (algebraMap R A r) = 0) :
    letI : Algebra S B := (IsLocalization.lift (M := M) (g := f) (fun y => hfM y.1 y.2)).toAlgebra
    ∃ D' : Derivation R S B, ∀ a : A, D' (algebraMap A S a) = D a := by
  let g : S →+* B := IsLocalization.lift (M := M) (g := f) (fun y => hfM y.1 y.2)
  let _ : Algebra S B := g.toAlgebra
  have hg_alg : ∀ a : A, g (algebraMap A S a) = f a := IsLocalization.lift_eq (M := M) _
  have hD_lift : ∀ (a1 a2 : A) (m1 m2 : M),
      IsLocalization.mk' S a1 m1 = IsLocalization.mk' S a2 m2 →
      (hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1) =
        (hfM m2.1 m2.2).unit⁻¹.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1) := by
    intro a1 a2 m1 m2 hmk
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := M) (S := S) (IsLocalization.mk'_eq_iff_eq.mp hmk)
    have hc' : c.1 * (a1 * m2.1) = c.1 * (a2 * m1.1) := by
      have hc1 : c.1 * (m2.1 * a1) = c.1 * (m1.1 * a2) := hc
      linear_combination hc1
    have hD_eq := congrArg D hc'
    simp only [hD_mul, map_mul] at hD_eq
    have hfc_eq : f c.1 * (f a1 * f m2.1) = f c.1 * (f a2 * f m1.1) := by
      simpa only [map_mul] using congrArg f hc'
    have huC := hfM c.1 c.2
    have hfm : f a1 * f m2.1 = f a2 * f m1.1 := huC.mul_left_cancel hfc_eq
    have hstep1 : f c.1 * (f a1 * D m2.1 + f m2.1 * D a1) =
        f c.1 * (f a2 * D m1.1 + f m1.1 * D a2) := by
      have h1 : f c.1 * (f a1 * D m2.1 + f m2.1 * D a1) + f a1 * f m2.1 * D c.1 =
          f c.1 * (f a2 * D m1.1 + f m1.1 * D a2) + f a2 * f m1.1 * D c.1 := by
        linear_combination hD_eq
      rw [hfm] at h1
      exact add_right_cancel h1
    have hstep2 : f a1 * D m2.1 + f m2.1 * D a1 = f a2 * D m1.1 + f m1.1 * D a2 :=
      huC.mul_left_cancel hstep1
    have hcross : f m2.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1) =
        f m1.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1) := by
      calc
        f m2.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1)
          = f m1.1 * f m2.1 * (f m2.1 * D a1) - f m2.1 * (f a1 * f m2.1) * D m1.1 := by ring
        _ = f m1.1 * f m2.1 * (f m2.1 * D a1) - f m2.1 * (f a2 * f m1.1) * D m1.1 := by rw [hfm]
        _ = f m1.1 * f m2.1 * (f m2.1 * D a1 - f a2 * D m1.1) := by ring
        _ = f m1.1 * f m2.1 * (f m1.1 * D a2 - f a1 * D m2.1) := by
          congr 1; linear_combination hstep2
        _ = f m1.1 ^ 2 * (f m2.1 * D a2) - f m1.1 * (f a1 * f m2.1) * D m2.1 := by ring
        _ = f m1.1 ^ 2 * (f m2.1 * D a2) - f m1.1 * (f a2 * f m1.1) * D m2.1 := by rw [hfm]
        _ = f m1.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1) := by ring
    have hu1 : (hfM m1.1 m1.2).unit⁻¹.1 * f m1.1 = 1 := (hfM m1.1 m1.2).val_inv_mul
    have hu2 : (hfM m2.1 m2.2).unit⁻¹.1 * f m2.1 = 1 := (hfM m2.1 m2.2).val_inv_mul
    have hinv := congrArg (fun z => (hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (hfM m2.1 m2.2).unit⁻¹.1 ^ 2 * z) hcross
    have hL : (hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (hfM m2.1 m2.2).unit⁻¹.1 ^ 2 *
        (f m2.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1)) =
        (hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1) := by
      have : ((hfM m2.1 m2.2).unit⁻¹.1 * f m2.1) ^ 2 = 1 := by rw [hu2, one_pow]
      linear_combination (hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1) * this
    have hR : (hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (hfM m2.1 m2.2).unit⁻¹.1 ^ 2 *
        (f m1.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1)) =
        (hfM m2.1 m2.2).unit⁻¹.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1) := by
      have : ((hfM m1.1 m1.2).unit⁻¹.1 * f m1.1) ^ 2 = 1 := by rw [hu1, one_pow]
      linear_combination (hfM m2.1 m2.2).unit⁻¹.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1) * this
    rw [hL, hR] at hinv
    exact hinv
  let toFun : S → B := fun s =>
    let p := Classical.choose (IsLocalization.mk'_surjective M s)
    (hfM p.2.1 p.2.2).unit⁻¹.1 ^ 2 * (f p.2.1 * D p.1 - f p.1 * D p.2.1)
  have htoFun_mk' : ∀ (a : A) (m : M),
      toFun (IsLocalization.mk' S a m) =
        (hfM m.1 m.2).unit⁻¹.1 ^ 2 * (f m.1 * D a - f a * D m.1) := by
    intro a m
    let p := Classical.choose (IsLocalization.mk'_surjective M (IsLocalization.mk' S a m))
    have hspec : IsLocalization.mk' S p.1 p.2 = IsLocalization.mk' S a m :=
      Classical.choose_spec (IsLocalization.mk'_surjective M (IsLocalization.mk' S a m))
    exact hD_lift p.1 a p.2 m hspec
  have htoFun_alg : ∀ a : A, toFun (algebraMap A S a) = D a := by
    intro a
    rw [← IsLocalization.mk'_one (M := M) S a, htoFun_mk']
    have hD1 : D 1 = 0 := by
      have := hD_alg 1
      rwa [map_one] at this
    have hu1 : (hfM (1 : M).1 (1 : M).2).unit⁻¹.1 = 1 := by
      have h := (hfM (1 : M).1 (1 : M).2).val_inv_mul
      change (hfM (1 : M).1 (1 : M).2).unit⁻¹.1 * f 1 = 1 at h
      rwa [map_one, mul_one] at h
    rw [hu1, one_pow, one_mul]
    change f 1 * D a - f a * D 1 = D a
    rw [map_one, hD1, one_mul, mul_zero, sub_zero]
  have hadd : ∀ x y : S, toFun (x + y) = toFun x + toFun y := by
    intro x y
    obtain ⟨⟨a1, m1⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    obtain ⟨⟨a2, m2⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    dsimp only
    rw [← IsLocalization.mk'_add, htoFun_mk', htoFun_mk', htoFun_mk']
    have hu1 : (hfM m1.1 m1.2).unit⁻¹.1 * f m1.1 = 1 := (hfM m1.1 m1.2).val_inv_mul
    have hu2 : (hfM m2.1 m2.2).unit⁻¹.1 * f m2.1 = 1 := (hfM m2.1 m2.2).val_inv_mul
    have hu12 : (hfM (m1 * m2).1 (m1 * m2).2).unit⁻¹.1 * (f m1.1 * f m2.1) = 1 := by
      simpa only [Submonoid.coe_mul, map_mul] using (hfM (m1 * m2).1 (m1 * m2).2).val_inv_mul
    have hinv12 : (hfM (m1 * m2).1 (m1 * m2).2).unit⁻¹.1 =
        (hfM m1.1 m1.2).unit⁻¹.1 * (hfM m2.1 m2.2).unit⁻¹.1 := by
      have hu12_eq : (hfM (m1 * m2).1 (m1 * m2).2).unit⁻¹.1 * f (m1 * m2).1 =
          ((hfM m1.1 m1.2).unit⁻¹.1 * (hfM m2.1 m2.2).unit⁻¹.1) * f (m1 * m2).1 := by
        rw [(hfM (m1 * m2).1 (m1 * m2).2).val_inv_mul]
        change 1 = ((hfM m1.1 m1.2).unit⁻¹.1 * (hfM m2.1 m2.2).unit⁻¹.1) * f (m1.1 * m2.1)
        rw [map_mul]
        linear_combination -hu1 - (hfM m1.1 m1.2).unit⁻¹.1 * f m1.1 * hu2
      exact (hfM (m1 * m2).1 (m1 * m2).2).mul_right_cancel hu12_eq
    rw [hinv12]
    simp only [Submonoid.coe_mul, map_add, map_mul, hD_add, hD_mul]
    linear_combination
      ((hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1)) *
        ((hfM m2.1 m2.2).unit⁻¹.1 * f m2.1 + 1) * hu2 +
      ((hfM m2.1 m2.2).unit⁻¹.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1)) *
        ((hfM m1.1 m1.2).unit⁻¹.1 * f m1.1 + 1) * hu1
  have hleib : ∀ x y : S, toFun (x * y) = x • toFun y + y • toFun x := by
    intro x y
    obtain ⟨⟨a1, m1⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    obtain ⟨⟨a2, m2⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    dsimp only
    rw [← IsLocalization.mk'_mul, htoFun_mk', htoFun_mk', htoFun_mk']
    have hg1 : g (IsLocalization.mk' S a1 m1) = f a1 * (hfM m1.1 m1.2).unit⁻¹.1 := by
      have hspec := congrArg g (IsLocalization.mk'_spec' S a1 m1)
      rw [map_mul, hg_alg, hg_alg] at hspec
      have hu1 : (hfM m1.1 m1.2).unit⁻¹.1 * f m1.1 = 1 := (hfM m1.1 m1.2).val_inv_mul
      calc
        g (IsLocalization.mk' S a1 m1)
          = ((hfM m1.1 m1.2).unit⁻¹.1 * f m1.1) * g (IsLocalization.mk' S a1 m1) := by rw [hu1, one_mul]
        _ = (hfM m1.1 m1.2).unit⁻¹.1 * (f m1.1 * g (IsLocalization.mk' S a1 m1)) := by ring
        _ = (hfM m1.1 m1.2).unit⁻¹.1 * f a1 := by rw [hspec]
        _ = f a1 * (hfM m1.1 m1.2).unit⁻¹.1 := mul_comm _ _
    have hg2 : g (IsLocalization.mk' S a2 m2) = f a2 * (hfM m2.1 m2.2).unit⁻¹.1 := by
      have hspec := congrArg g (IsLocalization.mk'_spec' S a2 m2)
      rw [map_mul, hg_alg, hg_alg] at hspec
      have hu2 : (hfM m2.1 m2.2).unit⁻¹.1 * f m2.1 = 1 := (hfM m2.1 m2.2).val_inv_mul
      calc
        g (IsLocalization.mk' S a2 m2)
          = ((hfM m2.1 m2.2).unit⁻¹.1 * f m2.1) * g (IsLocalization.mk' S a2 m2) := by rw [hu2, one_mul]
        _ = (hfM m2.1 m2.2).unit⁻¹.1 * (f m2.1 * g (IsLocalization.mk' S a2 m2)) := by ring
        _ = (hfM m2.1 m2.2).unit⁻¹.1 * f a2 := by rw [hspec]
        _ = f a2 * (hfM m2.1 m2.2).unit⁻¹.1 := mul_comm _ _
    have hu1 : (hfM m1.1 m1.2).unit⁻¹.1 * f m1.1 = 1 := (hfM m1.1 m1.2).val_inv_mul
    have hu2 : (hfM m2.1 m2.2).unit⁻¹.1 * f m2.1 = 1 := (hfM m2.1 m2.2).val_inv_mul
    have hinv12 : (hfM (m1 * m2).1 (m1 * m2).2).unit⁻¹.1 =
        (hfM m1.1 m1.2).unit⁻¹.1 * (hfM m2.1 m2.2).unit⁻¹.1 := by
      have hu12_eq : (hfM (m1 * m2).1 (m1 * m2).2).unit⁻¹.1 * f (m1 * m2).1 =
          ((hfM m1.1 m1.2).unit⁻¹.1 * (hfM m2.1 m2.2).unit⁻¹.1) * f (m1 * m2).1 := by
        rw [(hfM (m1 * m2).1 (m1 * m2).2).val_inv_mul]
        change 1 = ((hfM m1.1 m1.2).unit⁻¹.1 * (hfM m2.1 m2.2).unit⁻¹.1) * f (m1.1 * m2.1)
        rw [map_mul]
        linear_combination -hu1 - (hfM m1.1 m1.2).unit⁻¹.1 * f m1.1 * hu2
      exact (hfM (m1 * m2).1 (m1 * m2).2).mul_right_cancel hu12_eq
    change _ = g (IsLocalization.mk' S a1 m1) * _ + g (IsLocalization.mk' S a2 m2) * _
    rw [hg1, hg2, hinv12]
    simp only [Submonoid.coe_mul, map_mul, hD_mul]
    linear_combination
      (hfM m1.1 m1.2).unit⁻¹.1 * f a1 * (hfM m2.1 m2.2).unit⁻¹.1 ^ 2 * (f m2.1 * D a2 - f a2 * D m2.1) * hu1 +
      (hfM m2.1 m2.2).unit⁻¹.1 * f a2 * (hfM m1.1 m1.2).unit⁻¹.1 ^ 2 * (f m1.1 * D a1 - f a1 * D m1.1) * hu2
  have hmap_smul : ∀ (r : R) (x : S), toFun (r • x) = r • toFun x := by
    intro r x
    rw [Algebra.smul_def, hleib, IsScalarTower.algebraMap_apply R A S, htoFun_alg, hD_alg,
      smul_zero, add_zero, Algebra.smul_def, Algebra.smul_def]
    change g (algebraMap A S (algebraMap R A r)) * toFun x = algebraMap R B r * toFun x
    rw [hg_alg, hfR]
  exact
    ⟨{ toFun := toFun
       map_add' := hadd
       map_smul' := hmap_smul
       map_one_eq_zero' := by
         have := htoFun_alg 1
         rw [map_one] at this
         have hD1 := hD_alg 1
         rw [map_one] at hD1
         exact this.trans hD1
       leibniz' := hleib }, htoFun_alg⟩

/-- Existence of the exact `K`-derivation `d/dt : Derivation K R₁ R₁` along `U₁`. -/
theorem exists_derR1 :
    ∃ D : Derivation K R1 R1,
      ∀ j : Fin 45, D (zVarsR1 j) = zPolyToR1 (vPoly j) * isUnit_zPolyToR1_deltaJac.unit⁻¹.1 := by
  let invΔ : R1 := isUnit_zPolyToR1_deltaJac.unit⁻¹.1
  let dZ : ZPoly → R1 := fun p =>
    ∑ j : Fin 45, zPolyToR1 (vPoly j) * invΔ * zPolyToR1 (MvPolynomial.pderiv j p)
  have hdZ_add : ∀ x y, dZ (x + y) = dZ x + dZ y := fun x y => by
    simp only [dZ, map_add, mul_add, Finset.sum_add_distrib]
  have hdZ_mul : ∀ x y, dZ (x * y) = zPolyToR1 x * dZ y + zPolyToR1 y * dZ x := fun x y => by
    simp only [dZ, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  have hdZ_C : ∀ c : ℂ, dZ (algebraMap ℂ ZPoly c) = 0 := fun c => by
    apply Finset.sum_eq_zero; intro j _
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C, map_zero, mul_zero]
  have hdZ_psi : ∀ a : FptSymbols.ParamPoly, dZ (psiPullback ℂ a) = 0 := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simpa [psiPullback, MvPolynomial.aeval_C] using hdZ_C c
    | add p q hp hq => rw [map_add, hdZ_add, hp, hq, add_zero]
    | mul_X p e ih =>
      rw [map_mul, hdZ_mul, ih, mul_zero, add_zero]
      have hX : dZ (psiPullback ℂ (MvPolynomial.X e)) = 0 := by
        simp only [psiPullback, MvPolynomial.aeval_X, dZ, pderiv_psiCoordPoly_eq_psiJac]
        have h0 := congrArg zPolyToR1 (congrFun psiJac_mulVec_vPoly e)
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_zero, Pi.zero_apply] at h0
        have h1 : (∑ j : Fin 45, zPolyToR1 (vPoly j) * invΔ * zPolyToR1 (psiJac zVars e j)) =
            invΔ * ∑ j : Fin 45, zPolyToR1 (psiJac zVars e j) * zPolyToR1 (vPoly j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1, h0, mul_zero]
      rw [hX, mul_zero]
  have hpsiUnit : ∀ m ∈ psiSubmonoid, IsUnit (zPolyToR1 m) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero] at hp
    change IsUnit (zPolyToR1 (psiPullback ℂ p))
    rw [zPolyToR1_comp_psiPullback]
    have hpK : algebraMap FptSymbols.ParamPoly K p ≠ 0 :=
      fun h0 => hp (IsFractionRing.injective FptSymbols.ParamPoly K (h0.trans (map_zero _).symm))
    exact (isUnit_iff_ne_zero.mpr hpK).map (algebraMap K R1)
  let _ : Algebra ℂ R1 := ((algebraMap K R1).comp (algebraMap ℂ K)).toAlgebra
  let _ : Algebra R0 R1 := (IsLocalization.lift (M := psiSubmonoid) (g := zPolyToR1) (fun y => hpsiUnit y.1 y.2)).toAlgebra
  obtain ⟨derR0C, hderR0_alg⟩ :=
    exists_derivation_of_localization (R := ℂ) (A := ZPoly) (S := R0) (B := R1) psiSubmonoid
      zPolyToR1 hpsiUnit (fun c => by
        rw [MvPolynomial.algebraMap_eq, zPolyToR1, MvPolynomial.eval₂Hom_C]; rfl)
      dZ hdZ_add hdZ_mul hdZ_C
  have hderR0_K : ∀ c : K, derR0C (algebraMap K R0 c) = 0 := by
    intro c
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors FptSymbols.ParamPoly) c
    dsimp only
    have hspec := congrArg (fun u => algebraMap K R0 u) (IsLocalization.mk'_spec' K a b)
    rw [map_mul] at hspec
    have hD := congrArg derR0C hspec
    rw [Derivation.leibniz] at hD
    have hkb : ∀ p : FptSymbols.ParamPoly,
        algebraMap K R0 (algebraMap FptSymbols.ParamPoly K p) = algebraMap ZPoly R0 (psiPullback ℂ p) :=
      fun p => IsLocalization.map_eq (M := nonZeroDivisors FptSymbols.ParamPoly) (T := psiSubmonoid)
        (S := K) (Q := R0) (g := (psiPullback ℂ).toRingHom) (fun x hx => ⟨x, hx, rfl⟩) p
    rw [hkb a, hkb b, hderR0_alg, hderR0_alg, hdZ_psi, hdZ_psi, smul_zero, add_zero] at hD
    have hbUnit : IsUnit (zPolyToR1 (psiPullback ℂ b.1)) := hpsiUnit _ ⟨b.1, b.2, rfl⟩
    have hsmul : algebraMap ZPoly R0 (psiPullback ℂ b.1) • derR0C (algebraMap K R0 (IsLocalization.mk' K a b)) =
        zPolyToR1 (psiPullback ℂ b.1) * derR0C (algebraMap K R0 (IsLocalization.mk' K a b)) := by
      change (IsLocalization.lift (M := psiSubmonoid) (g := zPolyToR1) (fun y => hpsiUnit y.1 y.2))
        (algebraMap ZPoly R0 (psiPullback ℂ b.1)) * _ = _
      rw [IsLocalization.lift_eq]
    rw [hsmul] at hD
    exact hbUnit.mul_left_cancel (hD.trans (mul_zero _).symm)
  -- Lift from `R0` to `Localization.Away sOpenR0`, then transport across `locR0ToR1`:
  have hsOpenUnit : ∀ m ∈ Submonoid.powers sOpenR0, IsUnit (r0ToR1 m) := by
    rintro _ ⟨k, rfl⟩
    rw [map_pow, r0ToR1_sOpenR0]
    exact (IsLocalization.Away.algebraMap_isUnit sOpen).pow k
  obtain ⟨derLoc, hderLoc_alg⟩ :=
    exists_derivation_of_localization (R := K) (A := R0) (S := Localization.Away sOpenR0) (B := R1)
      (Submonoid.powers sOpenR0) r0ToR1 hsOpenUnit r0ToR1_algebraMap_K
      (fun x => derR0C x) (fun x y => map_add derR0C x y)
      (fun x y => by
        rw [Derivation.leibniz]
        have hl : IsLocalization.lift (M := psiSubmonoid) (S := R0) (g := zPolyToR1) (fun y => hpsiUnit y.1 y.2) = r0ToR1 := by
          apply IsLocalization.ringHom_ext psiSubmonoid
          apply RingHom.ext; intro p
          rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.lift_eq, r0ToR1_algebraMap]
        change (IsLocalization.lift (M := psiSubmonoid) (S := R0) (g := zPolyToR1) (fun y => hpsiUnit y.1 y.2) x) * derR0C y +
          (IsLocalization.lift (M := psiSubmonoid) (S := R0) (g := zPolyToR1) (fun y => hpsiUnit y.1 y.2) y) * derR0C x = _
        rw [congrArg (fun φ => φ x) hl, congrArg (fun φ => φ y) hl])
      hderR0_K
  let e : Localization.Away sOpenR0 ≃+* R1 := RingEquiv.ofBijective locR0ToR1 locR0ToR1_bijective
  have he_eq : ∀ u, e u = locR0ToR1 u := fun _ => rfl
  have hlift_eq : IsLocalization.lift (M := Submonoid.powers sOpenR0) (S := Localization.Away sOpenR0)
      (g := r0ToR1) (fun y => hsOpenUnit y.1 y.2) = locR0ToR1 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers sOpenR0)
    apply RingHom.ext; intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.lift_eq, locR0ToR1_algebraMap]
  have he_K : ∀ c : K, e.symm (algebraMap K R1 c) = algebraMap K (Localization.Away sOpenR0) c := by
    intro c
    apply e.injective
    rw [e.apply_symm_apply, he_eq, IsScalarTower.algebraMap_apply K R0 (Localization.Away sOpenR0),
      locR0ToR1_algebraMap, r0ToR1_algebraMap_K]
  let _ : Algebra (Localization.Away sOpenR0) R1 :=
    (IsLocalization.lift (M := Submonoid.powers sOpenR0) (S := Localization.Away sOpenR0)
      (g := r0ToR1) (fun y => hsOpenUnit y.1 y.2)).toAlgebra
  let D : Derivation K R1 R1 :=
    { toFun := fun x => derLoc (e.symm x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by
        change derLoc (e.symm (c • x)) = c • derLoc (e.symm x)
        rw [Algebra.smul_def, map_mul, he_K, ← Algebra.smul_def, Derivation.map_smul]
      map_one_eq_zero' := by
        change derLoc (e.symm 1) = 0
        rw [map_one, Derivation.map_one_eq_zero]
      leibniz' := fun x y => by
        change derLoc (e.symm (x * y)) = x • derLoc (e.symm y) + y • derLoc (e.symm x)
        rw [map_mul, Derivation.leibniz]
        change IsLocalization.lift (M := Submonoid.powers sOpenR0) (S := Localization.Away sOpenR0)
            (g := r0ToR1) (fun y => hsOpenUnit y.1 y.2) (e.symm x) * derLoc (e.symm y) +
          IsLocalization.lift (M := Submonoid.powers sOpenR0) (S := Localization.Away sOpenR0)
            (g := r0ToR1) (fun y => hsOpenUnit y.1 y.2) (e.symm y) * derLoc (e.symm x) =
          x * derLoc (e.symm y) + y * derLoc (e.symm x)
        rw [congrArg (fun φ => φ (e.symm x)) hlift_eq, congrArg (fun φ => φ (e.symm y)) hlift_eq]
        have h1 : locR0ToR1 (e.symm x) = x := e.apply_symm_apply x
        have h2 : locR0ToR1 (e.symm y) = y := e.apply_symm_apply y
        rw [h1, h2] }
  refine ⟨D, fun j => ?_⟩
  have hz_eq : e.symm (zVarsR1 j) = algebraMap R0 (Localization.Away sOpenR0) (algebraMap ZPoly R0 (MvPolynomial.X j)) := by
    apply e.injective
    rw [e.apply_symm_apply, he_eq, locR0ToR1_algebraMap, r0ToR1_algebraMap]
    simp [zPolyToR1]
  change derLoc (e.symm (zVarsR1 j)) = _
  rw [hz_eq, hderLoc_alg, hderR0_alg]
  simp only [dZ]
  rw [Finset.sum_eq_single j]
  · rw [MvPolynomial.pderiv_X_self, map_one, mul_one]
  · intro i _ hi
    rw [MvPolynomial.pderiv_X_of_ne hi.symm, map_zero, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private theorem kaehler_D_zPolyToR1 (p : ZPoly) :
    KaehlerDifferential.D K R1 (zPolyToR1 p) =
      ∑ j : Fin 45, zPolyToR1 (MvPolynomial.pderiv j p) • KaehlerDifferential.D K R1 (zVarsR1 j) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : zPolyToR1 (MvPolynomial.C c) = algebraMap K R1 (algebraMap ℂ K c) :=
      MvPolynomial.eval₂Hom_C _ _ c
    rw [hC, Derivation.map_algebraMap]
    symm; apply Finset.sum_eq_zero; intro j _
    rw [MvPolynomial.pderiv_C, map_zero, zero_smul]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j ih =>
    have hX : zPolyToR1 (MvPolynomial.X j) = zVarsR1 j := MvPolynomial.eval₂Hom_X' _ _ j
    rw [map_mul, Derivation.leibniz, ih, hX]
    simp_rw [Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, hX, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
      smul_smul]
    have h1 : (∑ i : Fin 45, (zPolyToR1 p * zPolyToR1 (MvPolynomial.pderiv i (MvPolynomial.X j))) •
        KaehlerDifferential.D K R1 (zVarsR1 i)) =
        zPolyToR1 p • KaehlerDifferential.D K R1 (zVarsR1 j) := by
      rw [Finset.sum_eq_single j]
      · rw [MvPolynomial.pderiv_X_self, map_one, mul_one]
      · intro i _ hi
        rw [MvPolynomial.pderiv_X_of_ne hi.symm, map_zero, mul_zero, zero_smul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have h2 : (∑ i : Fin 45, (zVarsR1 j * zPolyToR1 (MvPolynomial.pderiv i p)) •
        KaehlerDifferential.D K R1 (zVarsR1 i)) =
        ∑ i : Fin 45, (zPolyToR1 (MvPolynomial.pderiv i p) * zVarsR1 j) •
          KaehlerDifferential.D K R1 (zVarsR1 i) :=
      Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    rw [h1, h2, add_comm]

private theorem kaehler_D_eq_der_smul (D : Derivation K R1 R1)
    (hD : ∀ j : Fin 45, D (zVarsR1 j) = zPolyToR1 (vPoly j) * isUnit_zPolyToR1_deltaJac.unit⁻¹.1)
    (x : R1) :
    KaehlerDifferential.D K R1 x = D x • KaehlerDifferential.D K R1 tParamR1 := by
  have hDt : D tParamR1 = 1 := by
    rw [tParamR1, hD]
    have hv43 : vPoly ⟨43, by omega⟩ = deltaJac := by simp [vPoly]
    rw [hv43]
    exact isUnit_zPolyToR1_deltaJac.mul_val_inv
  let Δ : Derivation K R1 (KaehlerDifferential K R1) :=
    { toFun := fun x => KaehlerDifferential.D K R1 x - D x • KaehlerDifferential.D K R1 tParamR1
      map_add' := fun x y => by simp only [map_add, add_smul]; abel
      map_smul' := fun c x => by
        rw [Derivation.map_smul, Derivation.map_smul, smul_sub, smul_assoc]
        rfl
      map_one_eq_zero' := by
        change KaehlerDifferential.D K R1 1 - D 1 • KaehlerDifferential.D K R1 tParamR1 = 0
        rw [Derivation.map_one_eq_zero, Derivation.map_one_eq_zero, zero_smul, sub_zero]
      leibniz' := fun x y => by
        change KaehlerDifferential.D K R1 (x * y) - D (x * y) • KaehlerDifferential.D K R1 tParamR1 =
          x • (KaehlerDifferential.D K R1 y - D y • KaehlerDifferential.D K R1 tParamR1) +
          y • (KaehlerDifferential.D K R1 x - D x • KaehlerDifferential.D K R1 tParamR1)
        rw [Derivation.leibniz, Derivation.leibniz]
        simp only [smul_eq_mul, add_smul, smul_sub, mul_smul]
        abel }
  have hΔ_zVar : ∀ j : Fin 45, Δ (zVarsR1 j) = 0 := by
    have hrel : ∀ e : Fin 44,
        ∑ j : Fin 45, zPolyToR1 (psiJac zVars e j) • KaehlerDifferential.D K R1 (zVarsR1 j) = 0 := by
      intro e
      have h0 : KaehlerDifferential.D K R1 (zPolyToR1 (psiCoordPoly ℂ e)) = 0 := by
        have hp : psiCoordPoly ℂ e = psiPullback ℂ (MvPolynomial.X e) := by simp [psiPullback]
        rw [hp, zPolyToR1_comp_psiPullback, Derivation.map_algebraMap]
      rw [kaehler_D_zPolyToR1] at h0
      simpa only [pderiv_psiCoordPoly_eq_psiJac] using h0
    let M : Matrix (Fin 44) (Fin 44) R1 :=
      zPolyToR1.mapMatrix ((psiJac zVars).submatrix id pivCols)
    have hMdet : M.det = zPolyToR1 deltaJac := (RingHom.map_det zPolyToR1 _).symm
    have hMrel : ∀ e : Fin 44,
        ∑ i : Fin 44, M e i • KaehlerDifferential.D K R1 (zVarsR1 (pivCols i)) =
          -(zPolyToR1 (psiJac zVars e ⟨43, by omega⟩) • KaehlerDifferential.D K R1 tParamR1) := by
      intro e
      have he := hrel e
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨43, by omega⟩ : Fin 45))] at he
      have hbij : ∑ j ∈ Finset.univ.erase (⟨43, by omega⟩ : Fin 45),
            zPolyToR1 (psiJac zVars e j) • KaehlerDifferential.D K R1 (zVarsR1 j) =
          ∑ i : Fin 44, M e i • KaehlerDifferential.D K R1 (zVarsR1 (pivCols i)) := by
        refine (Finset.sum_bij (fun i _ => pivCols i) ?_ ?_ ?_ ?_).symm
        · intro i _; exact Finset.mem_erase.mpr ⟨pivCols_ne_43 i, Finset.mem_univ _⟩
        · intro a _ b _ hab; exact pivCols_injective hab
        · intro j hj
          have hne : j.val ≠ 43 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
          exact ⟨if hlt : j.val < 43 then ⟨j.val, by omega⟩ else ⟨43, by omega⟩, Finset.mem_univ _,
            pivCols_of_ne_43 j hne⟩
        · intro i _; rfl
      rw [hbij] at he
      exact eq_neg_of_add_eq_zero_right he
    intro j
    by_cases hj : j.val = 43
    · have hj' : j = ⟨43, by omega⟩ := Fin.ext hj
      rw [hj']
      change KaehlerDifferential.D K R1 tParamR1 - D tParamR1 • KaehlerDifferential.D K R1 tParamR1 = 0
      rw [hDt, one_smul, sub_self]
    · let i0 : Fin 44 := if hlt : j.val < 43 then ⟨j.val, by omega⟩ else ⟨43, by omega⟩
      have hpiv : pivCols i0 = j := pivCols_of_ne_43 j hj
      rw [← hpiv]
      have hcramer : M.det • KaehlerDifferential.D K R1 (zVarsR1 (pivCols i0)) =
          zPolyToR1 (vPoly (pivCols i0)) • KaehlerDifferential.D K R1 tParamR1 := by
        have hsumL : ∑ e : Fin 44, M.adjugate i0 e •
            (∑ i : Fin 44, M e i • KaehlerDifferential.D K R1 (zVarsR1 (pivCols i))) =
            M.det • KaehlerDifferential.D K R1 (zVarsR1 (pivCols i0)) := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_smul]
          rw [Finset.sum_eq_single i0]
          · congr 1
            have hEntry := congrFun (congrFun (Matrix.adjugate_mul M) i0) i0
            simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
              mul_one] using hEntry
          · intro i _ hi
            have hEntry := congrFun (congrFun (Matrix.adjugate_mul M) i0) i
            have h0 : ∑ e : Fin 44, M.adjugate i0 e * M e i = 0 := by
              simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hi),
                smul_eq_mul, mul_zero] using hEntry
            rw [h0, zero_smul]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        have hsumR : ∑ e : Fin 44, M.adjugate i0 e •
            (-(zPolyToR1 (psiJac zVars e ⟨43, by omega⟩) • KaehlerDifferential.D K R1 tParamR1)) =
            zPolyToR1 (vPoly (pivCols i0)) • KaehlerDifferential.D K R1 tParamR1 := by
          simp_rw [smul_neg, smul_smul, Finset.sum_neg_distrib, ← Finset.sum_smul, ← neg_smul]
          refine congrArg (· • KaehlerDifferential.D K R1 tParamR1) ?_
          have hne : (pivCols i0).val ≠ 43 := fun h => pivCols_ne_43 i0 (Fin.ext h)
          simp only [vPoly, hne, ↓reduceDIte, pivCols_idx_of_i]
          rw [map_neg]
          refine congrArg Neg.neg ?_
          have hadj : M.adjugate = zPolyToR1.mapMatrix ((psiJac zVars).submatrix id pivCols).adjugate :=
            (RingHom.map_adjugate zPolyToR1 _).symm
          rw [hadj]
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, RingHom.mapMatrix_apply,
            Matrix.map_apply]
        rw [← hsumL, ← hsumR]
        exact Finset.sum_congr rfl fun e _ => by rw [hMrel e]
      rw [hMdet] at hcramer
      have hsc := congrArg (fun ω => isUnit_zPolyToR1_deltaJac.unit⁻¹.1 • ω) hcramer
      rw [smul_smul, smul_smul, isUnit_zPolyToR1_deltaJac.val_inv_mul, one_smul, mul_comm] at hsc
      change KaehlerDifferential.D K R1 (zVarsR1 (pivCols i0)) -
        D (zVarsR1 (pivCols i0)) • KaehlerDifferential.D K R1 tParamR1 = 0
      rw [hD, hsc, sub_self]
  have hΔ_zPoly : ∀ p : ZPoly, Δ (zPolyToR1 p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hC : zPolyToR1 (MvPolynomial.C c) = algebraMap K R1 (algebraMap ℂ K c) :=
        MvPolynomial.eval₂Hom_C _ _ c
      rw [hC, Derivation.map_algebraMap]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p j ih =>
      have hX : zPolyToR1 (MvPolynomial.X j) = zVarsR1 j := MvPolynomial.eval₂Hom_X' _ _ j
      rw [map_mul, Derivation.leibniz, hX, ih, hΔ_zVar, smul_zero, smul_zero, add_zero]
  have hΔ_r0 : ∀ r : R0, Δ (r0ToR1 r) = 0 := by
    intro r
    obtain ⟨⟨p, m⟩, rfl⟩ := IsLocalization.mk'_surjective psiSubmonoid r
    dsimp only
    have hspec := congrArg (fun u => Δ (r0ToR1 u)) (IsLocalization.mk'_spec' R0 p m)
    rw [map_mul, r0ToR1_algebraMap, r0ToR1_algebraMap, Derivation.leibniz, hΔ_zPoly, hΔ_zPoly,
      smul_zero, add_zero] at hspec
    have hmUnit : IsUnit (zPolyToR1 m.1) := by
      obtain ⟨a, ha, ham⟩ := m.2
      rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero] at ha
      rw [← ham]
      change IsUnit (zPolyToR1 (psiPullback ℂ a))
      rw [zPolyToR1_comp_psiPullback]
      have haK : algebraMap FptSymbols.ParamPoly K a ≠ 0 :=
        fun h0 => ha (IsFractionRing.injective FptSymbols.ParamPoly K (h0.trans (map_zero _).symm))
      exact (isUnit_iff_ne_zero.mpr haK).map (algebraMap K R1)
    have hsc := congrArg (fun ω => hmUnit.unit⁻¹.1 • ω) hspec
    rwa [smul_smul, hmUnit.val_inv_mul, one_smul, smul_zero] at hsc
  have hΔ_all : ∀ x : R1, Δ x = 0 := by
    intro x
    let e : Localization.Away sOpenR0 ≃+* R1 := RingEquiv.ofBijective locR0ToR1 locR0ToR1_bijective
    obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hmk⟩ := IsLocalization.mk'_surjective (Submonoid.powers sOpenR0) (e.symm x)
    dsimp only at hmk
    let mk : Submonoid.powers sOpenR0 := ⟨sOpenR0 ^ k, ⟨k, rfl⟩⟩
    have hspec := congrArg (fun u => locR0ToR1 u) (IsLocalization.mk'_spec' (Localization.Away sOpenR0) r mk)
    rw [hmk, map_mul, show locR0ToR1 (e.symm x) = x from e.apply_symm_apply x,
      locR0ToR1_algebraMap, locR0ToR1_algebraMap, show mk.1 = sOpenR0 ^ k from rfl,
      map_pow, r0ToR1_sOpenR0] at hspec
    have hD := congrArg Δ hspec
    rw [Derivation.leibniz, hΔ_r0] at hD
    have hpow : Δ ((algebraMap O0Ring R1 sOpen) ^ k) = 0 := by
      rw [← r0ToR1_sOpenR0, ← map_pow, hΔ_r0]
    rw [hpow, smul_zero, add_zero] at hD
    have hu : IsUnit ((algebraMap O0Ring R1 sOpen) ^ k) :=
      (IsLocalization.Away.algebraMap_isUnit sOpen).pow k
    have hsc := congrArg (fun ω => hu.unit⁻¹.1 • ω) hD
    rwa [smul_smul, hu.val_inv_mul, one_smul, smul_zero] at hsc
  exact sub_eq_zero.mp (hΔ_all x)

end FptNormContactMap

end

theorem solution : FptNormContactMap.R1DerBundle where
  locR0ToR1_bijective := FptNormContactMap.locR0ToR1_bijective
  psiPoly_zVarsR1_eq_genericH := FptNormContactMap.psiPoly_zVarsR1_eq_genericH
  exists_derR1 := FptNormContactMap.exists_derR1
  kaehler_D_eq_der_smul := FptNormContactMap.kaehler_D_eq_der_smul
