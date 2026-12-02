-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:20:10.394745+00:00
-- url     : https://prove2.me/submissions/91a2453a-1e62-4e86-adc8-1336064df620

import Definitions.hex_23.hex_42.Def_HodgeComputerFPT_GysinBindAlg_Core
import Theorems.hex_cd.hex_d8.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_ext5_alg

set_option autoImplicit false

noncomputable section

namespace FptGysinBindAlg

open HodgeComputer.CechDeRham FptCech

universe u v

private lemma eps5_of_not_injective {y : Fin 5 → Fin 5} (hy : ¬ Function.Injective y) :
    eps5 y = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_of_not_injective hy

private lemma eps5_eq_zero_of_eq {y : Fin 5 → Fin 5} {a b : Fin 5} (hab : a ≠ b) (hy : y a = y b) :
    eps5 y = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_eq_zero_of_eq hab hy

private lemma eps5_comp_perm (y : Fin 5 → Fin 5) (σ : Equiv.Perm (Fin 5)) :
    eps5 (y ∘ σ) = (Equiv.Perm.sign σ : ℤ) * eps5 y :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_comp_perm y σ

private lemma eps5_swap (y : Fin 5 → Fin 5) {a b : Fin 5} (hab : a ≠ b) :
    eps5 (y ∘ Equiv.swap a b) = -eps5 y :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_swap y hab

private lemma eps5_plucker6 {A : Type v} [CommRing A] (u : Fin 5 → A) (a : Fin 6 → Fin 5) :
    ∑ k : Fin 6, (-1 : ℤ) ^ (k : ℕ) • (u (a k) * (eps5 (a ∘ k.succAbove) : A)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, v}.eps5_plucker6 u a

private lemma sumTriplesVal_smul {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (a : A) (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    a • sumTriplesVal (K := K) c ω = sumTriplesVal (fun p q r => a * c p q r) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumTriplesVal_smul a c ω

private lemma sumTriplesVal_sub {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriplesVal (K := K) c₁ ω - sumTriplesVal c₂ ω =
      sumTriplesVal (fun p q r => c₁ p q r - c₂ p q r) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumTriplesVal_sub c₁ c₂ ω

private lemma sumQuadsVal_smul {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (a : A) (C : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    a • sumQuadsVal (K := K) C ω = sumQuadsVal (fun p q r s => a * C p q r s) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumQuadsVal_smul a C ω

private lemma sumQuadsVal_sub {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (C₁ C₂ : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumQuadsVal (K := K) C₁ ω - sumQuadsVal C₂ ω =
      sumQuadsVal (fun p q r s => C₁ p q r s - C₂ p q r s) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumQuadsVal_sub C₁ C₂ ω

private lemma oneForm_mul_sumPairsVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (u : Fin 5 → A) (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * sumPairsVal (K := K) c ω =
      sumTriplesVal (fun p q r => u p * c q r - u q * c p r + u r * c p q) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_sumPairsVal u c ω

private lemma oneForm_mul_sumTriplesVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (u : Fin 5 → A) (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * sumTriplesVal (K := K) c ω =
      sumQuadsVal (fun p q r s =>
        u p * c q r s - u q * c p r s + u r * c p q s - u s * c p q r) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_sumTriplesVal u c ω

private lemma oneForm_mul_thetaFormVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v u : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvu : ∑ m : Fin 5, v m * u m = 0) (i j : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * thetaFormVal (K := K) v ω i j =
      u j • phiFormVal v ω i - u i • phiFormVal v ω j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_thetaFormVal hvu i j

private lemma G_smul_phiFormVal_eq {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j : Fin 5) :
    G i • phiFormVal (K := K) v ω j = G j • phiFormVal v ω i :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.G_smul_phiFormVal_eq hvG hGω i j

private lemma G_smul_oneForm_mul_thetaFormVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j r : Fin 5) :
    G r • ((∑ s : Fin 5, c s • ExteriorAlgebra.ι A (ω s)) * thetaFormVal (K := K) v ω i j) =
      (G i * c j - G j * c i) • phiFormVal v ω r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.G_smul_oneForm_mul_thetaFormVal hvG hvc hGω i j r

private lemma oneForm_mul_omegaFormVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j r : Fin 5) (R gi gj gr : A)
    (hgi : gi * G i = 1) (hgj : gj * G j = 1) (hgr : gr * G r = 1) :
    (∑ s : Fin 5, c s • ExteriorAlgebra.ι A (ω s)) *
        ((-(R * gi * gj)) • thetaFormVal (K := K) v ω i j) =
      (R * c i * gi - R * c j * gj) • (gr • phiFormVal v ω r) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_omegaFormVal hvG hvc hGω i j r R gi gj gr hgi hgj hgr

private lemma oneForm_mul_phiFormVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (v u : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * phiFormVal (K := K) v ω r =
      u r • vol4EVal v ω - (∑ m : Fin 5, v m * u m) • vol4RVal ω r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_phiFormVal v u ω r

private lemma vol4EVal_eq_zero_of_unit {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) :
    vol4EVal (K := K) v ω = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.vol4EVal_eq_zero_of_unit hvG hGω r gr hgr

private lemma oneForm_mul_phiFormVal_eq_zero {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) (s : Fin 5) :
    (∑ m : Fin 5, c m • ExteriorAlgebra.ι A (ω m)) * phiFormVal (K := K) v ω s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_phiFormVal_eq_zero hvG hvc hGω r gr hgr s

private lemma twoForm_mul_thetaFormVal_eq_zero {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G c₁ c₂ : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc₁ : ∑ m : Fin 5, v m * c₁ m = 0)
    (hvc₂ : ∑ m : Fin 5, v m * c₂ m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) (i j : Fin 5) :
    (∑ m : Fin 5, c₁ m • ExteriorAlgebra.ι A (ω m)) *
      (∑ m : Fin 5, c₂ m • ExteriorAlgebra.ι A (ω m)) *
      thetaFormVal (K := K) v ω i j = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.twoForm_mul_thetaFormVal_eq_zero hvG hvc₁ hvc₂ hGω r gr hgr i j

section CovMulProof

open scoped Classical

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type v} [CommRing A] [Algebra K A]

lemma covS_euler {v : Fin 5 → A} (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x : A)
    (xz f4z : Fin 5 → A)
    (hx : ∑ s : Fin 5, v s * xz s = (m : A) * x)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4) :
    ∑ s : Fin 5, v s * covS (K := K) f4 u4 m x xz f4z s = 0 := by
  simp only [covS, mul_sub, Finset.sum_sub_distrib, hx]
  have h2 : ∑ s : Fin 5, v s * (((m : K) / 4) • (x * u4.unit⁻¹.1 * f4z s)) =
      ((m : K) / 4) • (x * u4.unit⁻¹.1 * ∑ s : Fin 5, v s * f4z s) := by
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Algebra.mul_smul_comm]; congr 1; ring
  rw [h2, hf4, Algebra.smul_def]
  have hdiv : algebraMap K A ((m : K) / 4) * (4 : A) = (m : A) := by
    have : (4 : A) = algebraMap K A 4 := (map_ofNat (algebraMap K A) 4).symm
    rw [this, ← map_mul, div_mul_cancel₀ _ (by norm_num : (4 : K) ≠ 0), map_intCast]
  calc (m : A) * x - algebraMap K A ((m : K) / 4) * (x * u4.unit⁻¹.1 * ((4 : A) * f4))
      = (m : A) * x - (algebraMap K A ((m : K) / 4) * (4 : A)) * x * (u4.unit⁻¹.1 * f4) := by ring
    _ = (m : A) * x - (m : A) * x * 1 := by rw [hdiv, isUnit_inv_mul u4]
    _ = 0 := by ring

omit [CharZero K] in
lemma covDer_eq_covT_add_covS {t : A} {z : Fin 5 → A}
    (f4 : A) (u4 : IsUnit f4) (m : ℤ) (x xt f4t : A) (xz f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s)) :
    covDer (K := K) f4 u4 m x =
      covT (K := K) f4 u4 m x xt f4t • dA (K := K) t +
        ∑ s : Fin 5, covS (K := K) f4 u4 m x xz f4z s • dA (K := K) (z s) := by
  have hDxA : dA (K := K) x = xt • dA (K := K) t + ∑ s : Fin 5, xz s • dA (K := K) (z s) := by
    unfold dA; rw [hDx, map_add, map_smul, map_sum]
    congr 1; exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  have hDf4A : dA (K := K) f4 = f4t • dA (K := K) t + ∑ s : Fin 5, f4z s • dA (K := K) (z s) := by
    unfold dA; rw [hDf4, map_add, map_smul, map_sum]
    congr 1; exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  have hKsmul : ∀ (a : A) (y : DeRhamAlg K A),
      ((m : K) / 4) • (a • y) = (((m : K) / 4) • a) • y := fun a y => by
    rw [← algebraMap_smul A ((m : K) / 4) (a • y), smul_smul, ← Algebra.smul_def]
  rw [covDer_eq, hDxA, hDf4A, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
  simp only [covT, covS, sub_smul, Finset.sum_sub_distrib, smul_smul, hKsmul, mul_assoc]
  abel

lemma wedgeTS_euler {v : Fin 5 → A} (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A) (b : ℤ) (y yt : A) (yz : Fin 5 → A)
    (f4t : A) (f4z : Fin 5 → A)
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4) :
    ∑ s : Fin 5, v s * wedgeTS (K := K) f4 u4 a x xt xz b y yt yz f4t f4z s = 0 := by
  simp only [wedgeTS, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ s : Fin 5, v s * (covT (K := K) f4 u4 a x xt f4t * covS (K := K) f4 u4 b y yz f4z s) =
      covT (K := K) f4 u4 a x xt f4t * ∑ s : Fin 5, v s * covS (K := K) f4 u4 b y yz f4z s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  have h2 : ∑ s : Fin 5, v s * (covT (K := K) f4 u4 b y yt f4t * covS (K := K) f4 u4 a x xz f4z s) =
      covT (K := K) f4 u4 b y yt f4t * ∑ s : Fin 5, v s * covS (K := K) f4 u4 a x xz f4z s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  rw [h1, h2, covS_euler f4 u4 b y yz f4z hy hf4, covS_euler f4 u4 a x xz f4z hx hf4,
    mul_zero, mul_zero, sub_zero]

/-- Product of two covariant derivatives wedged with `Θ_{ij}` collapses to `dt * (wedgeTS • Θ_{ij})`! -/
lemma covDer_mul_covDer_mul_thetaFormVal {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A) (b : ℤ) (y yt : A) (yz : Fin 5 → A)
    (f4t : A) (f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4)
    (i j : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y *
        thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j =
      dA (K := K) t *
        ((∑ s : Fin 5, wedgeTS (K := K) f4 u4 a x xt xz b y yt yz f4t f4z s • dA (K := K) (z s)) *
          thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j) := by
  let Dz := fun s : Fin 5 => KaehlerDifferential.D K A (z s)
  let cA := covT (K := K) f4 u4 a x xt f4t
  let cB := covT (K := K) f4 u4 b y yt f4t
  let αH : DeRhamAlg K A := ∑ s : Fin 5, covS (K := K) f4 u4 a x xz f4z s • dA (K := K) (z s)
  let βH : DeRhamAlg K A := ∑ s : Fin 5, covS (K := K) f4 u4 b y yz f4z s • dA (K := K) (z s)
  have hA := covDer_eq_covT_add_covS (K := K) f4 u4 a x xt f4t xz f4z hDx hDf4
  have hB := covDer_eq_covT_add_covS (K := K) f4 u4 b y yt f4t yz f4z hDy hDf4
  change (covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y) * thetaFormVal v Dz i j = _
  rw [hA, hB]
  have hdt_anti : ∀ s : Fin 5, dA (K := K) (z s) * dA (K := K) t = -(dA (K := K) t * dA (K := K) (z s)) :=
    fun s => dA_anticomm (z s) t
  have hαdt : αH * dA (K := K) t = -(dA (K := K) t * αH) := by
    dsimp only [αH]; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hdt_anti s, smul_neg]
  have hprod :
      (cA • dA (K := K) t + αH) * (cB • dA (K := K) t + βH) =
        dA (K := K) t * (cA • βH - cB • αH) + αH * βH := by
    rw [add_mul, mul_add, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, dA_sq,
      smul_zero, smul_zero, zero_add, Algebra.mul_smul_comm, hαdt, smul_neg,
      Algebra.smul_mul_assoc, mul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
    abel
  rw [hprod, add_mul]
  have hkill : αH * βH * thetaFormVal v Dz i j = 0 :=
    twoForm_mul_thetaFormVal_eq_zero hvG (covS_euler f4 u4 a x xz f4z hx hf4)
      (covS_euler f4 u4 b y yz f4z hy hf4) hGdz r gr hgr i j
  rw [hkill, add_zero, mul_assoc]
  congr 2
  dsimp only [αH, βH]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul, smul_smul, ← sub_smul]; rfl

/-- Product of two covariant derivatives wedged with `Φ_s` vanishes identically! -/
lemma covDer_mul_covDer_mul_phiFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A) (b : ℤ) (y yt : A) (yz : Fin 5 → A)
    (f4t : A) (f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4)
    (q : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y *
        phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0 := by
  let Dz := fun s : Fin 5 => KaehlerDifferential.D K A (z s)
  let cA := covT (K := K) f4 u4 a x xt f4t
  let cB := covT (K := K) f4 u4 b y yt f4t
  let αH : DeRhamAlg K A := ∑ s : Fin 5, covS (K := K) f4 u4 a x xz f4z s • dA (K := K) (z s)
  let βH : DeRhamAlg K A := ∑ s : Fin 5, covS (K := K) f4 u4 b y yz f4z s • dA (K := K) (z s)
  have hA := covDer_eq_covT_add_covS (K := K) f4 u4 a x xt f4t xz f4z hDx hDf4
  have hB := covDer_eq_covT_add_covS (K := K) f4 u4 b y yt f4t yz f4z hDy hDf4
  rw [hA, hB]
  have hαΦ : αH * phiFormVal v Dz q = 0 :=
    oneForm_mul_phiFormVal_eq_zero hvG (covS_euler f4 u4 a x xz f4z hx hf4) hGdz r gr hgr q
  have hβΦ : βH * phiFormVal v Dz q = 0 :=
    oneForm_mul_phiFormVal_eq_zero hvG (covS_euler f4 u4 b y yz f4z hy hf4) hGdz r gr hgr q
  have hαdt : αH * dA (K := K) t = -(dA (K := K) t * αH) := by
    dsimp only [αH]; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, dA_anticomm, smul_neg]
  rw [add_mul, mul_add, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, dA_sq,
    smul_zero, smul_zero, zero_add, Algebra.mul_smul_comm, hαdt, smul_neg,
    add_mul, add_mul, mul_assoc αH, hβΦ, mul_zero, add_zero,
    Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, mul_assoc (dA (K := K) t), hβΦ, mul_zero,
    smul_zero, zero_add, neg_mul, Algebra.smul_mul_assoc, mul_assoc (dA (K := K) t), hαΦ,
    mul_zero, smul_zero, neg_zero]

/-- Product of THREE covariant derivatives wedged with `Θ_{ij}` vanishes identically! -/
lemma covDer_mul3_mul_thetaFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A)
    (c : ℤ) (w wt : A) (wz : Fin 5 → A)
    (f4t : A) (f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDw : KaehlerDifferential.D K A w =
      wt • KaehlerDifferential.D K A t + ∑ s : Fin 5, wz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hw : ∑ s : Fin 5, v s * wz s = (c : A) * w)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4)
    (i j : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y * covDer (K := K) f4 u4 c w *
        thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j = 0 := by
  let Dz := fun s : Fin 5 => KaehlerDifferential.D K A (z s)
  rw [mul_assoc (covDer (K := K) f4 u4 a x),
    mul_assoc (covDer (K := K) f4 u4 a x),
    covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr f4 u4 b y yt yz c w wt wz f4t f4z
      hDy hDw hDf4 hy hw hf4 i j,
    covDer_eq_covT_add_covS (K := K) f4 u4 a x xt f4t xz f4z hDx hDf4, add_mul]
  have h1 : (covT (K := K) f4 u4 a x xt f4t • dA (K := K) t) *
      (dA (K := K) t * ((∑ s : Fin 5, wedgeTS (K := K) f4 u4 b y yt yz c w wt wz f4t f4z s •
        dA (K := K) (z s)) * thetaFormVal v Dz i j)) = 0 := by
    rw [Algebra.smul_mul_assoc, ← mul_assoc, dA_sq, zero_mul, smul_zero]
  have h2 : (∑ s : Fin 5, covS (K := K) f4 u4 a x xz f4z s • dA (K := K) (z s)) *
      (dA (K := K) t * ((∑ s : Fin 5, wedgeTS (K := K) f4 u4 b y yt yz c w wt wz f4t f4z s •
        dA (K := K) (z s)) * thetaFormVal v Dz i j)) = 0 := by
    have hcomm : (∑ s : Fin 5, covS (K := K) f4 u4 a x xz f4z s • dA (K := K) (z s)) * dA (K := K) t =
        -(dA (K := K) t * (∑ s : Fin 5, covS (K := K) f4 u4 a x xz f4z s • dA (K := K) (z s))) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, dA_anticomm, smul_neg]
    have hkill : (∑ s : Fin 5, covS (K := K) f4 u4 a x xz f4z s • dA (K := K) (z s)) *
        (∑ s : Fin 5, wedgeTS (K := K) f4 u4 b y yt yz c w wt wz f4t f4z s • dA (K := K) (z s)) *
        thetaFormVal v Dz i j = 0 :=
      twoForm_mul_thetaFormVal_eq_zero hvG (covS_euler f4 u4 a x xz f4z hx hf4)
        (wedgeTS_euler f4 u4 b y yt yz c w wt wz f4t f4z hy hw hf4) hGdz r gr hgr i j
    rw [← mul_assoc, hcomm, neg_mul, mul_assoc (dA (K := K) t), ← mul_assoc _ _ (thetaFormVal v Dz i j),
      hkill, mul_zero, neg_zero]
  rw [h1, h2, add_zero]

/-- Product of THREE covariant derivatives wedged with `Φ_q` vanishes identically! -/
lemma covDer_mul3_mul_phiFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x : A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A)
    (c : ℤ) (w wt : A) (wz : Fin 5 → A)
    (f4t : A) (f4z : Fin 5 → A)
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDw : KaehlerDifferential.D K A w =
      wt • KaehlerDifferential.D K A t + ∑ s : Fin 5, wz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hw : ∑ s : Fin 5, v s * wz s = (c : A) * w)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4)
    (q : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y * covDer (K := K) f4 u4 c w *
        phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0 := by
  rw [mul_assoc (covDer (K := K) f4 u4 a x), mul_assoc (covDer (K := K) f4 u4 a x),
    covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr f4 u4 b y yt yz c w wt wz f4t f4z
      hDy hDw hDf4 hy hw hf4 q, mul_zero]

private lemma alt3_of_ord_swap01 {M : Type*} [AddCommGroup M] (g : Fin 5 → Fin 5 → Fin 5 → M)
    (i j k : Fin 5) :
    (if i < j ∧ j < k then g i j k else if i < k ∧ k < j then -g i k j
     else if j < i ∧ i < k then -g j i k else if j < k ∧ k < i then g j k i
     else if k < i ∧ i < j then g k i j else if k < j ∧ j < i then -g k j i else 0) =
    -(if j < i ∧ i < k then g j i k else if j < k ∧ k < i then -g j k i
     else if i < j ∧ j < k then -g i j k else if i < k ∧ k < j then g i k j
     else if k < j ∧ j < i then g k j i else if k < i ∧ i < j then -g k i j else 0) := by
  have htri : (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
      (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) ∨
      i = j ∨ j = k ∨ i = k := by
    simp only [Fin.lt_def, Fin.ext_iff]; omega
  rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl | rfl
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have hlt : ¬ (i < k ∧ k < i) := fun h => lt_asymm h.1 h.2; simp [hlt]
  · have hlt : ¬ (j < i ∧ i < j) := fun h => lt_asymm h.1 h.2; simp [hlt]
  · have hlt : ¬ (i < j ∧ j < i) := fun h => lt_asymm h.1 h.2; simp [hlt]

private lemma alt3_of_ord_swap12 {M : Type*} [AddCommGroup M] (g : Fin 5 → Fin 5 → Fin 5 → M)
    (i j k : Fin 5) :
    (if i < j ∧ j < k then g i j k else if i < k ∧ k < j then -g i k j
     else if j < i ∧ i < k then -g j i k else if j < k ∧ k < i then g j k i
     else if k < i ∧ i < j then g k i j else if k < j ∧ j < i then -g k j i else 0) =
    -(if i < k ∧ k < j then g i k j else if i < j ∧ j < k then -g i j k
     else if k < i ∧ i < j then -g k i j else if k < j ∧ j < i then g k j i
     else if j < i ∧ i < k then g j i k else if j < k ∧ k < i then -g j k i else 0) := by
  have htri : (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
      (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) ∨
      i = j ∨ j = k ∨ i = k := by
    simp only [Fin.lt_def, Fin.ext_iff]; omega
  rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl | rfl
  · simp [h1, h2, lt_asymm h2]
  · simp [h1, h2, lt_asymm h2]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have h3 := lt_trans h1 h2; simp [h1, h2, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · have hlt : ¬ (i < k ∧ k < i) := fun h => lt_asymm h.1 h.2; simp [hlt]
  · have hlt : ¬ (j < i ∧ i < j) := fun h => lt_asymm h.1 h.2; simp [hlt]
  · have hlt : ¬ (i < j ∧ j < i) := fun h => lt_asymm h.1 h.2; simp [hlt]

omit [CharZero K] in
lemma cGysinA_swap01 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5) :
    cGysinA (K := K) f ft fz i j k s = -cGysinA (K := K) f ft fz j i k s :=
  alt3_of_ord_swap01 (fun a b c => cGysinAOrd (K := K) f ft fz a b c s) i j k

omit [CharZero K] in
lemma cGysinA_swap12 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5) :
    cGysinA (K := K) f ft fz i j k s = -cGysinA (K := K) f ft fz i k j s :=
  alt3_of_ord_swap12 (fun a b c => cGysinAOrd (K := K) f ft fz a b c s) i j k

omit [CharZero K] in
lemma cGysinA_diag01 (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i k s : Fin 5) :
    cGysinA (K := K) f ft fz i i k s = 0 := by
  unfold cGysinA
  have hlt : ¬ (i < k ∧ k < i) := fun h => lt_asymm h.1 h.2
  simp only [lt_irrefl, hlt, false_and, and_false, ↓reduceIte]

/-- Helper: `cGysinA` is horizontal (`∑ v_s * cGysinA(s) = 0`) whenever `fz` satisfies Euler weights. -/
lemma cGysinA_euler {v : Fin 5 → A} (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j k : Fin 5) :
    ∑ s : Fin 5, v s * cGysinA (K := K) f ft fz i j k s = 0 := by
  have heul_swap : ∀ k : Fin 6, ∑ s : Fin 5, v s * swapF fz k s = (gysinWt k : A) * swapF f k := by
    intro k; fin_cases k
    · exact heuler 2
    · exact heuler 1
    · exact heuler 0
    · exact heuler 4
    · exact heuler 3
    · exact heuler 5
  have hord : ∀ a b c : Fin 5, ∑ s : Fin 5, v s * cGysinAOrd (K := K) f ft fz a b c s = 0 := by
    intro a b c
    have hmul : ∀ (κ : A) (g : Fin 5 → A), (∑ s : Fin 5, v s * g s = 0) →
        ∑ s : Fin 5, v s * (κ * g s) = 0 := fun κ g hg => by
      have : ∑ s : Fin 5, v s * (κ * g s) = κ * ∑ s : Fin 5, v s * g s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [this, hg, mul_zero]
    have hsmul : ∀ (κ : K) (g : Fin 5 → A), (∑ s : Fin 5, v s * g s = 0) →
        ∑ s : Fin 5, v s * (κ • g s) = 0 := fun κ g hg => by
      have : ∑ s : Fin 5, v s * (κ • g s) = κ • ∑ s : Fin 5, v s * g s := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ => by
          rw [Algebra.mul_smul_comm]
      rw [this, hg, smul_zero]
    have hneg : ∀ (g : Fin 5 → A), (∑ s : Fin 5, v s * g s = 0) →
        ∑ s : Fin 5, v s * (-g s) = 0 := fun g hg => by
      simp only [mul_neg, Finset.sum_neg_distrib, hg, neg_zero]
    have h013 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
        (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
        ∀ u0 u1 u3, ∑ s : Fin 5, v s * rawCA013 (K := K) f' ft' fz' u0 u1 u3 s = 0 := by
      intro f' ft' fz' he' u0 u1 u3
      exact hmul _ _ (wedgeTS_euler _ _ 2 _ _ _ 3 _ _ _ _ _
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3))
    have h023 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
        (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
        ∀ u0 u2 u3, ∑ s : Fin 5, v s * rawCA023 (K := K) f' ft' fz' u0 u2 u3 s = 0 := by
      intro f' ft' fz' he' u0 u2 u3
      exact hmul _ _ (wedgeTS_euler _ _ 2 _ _ _ 3 _ _ _ _ _
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3))
    have h123 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
        (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
        ∀ u1 u2 u3, ∑ s : Fin 5, v s * rawCA123 (K := K) f' ft' fz' u1 u2 u3 s = 0 := by
      intro f' ft' fz' he' u1 u2 u3
      exact hmul _ _ (wedgeTS_euler _ _ 2 _ _ _ 3 _ _ _ _ _
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3))
    have h034 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
        (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
        ∀ u0 u3 u4, ∑ s : Fin 5, v s * rawCA034 (K := K) f' ft' fz' u0 u3 u4 s = 0 := by
      intro f' ft' fz' he' u0 u3 u4
      simp only [rawCA034, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsmul _ _ (hmul _ _ (wedgeTS_euler _ _ 2 _ _ _ 4 _ _ _ _ _
            (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 3)
            (by simpa [gysinWt] using he' 4))),
          hmul _ _ (wedgeTS_euler _ _ 3 _ _ _ 4 _ _ _ _ _
            (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 3)
            (by simpa [gysinWt] using he' 4)),
          hmul _ _ (wedgeTS_euler _ _ 3 _ _ _ 3 _ _ _ _ _
            (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 5)
            (by simpa [gysinWt] using he' 4)), add_zero, sub_zero]
    unfold cGysinAOrd
    split
    · split_ifs with h
      · exact h013 f ft fz heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · exact h023 f ft fz heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · exact h123 f ft fz heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · exact hneg _ (h013 _ _ _ heul_swap h.2.1 h.1 h.2.2)
      · simp
    · split_ifs with h
      · exact hneg _ (h123 _ _ _ heul_swap h.2.1 h.1 h.2.2)
      · simp
    · split_ifs with h
      · exact hneg _ (h023 _ _ _ heul_swap h.2.1 h.1 h.2.2)
      · simp
    · split_ifs with h
      · exact hsmul _ _ (hmul _ _ (wedgeTS_euler _ _ 3 _ _ _ 4 _ _ _ _ _
          (by simpa [gysinWt] using heuler 1) (by simpa [gysinWt] using heuler 3)
          (by simpa [gysinWt] using heuler 4)))
      · simp
    · split_ifs with h
      · exact h034 f ft fz heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · exact hneg _ (h034 _ _ _ heul_swap h.1 h.2.2 h.2.1)
      · simp
    · simp
  unfold cGysinA
  split_ifs
  · exact hord i j k
  · simp only [mul_neg, Finset.sum_neg_distrib, hord, neg_zero]
  · simp only [mul_neg, Finset.sum_neg_distrib, hord, neg_zero]
  · exact hord j k i
  · exact hord k i j
  · simp only [mul_neg, Finset.sum_neg_distrib, hord, neg_zero]
  · simp

end CovMulProof

end FptGysinBindAlg

end

universe u v

theorem solution : FptGysinBindAlg.GysinBindAlgCovMulBundle.{u, v} where
  covS_euler := FptGysinBindAlg.covS_euler
  covDer_eq_covT_add_covS := FptGysinBindAlg.covDer_eq_covT_add_covS
  wedgeTS_euler := FptGysinBindAlg.wedgeTS_euler
  covDer_mul_covDer_mul_thetaFormVal := FptGysinBindAlg.covDer_mul_covDer_mul_thetaFormVal
  covDer_mul_covDer_mul_phiFormVal_eq_zero := FptGysinBindAlg.covDer_mul_covDer_mul_phiFormVal_eq_zero
  covDer_mul3_mul_thetaFormVal_eq_zero := FptGysinBindAlg.covDer_mul3_mul_thetaFormVal_eq_zero
  covDer_mul3_mul_phiFormVal_eq_zero := FptGysinBindAlg.covDer_mul3_mul_phiFormVal_eq_zero
  cGysinA_swap01 := FptGysinBindAlg.cGysinA_swap01
  cGysinA_swap12 := FptGysinBindAlg.cGysinA_swap12
  cGysinA_diag01 := FptGysinBindAlg.cGysinA_diag01
  cGysinA_euler := FptGysinBindAlg.cGysinA_euler
