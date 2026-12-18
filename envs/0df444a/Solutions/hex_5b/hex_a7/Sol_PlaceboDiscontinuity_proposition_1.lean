-- Prove2me | solution 1 for PlaceboDiscontinuity.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:09:47.412827+00:00
-- url     : https://prove2.me/submissions/037e2f62-af1b-4c30-a277-d18b3761e80e

import Mathlib
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators

set_option autoImplicit false

open Matrix

namespace PDDP1
open PlaceboDiscontinuity

lemma avg_add {V : Type*} [AddCommGroup V] [Module ℝ V] (n : ℕ) (f g : ℕ → V) :
    Tuning.avg n (fun i => f i + g i) = Tuning.avg n f + Tuning.avg n g := by
  unfold Tuning.avg; rw [Finset.sum_add_distrib, smul_add]

lemma avg_sub {V : Type*} [AddCommGroup V] [Module ℝ V] (n : ℕ) (f g : ℕ → V) :
    Tuning.avg n (fun i => f i - g i) = Tuning.avg n f - Tuning.avg n g := by
  unfold Tuning.avg; rw [Finset.sum_sub_distrib, smul_sub]

lemma avg_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (n : ℕ) (c : ℝ) (f : ℕ → V) :
    Tuning.avg n (fun i => c • f i) = c • Tuning.avg n f := by
  unfold Tuning.avg; rw [← Finset.smul_sum, smul_comm]

lemma avg_sum {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] (n : ℕ) (f : ι → ℕ → V) :
    Tuning.avg n (fun i => ∑ j, f j i) = ∑ j, Tuning.avg n (f j) := by
  unfold Tuning.avg; rw [Finset.sum_comm, Finset.smul_sum]

lemma avg_apply {ι : Type*} (n : ℕ) (f : ℕ → ι → ℝ) (k : ι) :
    Tuning.avg n f k = Tuning.avg n (fun i => f i k) := by
  unfold Tuning.avg; simp [Finset.sum_apply]

lemma avg_mulVec {ι κ : Type*} [Fintype κ] (n : ℕ) (a : ℕ → ℝ) (u : ℕ → ι → ℝ) (v : ℕ → κ → ℝ)
    (ν : κ → ℝ) :
    (Tuning.avg n fun i => a i • vecMulVec (u i) (v i)) *ᵥ ν =
      Tuning.avg n fun i => (a i * (v i ⬝ᵥ ν)) • u i := by
  unfold Tuning.avg
  rw [smul_mulVec, sum_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec]
  ext k
  simp [mul_comm, mul_assoc, mul_left_comm]

section
variable {q : ℕ} (T : Tuning) (x : ℕ → Obs q) (n : ℕ) (s : Side)

/-- moment vector `avg ω r R`. -/
noncomputable def mom (r : Obs q → ℝ) : Fin 2 → ℝ :=
  Tuning.avg n fun i => (T.wt s T.h (x i) * r (x i)) • T.R1 (x i)

lemma llCoef_eq (r : Obs q → ℝ) : T.llCoef s x n r = (T.GammaHat1 s x n)⁻¹ *ᵥ mom T x n s r := rfl

lemma mom_R (α : Fin 2 → ℝ) :
    mom T x n s (fun o => T.R1 o ⬝ᵥ α) = T.GammaHat1 s x n *ᵥ α := by
  unfold mom Tuning.GammaHat1; rw [avg_mulVec]

lemma mom_sub (r1 r2 : Obs q → ℝ) :
    mom T x n s (fun o => r1 o - r2 o) = mom T x n s r1 - mom T x n s r2 := by
  unfold mom; rw [← avg_sub]; congr 1; funext i; rw [mul_sub, sub_smul]

lemma mom_W (γ : Fin q → ℝ) :
    mom T x n s (fun o => o.W ⬝ᵥ γ) = ∑ j, γ j • mom T x n s (fun o => o.W j) := by
  unfold mom
  simp_rw [← avg_smul]
  rw [← avg_sum]
  congr 1; funext i
  simp only [dotProduct, Finset.mul_sum, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; ring

/-- the IV first-order condition. -/
lemma foc (hΨ : IsUnit (T.PsiHat1 s x n).det) :
    Tuning.avg n (fun i => (T.wt s T.h (x i) * ((x i).Y -
        Sum.elim (T.R1 (x i)) (x i).W ⬝ᵥ T.nuHat s x n)) • Sum.elim (T.R1 (x i)) (x i).Z) = 0 := by
  have h1 : T.PsiHat1 s x n *ᵥ T.nuHat s x n = Tuning.avg n fun i =>
      (T.wt s T.h (x i) * (x i).Y) • Sum.elim (T.R1 (x i)) (x i).Z := by
    unfold Tuning.nuHat
    rw [mulVec_mulVec, mul_nonsing_inv _ hΨ, one_mulVec]
  have h2 := h1
  unfold Tuning.PsiHat1 at h2
  rw [avg_mulVec] at h2
  simp_rw [mul_sub, sub_smul]
  rw [avg_sub, ← h2, sub_self]

lemma foc_R (hΨ : IsUnit (T.PsiHat1 s x n).det) :
    mom T x n s (fun o => o.Y - Sum.elim (T.R1 o) o.W ⬝ᵥ T.nuHat s x n) = 0 := by
  funext k
  have := congrFun (foc T x n s hΨ) (Sum.inl k)
  rw [avg_apply] at this
  unfold mom; rw [avg_apply]
  simpa using this

lemma foc_Z (hΨ : IsUnit (T.PsiHat1 s x n).det) :
    (Tuning.avg n fun i => (T.wt s T.h (x i) * ((x i).Y -
        Sum.elim (T.R1 (x i)) (x i).W ⬝ᵥ T.nuHat s x n)) • (x i).Z) = 0 := by
  funext k
  have := congrFun (foc T x n s hΨ) (Sum.inr k)
  rw [avg_apply] at this
  rw [avg_apply]
  simpa using this

lemma dot_split (r : Fin 2 → ℝ) (w : Fin q → ℝ) (ν : Fin 2 ⊕ Fin q → ℝ) :
    Sum.elim r w ⬝ᵥ ν = r ⬝ᵥ (fun k => ν (Sum.inl k)) + w ⬝ᵥ (fun j => ν (Sum.inr j)) := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- `llCoef Y = α̂ + Σ_j γ̂_j llCoef W_j`. -/
lemma ll_decomp (hΓ : IsUnit (T.GammaHat1 s x n).det) (hΨ : IsUnit (T.PsiHat1 s x n).det) :
    T.llCoef s x n Obs.Y = (fun k => T.nuHat s x n (Sum.inl k)) +
      ∑ j, T.gammaHat s x n j • T.llCoef s x n (fun o => o.W j) := by
  have hf := foc_R T x n s hΨ
  have e1 : (fun o : Obs q => o.Y - Sum.elim (T.R1 o) o.W ⬝ᵥ T.nuHat s x n) =
      fun o => (o.Y - T.R1 o ⬝ᵥ (fun k => T.nuHat s x n (Sum.inl k))) -
        o.W ⬝ᵥ T.gammaHat s x n := by
    funext o; rw [dot_split]; unfold Tuning.gammaHat; ring
  rw [e1, mom_sub, mom_sub, mom_R, mom_W, sub_sub, sub_eq_zero] at hf
  rw [llCoef_eq, hf, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hΓ, one_mulVec, mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_smul, llCoef_eq]

lemma side_eq (hΓ : IsUnit (T.GammaHat1 s x n).det) (hΨ : IsUnit (T.PsiHat1 s x n).det) :
    T.betaHat0 s x n Obs.Y = T.alphaHat0 s x n + T.betaHatW0 s x n ⬝ᵥ T.gammaHat s x n := by
  have := congrFun (ll_decomp T x n s hΓ hΨ) 0
  unfold Tuning.betaHat0 Tuning.alphaHat0 Tuning.betaHatW0
  rw [this]
  simp [dotProduct, Finset.sum_apply, mul_comm, Tuning.betaHat0]

lemma wperp_dot (v : Fin q → ℝ) (o : Obs q) :
    T.Wperp x n o ⬝ᵥ v = o.W ⬝ᵥ v -
      T.R1 o ⬝ᵥ ∑ j, v j • T.llCoef Side.minus x n (fun o' => o'.W j) := by
  unfold Tuning.Wperp
  simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma Q_mulVec (v : Fin q → ℝ) :
    T.QminusAvg x n *ᵥ v = Tuning.avg n fun i =>
      (T.wt Side.minus T.h (x i) * (T.Wperp x n (x i) ⬝ᵥ v)) • (x i).Z := by
  unfold Tuning.QminusAvg; rw [avg_mulVec]

lemma Q_ker (hΓ : IsUnit (T.GammaHat1 Side.minus x n).det)
    (hΨ : IsUnit (T.PsiHat1 Side.minus x n).det) (v : Fin q → ℝ)
    (hv0 : T.QminusAvg x n *ᵥ v = 0) : v = 0 := by
  let a : Fin 2 → ℝ := -∑ j, v j • T.llCoef Side.minus x n (fun o' => o'.W j)
  have hinj : Function.Injective (T.PsiHat1 Side.minus x n).mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hΨ)
  have hpt : ∀ o : Obs q, Sum.elim (T.R1 o) o.W ⬝ᵥ Sum.elim a v = T.Wperp x n o ⬝ᵥ v := by
    intro o; rw [wperp_dot, dot_split]; simp only [a, dotProduct_neg]
    simp; ring
  have hmom : mom T x n Side.minus (fun o => T.Wperp x n o ⬝ᵥ v) = 0 := by
    have e : (fun o => T.Wperp x n o ⬝ᵥ v) = fun o => o.W ⬝ᵥ v -
        T.R1 o ⬝ᵥ ∑ j, v j • T.llCoef Side.minus x n (fun o' => o'.W j) := by
      funext o; exact wperp_dot T x n v o
    rw [e, mom_sub, mom_W, mom_R, mulVec_sum]
    simp_rw [mulVec_smul, llCoef_eq, mulVec_mulVec, mul_nonsing_inv _ hΓ, one_mulVec]
    simp
  have key : T.PsiHat1 Side.minus x n *ᵥ Sum.elim a v = 0 := by
    unfold Tuning.PsiHat1; rw [avg_mulVec]
    simp_rw [hpt]
    funext c
    rw [avg_apply]
    rcases c with k | j
    · have := congrFun hmom k
      unfold mom at this; rw [avg_apply] at this
      simpa using this
    · have := congrFun hv0 j
      rw [Q_mulVec, avg_apply] at this
      simpa using this
  have : Sum.elim a v = 0 := hinj (by rw [key, mulVec_zero])
  funext j; exact congrFun this (Sum.inr j)

lemma Q_isUnit (hΓ : IsUnit (T.GammaHat1 Side.minus x n).det)
    (hΨ : IsUnit (T.PsiHat1 Side.minus x n).det) : IsUnit (T.QminusAvg x n) := by
  rw [← mulVec_injective_iff_isUnit]
  intro v1 v2 hv
  have := Q_ker T x n hΓ hΨ (v1 - v2) (by rw [mulVec_sub, hv, sub_self])
  exact sub_eq_zero.1 this

lemma Z_eq (hΓ : IsUnit (T.GammaHat1 Side.minus x n).det)
    (hΨ : IsUnit (T.PsiHat1 Side.minus x n).det) :
    (Tuning.avg n fun i => (T.wt Side.minus T.h (x i) * T.Yperp x n (x i)) • (x i).Z) =
      T.QminusAvg x n *ᵥ T.gammaHat Side.minus x n := by
  have hf := foc_Z T x n Side.minus hΨ
  have hll := ll_decomp T x n Side.minus hΓ hΨ
  have hpt : ∀ o : Obs q, T.Yperp x n o = T.Wperp x n o ⬝ᵥ T.gammaHat Side.minus x n +
      (o.Y - Sum.elim (T.R1 o) o.W ⬝ᵥ T.nuHat Side.minus x n) := by
    intro o
    rw [wperp_dot, dot_split]
    unfold Tuning.Yperp
    rw [hll, dotProduct_add]
    unfold Tuning.gammaHat
    ring
  simp_rw [hpt, mul_add, add_smul]
  rw [avg_add, hf, add_zero, Q_mulVec]

end

end PDDP1

open PDDP1 in
theorem solution {q : ℕ} (T : PlaceboDiscontinuity.Tuning) (x : ℕ → PlaceboDiscontinuity.Obs q) (n : ℕ)
    (hΓ : ∀ s : PlaceboDiscontinuity.Side, IsUnit (T.GammaHat1 s x n).det)
    (hΨ : ∀ s : PlaceboDiscontinuity.Side, IsUnit (T.PsiHat1 s x n).det) :
    T.tauHatPdd x n = T.tauHatYRdd x n - T.tauHatWRdd x n ⬝ᵥ T.gammaHat PlaceboDiscontinuity.Side.minus x n ∧
    T.gammaHat PlaceboDiscontinuity.Side.minus x n = T.gammaTildeMinus x n := by
  refine ⟨?_, ?_⟩
  · have hp := side_eq T x n PlaceboDiscontinuity.Side.plus (hΓ _) (hΨ _)
    have hm := side_eq T x n PlaceboDiscontinuity.Side.minus (hΓ _) (hΨ _)
    unfold PlaceboDiscontinuity.Tuning.tauHatPdd PlaceboDiscontinuity.Tuning.tauHatYRdd
      PlaceboDiscontinuity.Tuning.tauHatWRdd
    rw [hp, hm, sub_dotProduct]
    ring
  · have hQ := Q_isUnit T x n (hΓ _) (hΨ _)
    have hQd : IsUnit (T.QminusAvg x n).det := (isUnit_iff_isUnit_det _).1 hQ
    unfold PlaceboDiscontinuity.Tuning.gammaTildeMinus
    rw [Z_eq T x n (hΓ _) (hΨ _), mulVec_mulVec, nonsing_inv_mul _ hQd, one_mulVec]
