-- Prove2me | solution 1 for Arxiv2412_03183.closed_form_gain_update
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T19:51:51.085962+00:00
-- url     : https://prove2.me/submissions/7663bf9b-585f-4aa8-a58c-86d6fc5e84fc

import Mathlib
import Definitions.hex_a9.hex_89.Def_Arxiv2412_03183_Basic

open Finset
open Arxiv2412_03183

section Helpers

variable {S : Type*} [Fintype S] [DecidableEq S] {N : S → ℕ} {M Nx Ny : ℕ}

private lemma stepWeight_pos (D : ObsSetup S N M Nx Ny) (p : GainIdx N) (h : 0 < p.2.val) :
    0 < stepWeight D p h := by
  unfold stepWeight predIdx
  apply one_div_pos.mpr
  have hlt : (⟨p.2.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩ : Fin (N p.1)) < p.2 := by
    change p.2.val - 1 < p.2.val
    omega
  have htime := D.time_lt p.1 ⟨p.2.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩ p.2 hlt
  linarith

private lemma prevWeight_nonneg (D : ObsSetup S N M Nx Ny) (p : GainIdx N) :
    0 ≤ prevWeight D p := by
  unfold prevWeight
  split_ifs with h
  · exact le_of_lt (stepWeight_pos D p h)
  · exact le_rfl

private lemma nextWeight_nonneg (D : ObsSetup S N M Nx Ny) (p : GainIdx N) :
    0 ≤ nextWeight D p := by
  unfold nextWeight
  split_ifs with h
  · exact le_of_lt (stepWeight_pos D (succIdx p h) (Nat.succ_pos _))
  · exact le_rfl

private lemma coefA_pos (D : ObsSetup S N M Nx Ny) {mu1 mu2 rho : ℝ}
    (hmu1 : 0 ≤ mu1) (hmu2 : 0 ≤ mu2) (hrho : 0 < rho) (h : Gains N) (p : GainIdx N) :
    0 < coefA D mu1 mu2 rho h p := by
  unfold coefA
  have hsum : 0 ≤ ∑ k ∈ visOf D p, ‖D.vobs k‖ ^ 2 * ‖h (D.second k)‖ ^ 2 / D.sigma k ^ 2 := by
    apply Finset.sum_nonneg
    intro k _
    have hs := D.sigma_pos k
    positivity
  have hw1 := prevWeight_nonneg D p
  have hw2 := nextWeight_nonneg D p
  have hreg : 0 ≤ (mu1 + mu2) * (prevWeight D p + nextWeight D p) := by positivity
  linarith

private lemma norm_sq_sub_eq (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (a * starRingEnd ℂ b).re + ‖b‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_sq_mul_sub_eq (u z y : ℂ) :
    ‖u * z - y‖ ^ 2 =
      ‖u‖ ^ 2 * ‖z‖ ^ 2 - 2 * (z * starRingEnd ℂ (y * starRingEnd ℂ u)).re + ‖y‖ ^ 2 := by
  rw [norm_sq_sub_eq (u * z) y, norm_mul, mul_pow]
  have hre : (u * z * starRingEnd ℂ y).re =
      (z * starRingEnd ℂ (y * starRingEnd ℂ u)).re := by
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring_nf
  rw [hre]

private lemma re_mul_conj_le (z b : ℂ) :
    (z * starRingEnd ℂ b).re ≤ ‖z‖ * ‖b‖ := by
  calc (z * starRingEnd ℂ b).re
      ≤ ‖z * starRingEnd ℂ b‖ := Complex.re_le_norm _
    _ = ‖z‖ * ‖starRingEnd ℂ b‖ := norm_mul _ _
    _ = ‖z‖ * ‖b‖ := by rw [Complex.norm_conj]

private lemma dup_involutive (D : ObsSetup S N M Nx Ny) {dup : Fin M → Fin M}
    (hdup : ∀ k, D.first (dup k) = D.second k ∧ D.second (dup k) = D.first k ∧
      D.vobs (dup k) = starRingEnd ℂ (D.vobs k) ∧ D.sigma (dup k) = D.sigma k ∧
      D.u (dup k) = -D.u k ∧ D.v (dup k) = -D.v k) :
    Function.Involutive dup := by
  intro k
  apply D.injective
  have h1 := hdup k
  have h2 := hdup (dup k)
  have hf : D.first (dup (dup k)) = D.first k := by rw [h2.1, h1.2.1]
  have hs : D.second (dup (dup k)) = D.second k := by rw [h2.2.1, h1.1]
  simp only [hf, hs]

private lemma visFT_dup (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny) {dup : Fin M → Fin M}
    (hdup : ∀ k, D.first (dup k) = D.second k ∧ D.second (dup k) = D.first k ∧
      D.vobs (dup k) = starRingEnd ℂ (D.vobs k) ∧ D.sigma (dup k) = D.sigma k ∧
      D.u (dup k) = -D.u k ∧ D.v (dup k) = -D.v k) (k : Fin M) :
    visFT D x (dup k) = starRingEnd ℂ (visFT D x k) := by
  unfold visFT
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  congr 1
  have hu := (hdup k).2.2.2.2.1
  have hv := (hdup k).2.2.2.2.2
  rw [hu, hv]
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma extDataLoss_eq_single_sum (D : ObsSetup S N M Nx Ny) (hdup_ex : IsConjDuplicated D)
    (x : Image Nx Ny) (g h : Gains N) :
    extDataLoss D x g h =
      ∑ p : GainIdx N, ∑ k ∈ visOf D p,
        (1 / (2 * D.sigma k ^ 2)) *
          ‖D.vobs k * g p * starRingEnd ℂ (h (D.second k)) - visFT D x k‖ ^ 2 := by
  rcases hdup_ex with ⟨dup, hdup⟩
  have hinv := dup_involutive D hdup
  have hsplit : extDataLoss D x g h =
      (∑ k, (1 / (4 * D.sigma k ^ 2)) *
        ‖D.vobs k * g (D.first k) * starRingEnd ℂ (h (D.second k)) - visFT D x k‖ ^ 2) +
      (∑ k, (1 / (4 * D.sigma k ^ 2)) *
        ‖D.vobs k * h (D.first k) * starRingEnd ℂ (g (D.second k)) - visFT D x k‖ ^ 2) := by
    unfold extDataLoss
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hsecond :
      (∑ k, (1 / (4 * D.sigma k ^ 2)) *
        ‖D.vobs k * h (D.first k) * starRingEnd ℂ (g (D.second k)) - visFT D x k‖ ^ 2) =
      (∑ k, (1 / (4 * D.sigma k ^ 2)) *
        ‖D.vobs k * g (D.first k) * starRingEnd ℂ (h (D.second k)) - visFT D x k‖ ^ 2) := by
    refine Fintype.sum_equiv (hinv.toPerm dup) _ _ ?_
    intro k
    have hk := hdup k
    have hvis := visFT_dup D x hdup k
    change (1 / (4 * D.sigma k ^ 2)) *
        ‖D.vobs k * h (D.first k) * starRingEnd ℂ (g (D.second k)) - visFT D x k‖ ^ 2 =
      (1 / (4 * D.sigma (dup k) ^ 2)) *
        ‖D.vobs (dup k) * g (D.first (dup k)) * starRingEnd ℂ (h (D.second (dup k))) -
          visFT D x (dup k)‖ ^ 2
    rw [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hvis]
    congr 1
    have hconj :
        D.vobs k * h (D.first k) * starRingEnd ℂ (g (D.second k)) - visFT D x k =
          starRingEnd ℂ (starRingEnd ℂ (D.vobs k) * g (D.second k) *
            starRingEnd ℂ (h (D.first k)) - starRingEnd ℂ (visFT D x k)) := by
      simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    rw [hconj, Complex.norm_conj]
  rw [hsplit, hsecond, ← Finset.sum_add_distrib]
  have hcombine :
      (∑ k : Fin M,
        ((1 / (4 * D.sigma k ^ 2)) *
          ‖D.vobs k * g (D.first k) * starRingEnd ℂ (h (D.second k)) - visFT D x k‖ ^ 2 +
        (1 / (4 * D.sigma k ^ 2)) *
          ‖D.vobs k * g (D.first k) * starRingEnd ℂ (h (D.second k)) - visFT D x k‖ ^ 2)) =
      ∑ k : Fin M,
        (1 / (2 * D.sigma k ^ 2)) *
          ‖D.vobs k * g (D.first k) * starRingEnd ℂ (h (D.second k)) - visFT D x k‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hcombine]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := D.first)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro p _
  unfold visOf
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_filter] at hk
  rw [hk.2]

private lemma sum_fin_pred_eq_sum_succ : ∀ (n : ℕ) (G : Fin n → Fin n → ℝ),
    (∑ i : Fin n, if hp : 0 < i.val then
        G i ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else 0) =
      ∑ j : Fin n, if hq : j.val + 1 < n then G ⟨j.val + 1, hq⟩ j else 0
  | 0, _ => by simp
  | m + 1, G => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add,
      Fin.val_last, lt_self_iff_false, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    have hpos : 0 < (j.succ : Fin (m + 1)).val := Nat.succ_pos j.val
    have hlt : (j.castSucc : Fin (m + 1)).val + 1 < m + 1 := Nat.succ_lt_succ j.isLt
    rw [dif_pos hpos, dif_pos hlt]
    congr 1

private lemma sum_pred_eq_sum_succ (F : GainIdx N → GainIdx N → ℝ) :
    (∑ p : GainIdx N, if hp : 0 < p.2.val then F p (predIdx p hp) else 0) =
      ∑ q : GainIdx N, if hq : q.2.val + 1 < N q.1 then F (succIdx q hq) q else 0 := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro α _
  exact sum_fin_pred_eq_sum_succ (N α) (fun i j => F ⟨α, i⟩ ⟨α, j⟩)

private lemma extGainReg_eq_separable (D : ObsSetup S N M Nx Ny) (mu1 mu2 : ℝ) (g h : Gains N) :
    extGainReg D mu1 mu2 g h =
      ∑ p : GainIdx N,
        (mu1 / 2 * (prevWeight D p * ‖g p - prevVal h p‖ ^ 2 +
            nextWeight D p * ‖g p - nextVal h p‖ ^ 2) +
          mu2 / 2 * (prevWeight D p * (‖g p‖ - ‖prevVal h p‖) ^ 2 +
            nextWeight D p * (‖g p‖ - ‖nextVal h p‖) ^ 2)) := by
  have hsplit : extGainReg D mu1 mu2 g h =
      (∑ p : GainIdx N, if hp : 0 < p.2.val then
        stepWeight D p hp * (mu1 / 2 * ‖g p - h (predIdx p hp)‖ ^ 2 +
          mu2 / 2 * (‖g p‖ - ‖h (predIdx p hp)‖) ^ 2) else 0) +
      (∑ p : GainIdx N, if hp : 0 < p.2.val then
        stepWeight D p hp * (mu1 / 2 * ‖h p - g (predIdx p hp)‖ ^ 2 +
          mu2 / 2 * (‖h p‖ - ‖g (predIdx p hp)‖) ^ 2) else 0) := by
    unfold extGainReg
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> ring
  have hfirst :
      (∑ p : GainIdx N, if hp : 0 < p.2.val then
        stepWeight D p hp * (mu1 / 2 * ‖g p - h (predIdx p hp)‖ ^ 2 +
          mu2 / 2 * (‖g p‖ - ‖h (predIdx p hp)‖) ^ 2) else 0) =
      ∑ p : GainIdx N,
        (mu1 / 2 * (prevWeight D p * ‖g p - prevVal h p‖ ^ 2) +
          mu2 / 2 * (prevWeight D p * (‖g p‖ - ‖prevVal h p‖) ^ 2)) := by
    apply Finset.sum_congr rfl
    intro p _
    unfold prevWeight prevVal
    split_ifs <;> ring
  have hsecond :
      (∑ p : GainIdx N, if hp : 0 < p.2.val then
        stepWeight D p hp * (mu1 / 2 * ‖h p - g (predIdx p hp)‖ ^ 2 +
          mu2 / 2 * (‖h p‖ - ‖g (predIdx p hp)‖) ^ 2) else 0) =
      ∑ q : GainIdx N,
        (mu1 / 2 * (nextWeight D q * ‖g q - nextVal h q‖ ^ 2) +
          mu2 / 2 * (nextWeight D q * (‖g q‖ - ‖nextVal h q‖) ^ 2)) := by
    let F : GainIdx N → GainIdx N → ℝ := fun p q =>
      (1 / (D.time p - D.time q)) *
        (mu1 / 2 * ‖h p - g q‖ ^ 2 + mu2 / 2 * (‖h p‖ - ‖g q‖) ^ 2)
    have hL :
        (∑ p : GainIdx N, if hp : 0 < p.2.val then
          stepWeight D p hp * (mu1 / 2 * ‖h p - g (predIdx p hp)‖ ^ 2 +
            mu2 / 2 * (‖h p‖ - ‖g (predIdx p hp)‖) ^ 2) else 0) =
        ∑ p : GainIdx N, if hp : 0 < p.2.val then F p (predIdx p hp) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      split_ifs with hp <;> rfl
    rw [hL, sum_pred_eq_sum_succ F]
    apply Finset.sum_congr rfl
    intro q _
    unfold nextWeight nextVal
    split_ifs with hq
    · dsimp only [F]
      have hpred : predIdx (succIdx q hq) (Nat.succ_pos _) = q := by
        unfold predIdx succIdx
        ext
        · rfl
        · exact heq_of_eq (by ext; simp)
      have hsw : stepWeight D (succIdx q hq) (Nat.succ_pos _) =
          1 / (D.time (succIdx q hq) - D.time q) := by
        unfold stepWeight
        rw [hpred]
      rw [hsw, norm_sub_rev (h (succIdx q hq)) (g q)]
      ring
    · ring
  rw [hsplit, hfirst, hsecond, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

private noncomputable def subproblemConst (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny)
    (mu1 mu2 rho : ℝ) (h : Gains N) : ℝ :=
  (∑ p : GainIdx N, ∑ k ∈ visOf D p, ‖visFT D x k‖ ^ 2 / (2 * D.sigma k ^ 2)) +
  (∑ p : GainIdx N,
    ((mu1 + mu2) / 2 * (prevWeight D p * ‖prevVal h p‖ ^ 2 +
      nextWeight D p * ‖nextVal h p‖ ^ 2) + rho / 2 * ‖h p‖ ^ 2))

private lemma subproblemObjective_eq_quadratic (D : ObsSetup S N M Nx Ny)
    (hdup : IsConjDuplicated D) (x : Image Nx Ny) (mu1 mu2 rho : ℝ) (h g : Gains N) :
    subproblemObjective D x mu1 mu2 rho h g =
      subproblemConst D x mu1 mu2 rho h +
        ∑ p : GainIdx N,
          (1 / 2 * coefA D mu1 mu2 rho h p * ‖g p‖ ^ 2 -
            (g p * starRingEnd ℂ (coefB D x mu1 rho h p)).re -
            coefC D mu2 h p * ‖g p‖) := by
  unfold subproblemObjective subproblemConst
  rw [extDataLoss_eq_single_sum D hdup x g h, extGainReg_eq_separable D mu1 mu2 g h,
    Finset.mul_sum]
  -- Combine all sums over p
  have h1 :
      (∑ p : GainIdx N, ∑ k ∈ visOf D p,
        (1 / (2 * D.sigma k ^ 2)) *
          ‖D.vobs k * g p * starRingEnd ℂ (h (D.second k)) - visFT D x k‖ ^ 2) =
      (∑ p : GainIdx N, ∑ k ∈ visOf D p, ‖visFT D x k‖ ^ 2 / (2 * D.sigma k ^ 2)) +
      ∑ p : GainIdx N,
        (1 / 2 * (∑ k ∈ visOf D p, ‖D.vobs k‖ ^ 2 * ‖h (D.second k)‖ ^ 2 / D.sigma k ^ 2) *
          ‖g p‖ ^ 2 -
        (g p * starRingEnd ℂ (∑ k ∈ visOf D p,
          visFT D x k * starRingEnd ℂ (D.vobs k) * h (D.second k) /
            ((D.sigma k ^ 2 : ℝ) : ℂ))).re) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_sum, Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hmul : D.vobs k * g p * starRingEnd ℂ (h (D.second k)) =
        (D.vobs k * starRingEnd ℂ (h (D.second k))) * g p := by ring
    rw [hmul, norm_sq_mul_sub_eq, norm_mul, Complex.norm_conj, mul_pow]
    have hre :
        (g p * starRingEnd ℂ (visFT D x k * starRingEnd ℂ (D.vobs k) * h (D.second k) /
          ((D.sigma k ^ 2 : ℝ) : ℂ))).re =
        (g p * starRingEnd ℂ (visFT D x k *
          starRingEnd ℂ (D.vobs k * starRingEnd ℂ (h (D.second k))))).re / D.sigma k ^ 2 := by
      have hconj_eq :
          starRingEnd ℂ (visFT D x k * starRingEnd ℂ (D.vobs k) * h (D.second k) /
            ((D.sigma k ^ 2 : ℝ) : ℂ)) =
          starRingEnd ℂ (visFT D x k *
            starRingEnd ℂ (D.vobs k * starRingEnd ℂ (h (D.second k)))) /
            ((D.sigma k ^ 2 : ℝ) : ℂ) := by
        simp only [map_div₀, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
        ring
      rw [hconj_eq, ← mul_div_assoc, Complex.div_ofReal_re]
    rw [hre]
    ring
  rw [h1]
  have h2 :
      (∑ p : GainIdx N,
        (mu1 / 2 * (prevWeight D p * ‖g p - prevVal h p‖ ^ 2 +
            nextWeight D p * ‖g p - nextVal h p‖ ^ 2) +
          mu2 / 2 * (prevWeight D p * (‖g p‖ - ‖prevVal h p‖) ^ 2 +
            nextWeight D p * (‖g p‖ - ‖nextVal h p‖) ^ 2))) +
      (∑ p : GainIdx N, rho / 2 * ‖g p - h p‖ ^ 2) =
      (∑ p : GainIdx N,
        ((mu1 + mu2) / 2 * (prevWeight D p * ‖prevVal h p‖ ^ 2 +
          nextWeight D p * ‖nextVal h p‖ ^ 2) + rho / 2 * ‖h p‖ ^ 2)) +
      (∑ p : GainIdx N,
        (1 / 2 * (rho + (mu1 + mu2) * (prevWeight D p + nextWeight D p)) * ‖g p‖ ^ 2 -
          (g p * starRingEnd ℂ ((rho : ℂ) * h p +
            (mu1 : ℂ) * ((prevWeight D p : ℂ) * prevVal h p +
              (nextWeight D p : ℂ) * nextVal h p))).re -
          coefC D mu2 h p * ‖g p‖)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [norm_sq_sub_eq (g p) (prevVal h p), norm_sq_sub_eq (g p) (nextVal h p),
      norm_sq_sub_eq (g p) (h p)]
    unfold coefC
    have hre_lin :
        (g p * starRingEnd ℂ ((rho : ℂ) * h p +
          (mu1 : ℂ) * ((prevWeight D p : ℂ) * prevVal h p +
            (nextWeight D p : ℂ) * nextVal h p))).re =
        rho * (g p * starRingEnd ℂ (h p)).re +
          mu1 * (prevWeight D p * (g p * starRingEnd ℂ (prevVal h p)).re +
            nextWeight D p * (g p * starRingEnd ℂ (nextVal h p)).re) := by
      simp only [map_add, map_mul, Complex.conj_ofReal, mul_add, Complex.add_re]
      have ha : ∀ (r : ℝ) (z w : ℂ), (z * ((r : ℂ) * w)).re = r * (z * w).re := by
        intro r z w
        have : z * ((r : ℂ) * w) = (r : ℂ) * (z * w) := by ring
        rw [this, Complex.re_ofReal_mul]
      have hb : ∀ (r1 r2 : ℝ) (z w : ℂ),
          (z * ((r1 : ℂ) * ((r2 : ℂ) * w))).re = r1 * (r2 * (z * w).re) := by
        intro r1 r2 z w
        have : z * ((r1 : ℂ) * ((r2 : ℂ) * w)) = (r1 : ℂ) * ((r2 : ℂ) * (z * w)) := by ring
        rw [this, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rw [ha, hb, hb]
    rw [hre_lin]
    ring
  have h3 :
      (∑ p : GainIdx N,
        (1 / 2 * (∑ k ∈ visOf D p, ‖D.vobs k‖ ^ 2 * ‖h (D.second k)‖ ^ 2 / D.sigma k ^ 2) *
          ‖g p‖ ^ 2 -
        (g p * starRingEnd ℂ (∑ k ∈ visOf D p,
          visFT D x k * starRingEnd ℂ (D.vobs k) * h (D.second k) /
            ((D.sigma k ^ 2 : ℝ) : ℂ))).re)) +
      (∑ p : GainIdx N,
        (1 / 2 * (rho + (mu1 + mu2) * (prevWeight D p + nextWeight D p)) * ‖g p‖ ^ 2 -
          (g p * starRingEnd ℂ ((rho : ℂ) * h p +
            (mu1 : ℂ) * ((prevWeight D p : ℂ) * prevVal h p +
              (nextWeight D p : ℂ) * nextVal h p))).re -
          coefC D mu2 h p * ‖g p‖)) =
      ∑ p : GainIdx N,
        (1 / 2 * coefA D mu1 mu2 rho h p * ‖g p‖ ^ 2 -
          (g p * starRingEnd ℂ (coefB D x mu1 rho h p)).re -
          coefC D mu2 h p * ‖g p‖) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    unfold coefA coefB
    simp only [map_add, mul_add, Complex.add_re]
    ring
  linarith

private lemma norm_closedFormGain (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny)
    (mu1 mu2 rho : ℝ) (h : Gains N) (p : GainIdx N)
    (hb : coefB D x mu1 rho h p ≠ 0) (hr : 0 ≤ coefR D x mu1 mu2 rho h p) :
    ‖closedFormGain D x mu1 mu2 rho h p‖ = coefR D x mu1 mu2 rho h p := by
  unfold closedFormGain
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hb), mul_one]

private lemma re_closedFormGain_mul_conj_coefB (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny)
    (mu1 mu2 rho : ℝ) (h : Gains N) (p : GainIdx N)
    (hb : coefB D x mu1 rho h p ≠ 0) :
    (closedFormGain D x mu1 mu2 rho h p * starRingEnd ℂ (coefB D x mu1 rho h p)).re =
      coefR D x mu1 mu2 rho h p * ‖coefB D x mu1 rho h p‖ := by
  unfold closedFormGain
  have hbn : ‖coefB D x mu1 rho h p‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hprod :
      ((coefR D x mu1 mu2 rho h p : ℂ) *
          (coefB D x mu1 rho h p / (‖coefB D x mu1 rho h p‖ : ℂ))) *
        starRingEnd ℂ (coefB D x mu1 rho h p) =
      ((coefR D x mu1 mu2 rho h p * ‖coefB D x mu1 rho h p‖ : ℝ) : ℂ) := by
    have hbb : coefB D x mu1 rho h p * starRingEnd ℂ (coefB D x mu1 rho h p) =
        ((‖coefB D x mu1 rho h p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.sq_norm]
    have hstep :
        ((coefR D x mu1 mu2 rho h p : ℂ) *
            (coefB D x mu1 rho h p / (‖coefB D x mu1 rho h p‖ : ℂ))) *
          starRingEnd ℂ (coefB D x mu1 rho h p) =
        (coefR D x mu1 mu2 rho h p : ℂ) *
          ((coefB D x mu1 rho h p * starRingEnd ℂ (coefB D x mu1 rho h p)) /
            (‖coefB D x mu1 rho h p‖ : ℂ)) := by ring
    rw [hstep, hbb]
    push_cast
    have hbnC : (‖coefB D x mu1 rho h p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbn
    field_simp [hbnC]
  rw [hprod, Complex.ofReal_re]

private lemma closedFormGain_mem_feasible (D : ObsSetup S N M Nx Ny) (x : Image Nx Ny)
    (mu1 mu2 rho : ℝ) (hmu1 : 0 ≤ mu1) (hmu2 : 0 ≤ mu2) (hrho : 0 < rho) (h : Gains N)
    (hb : ∀ p, coefB D x mu1 rho h p ≠ 0) (hr : ∀ p, 0 ≤ coefR D x mu1 mu2 rho h p) :
    closedFormGain D x mu1 mu2 rho h ∈ gainFeasible N := by
  intro α
  have hnorm : ∑ i : Fin (N α), ‖closedFormGain D x mu1 mu2 rho h ⟨α, i⟩‖ =
      ∑ i : Fin (N α), coefR D x mu1 mu2 rho h ⟨α, i⟩ := by
    apply Finset.sum_congr rfl
    intro i _
    exact norm_closedFormGain D x mu1 mu2 rho h ⟨α, i⟩ (hb _) (hr _)
  rw [hnorm]
  by_cases hN : N α = 0
  · have : IsEmpty (Fin (N α)) := by rw [hN]; infer_instance
    simp [hN]
  · have hden_pos : 0 < ∑ i : Fin (N α), 1 / coefA D mu1 mu2 rho h ⟨α, i⟩ := by
      apply Finset.sum_pos
      · intro i _
        exact one_div_pos.mpr (coefA_pos D hmu1 hmu2 hrho h ⟨α, i⟩)
      · rw [Finset.univ_nonempty_iff]
        exact ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    have hsum_r : ∑ i : Fin (N α), coefR D x mu1 mu2 rho h ⟨α, i⟩ =
        (∑ i : Fin (N α),
          (‖coefB D x mu1 rho h ⟨α, i⟩‖ + coefC D mu2 h ⟨α, i⟩) /
            coefA D mu1 mu2 rho h ⟨α, i⟩) -
        etaMult D x mu1 mu2 rho h α *
          (∑ i : Fin (N α), 1 / coefA D mu1 mu2 rho h ⟨α, i⟩) := by
      unfold coefR
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum_r]
    unfold etaMult
    have hden_ne : (∑ i : Fin (N α), 1 / coefA D mu1 mu2 rho h ⟨α, i⟩) ≠ 0 := ne_of_gt hden_pos
    field_simp [hden_ne]
    ring

private lemma subproblemObjective_sub_closedFormGain (D : ObsSetup S N M Nx Ny)
    (hdup : IsConjDuplicated D) (x : Image Nx Ny) (mu1 mu2 rho : ℝ)
    (hmu1 : 0 ≤ mu1) (hmu2 : 0 ≤ mu2) (hrho : 0 < rho) (h : Gains N)
    (hb : ∀ p, coefB D x mu1 rho h p ≠ 0) (hr : ∀ p, 0 ≤ coefR D x mu1 mu2 rho h p)
    {g : Gains N} (hg : g ∈ gainFeasible N) :
    subproblemObjective D x mu1 mu2 rho h g -
      subproblemObjective D x mu1 mu2 rho h (closedFormGain D x mu1 mu2 rho h) =
      ∑ p : GainIdx N,
        (1 / 2 * coefA D mu1 mu2 rho h p * (‖g p‖ - coefR D x mu1 mu2 rho h p) ^ 2 +
          (‖g p‖ * ‖coefB D x mu1 rho h p‖ -
            (g p * starRingEnd ℂ (coefB D x mu1 rho h p)).re)) := by
  set ghat := closedFormGain D x mu1 mu2 rho h
  have hghat_feas : ghat ∈ gainFeasible N :=
    closedFormGain_mem_feasible D x mu1 mu2 rho hmu1 hmu2 hrho h hb hr
  have heta_zero :
      ∑ p : GainIdx N, etaMult D x mu1 mu2 rho h p.1 * (‖g p‖ - ‖ghat p‖) = 0 := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_eq_zero
    intro α _
    dsimp only
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hg α, hghat_feas α, sub_self, mul_zero]
  rw [subproblemObjective_eq_quadratic D hdup x mu1 mu2 rho h g,
    subproblemObjective_eq_quadratic D hdup x mu1 mu2 rho h ghat]
  have hdiff :
      (subproblemConst D x mu1 mu2 rho h +
          ∑ p : GainIdx N,
            (1 / 2 * coefA D mu1 mu2 rho h p * ‖g p‖ ^ 2 -
              (g p * starRingEnd ℂ (coefB D x mu1 rho h p)).re -
              coefC D mu2 h p * ‖g p‖)) -
      (subproblemConst D x mu1 mu2 rho h +
          ∑ p : GainIdx N,
            (1 / 2 * coefA D mu1 mu2 rho h p * ‖ghat p‖ ^ 2 -
              (ghat p * starRingEnd ℂ (coefB D x mu1 rho h p)).re -
              coefC D mu2 h p * ‖ghat p‖)) =
      (∑ p : GainIdx N,
        ((1 / 2 * coefA D mu1 mu2 rho h p * ‖g p‖ ^ 2 -
            (g p * starRingEnd ℂ (coefB D x mu1 rho h p)).re -
            coefC D mu2 h p * ‖g p‖) -
          (1 / 2 * coefA D mu1 mu2 rho h p * ‖ghat p‖ ^ 2 -
            (ghat p * starRingEnd ℂ (coefB D x mu1 rho h p)).re -
            coefC D mu2 h p * ‖ghat p‖))) +
      ∑ p : GainIdx N, etaMult D x mu1 mu2 rho h p.1 * (‖g p‖ - ‖ghat p‖) := by
    rw [heta_zero, add_zero, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have hnghat : ‖ghat p‖ = coefR D x mu1 mu2 rho h p :=
    norm_closedFormGain D x mu1 mu2 rho h p (hb p) (hr p)
  have hreghat : (ghat p * starRingEnd ℂ (coefB D x mu1 rho h p)).re =
      coefR D x mu1 mu2 rho h p * ‖coefB D x mu1 rho h p‖ :=
    re_closedFormGain_mul_conj_coefB D x mu1 mu2 rho h p (hb p)
  have ha_ne : coefA D mu1 mu2 rho h p ≠ 0 := ne_of_gt (coefA_pos D hmu1 hmu2 hrho h p)
  have har : coefA D mu1 mu2 rho h p * coefR D x mu1 mu2 rho h p =
      ‖coefB D x mu1 rho h p‖ + coefC D mu2 h p - etaMult D x mu1 mu2 rho h p.1 := by
    unfold coefR
    exact mul_div_cancel₀ _ ha_ne
  rw [hnghat, hreghat]
  linear_combination (‖g p‖ - coefR D x mu1 mu2 rho h p) * har

end Helpers

theorem solution {S : Type*} [Fintype S] [DecidableEq S] {N : S → ℕ}
    {M Nx Ny : ℕ} (D : ObsSetup S N M Nx Ny) (hdup : IsConjDuplicated D)
    (x : Image Nx Ny) (hx : x ∈ nonnegImages) (mu1 mu2 rho : ℝ) (hmu1 : 0 ≤ mu1)
    (hmu2 : 0 ≤ mu2) (hrho : 0 < rho) (h : Gains N)
    (hb : ∀ p, coefB D x mu1 rho h p ≠ 0) (hr : ∀ p, 0 ≤ coefR D x mu1 mu2 rho h p) :
    closedFormGain D x mu1 mu2 rho h ∈ gainFeasible N ∧
    IsMinOn (subproblemObjective D x mu1 mu2 rho h) (gainFeasible N)
      (closedFormGain D x mu1 mu2 rho h) ∧
    ∀ g ∈ gainFeasible N,
      subproblemObjective D x mu1 mu2 rho h g ≤
        subproblemObjective D x mu1 mu2 rho h (closedFormGain D x mu1 mu2 rho h) →
      g = closedFormGain D x mu1 mu2 rho h := by
  have hfeas := closedFormGain_mem_feasible D x mu1 mu2 rho hmu1 hmu2 hrho h hb hr
  have hterm_nonneg : ∀ (g : Gains N) (p : GainIdx N),
      0 ≤ 1 / 2 * coefA D mu1 mu2 rho h p * (‖g p‖ - coefR D x mu1 mu2 rho h p) ^ 2 +
        (‖g p‖ * ‖coefB D x mu1 rho h p‖ -
          (g p * starRingEnd ℂ (coefB D x mu1 rho h p)).re) := by
    intro g p
    have ha := le_of_lt (coefA_pos D hmu1 hmu2 hrho h p)
    have h1 : 0 ≤ 1 / 2 * coefA D mu1 mu2 rho h p * (‖g p‖ - coefR D x mu1 mu2 rho h p) ^ 2 := by
      positivity
    have h2 : 0 ≤ ‖g p‖ * ‖coefB D x mu1 rho h p‖ -
        (g p * starRingEnd ℂ (coefB D x mu1 rho h p)).re := by
      linarith [re_mul_conj_le (g p) (coefB D x mu1 rho h p)]
    linarith
  refine ⟨hfeas, ?_, ?_⟩
  · intro g hg
    have hdiff := subproblemObjective_sub_closedFormGain D hdup x mu1 mu2 rho hmu1 hmu2 hrho h hb hr hg
    have hsum_nonneg : 0 ≤ ∑ p : GainIdx N,
        (1 / 2 * coefA D mu1 mu2 rho h p * (‖g p‖ - coefR D x mu1 mu2 rho h p) ^ 2 +
          (‖g p‖ * ‖coefB D x mu1 rho h p‖ -
            (g p * starRingEnd ℂ (coefB D x mu1 rho h p)).re)) :=
      Finset.sum_nonneg fun p _ => hterm_nonneg g p
    change subproblemObjective D x mu1 mu2 rho h (closedFormGain D x mu1 mu2 rho h) ≤
      subproblemObjective D x mu1 mu2 rho h g
    linarith
  · intro g hg hle
    have hdiff := subproblemObjective_sub_closedFormGain D hdup x mu1 mu2 rho hmu1 hmu2 hrho h hb hr hg
    have hsum_nonneg : 0 ≤ ∑ p : GainIdx N,
        (1 / 2 * coefA D mu1 mu2 rho h p * (‖g p‖ - coefR D x mu1 mu2 rho h p) ^ 2 +
          (‖g p‖ * ‖coefB D x mu1 rho h p‖ -
            (g p * starRingEnd ℂ (coefB D x mu1 rho h p)).re)) :=
      Finset.sum_nonneg fun p _ => hterm_nonneg g p
    have hsum_zero : ∑ p : GainIdx N,
        (1 / 2 * coefA D mu1 mu2 rho h p * (‖g p‖ - coefR D x mu1 mu2 rho h p) ^ 2 +
          (‖g p‖ * ‖coefB D x mu1 rho h p‖ -
            (g p * starRingEnd ℂ (coefB D x mu1 rho h p)).re)) = 0 := by linarith
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => hterm_nonneg g p)).mp hsum_zero
    funext p
    have hp_zero := hall_zero p (Finset.mem_univ p)
    have ha_pos := coefA_pos D hmu1 hmu2 hrho h p
    have h1_nonneg : 0 ≤ 1 / 2 * coefA D mu1 mu2 rho h p *
        (‖g p‖ - coefR D x mu1 mu2 rho h p) ^ 2 := by positivity
    have h2_nonneg : 0 ≤ ‖g p‖ * ‖coefB D x mu1 rho h p‖ -
        (g p * starRingEnd ℂ (coefB D x mu1 rho h p)).re := by
      linarith [re_mul_conj_le (g p) (coefB D x mu1 rho h p)]
    have h1_zero : 1 / 2 * coefA D mu1 mu2 rho h p *
        (‖g p‖ - coefR D x mu1 mu2 rho h p) ^ 2 = 0 := by linarith
    have h2_zero : (g p * starRingEnd ℂ (coefB D x mu1 rho h p)).re =
        ‖g p‖ * ‖coefB D x mu1 rho h p‖ := by linarith
    have hsq_zero : (‖g p‖ - coefR D x mu1 mu2 rho h p) ^ 2 = 0 := by
      have hcoef_ne : 1 / 2 * coefA D mu1 mu2 rho h p ≠ 0 := by positivity
      exact (mul_eq_zero.mp h1_zero).resolve_left hcoef_ne
    have hnorm_eq : ‖g p‖ = coefR D x mu1 mu2 rho h p := by
      have := sq_eq_zero_iff.mp hsq_zero
      linarith
    have hdist_sq : ‖g p - closedFormGain D x mu1 mu2 rho h p‖ ^ 2 = 0 := by
      rw [norm_sq_sub_eq, norm_closedFormGain D x mu1 mu2 rho h p (hb p) (hr p), hnorm_eq]
      have hre_ghat : (g p * starRingEnd ℂ (closedFormGain D x mu1 mu2 rho h p)).re =
          coefR D x mu1 mu2 rho h p ^ 2 := by
        unfold closedFormGain
        have hconj :
            starRingEnd ℂ ((coefR D x mu1 mu2 rho h p : ℂ) *
              (coefB D x mu1 rho h p / (‖coefB D x mu1 rho h p‖ : ℂ))) =
            ((coefR D x mu1 mu2 rho h p / ‖coefB D x mu1 rho h p‖ : ℝ) : ℂ) *
              starRingEnd ℂ (coefB D x mu1 rho h p) := by
          simp only [map_mul, map_div₀, Complex.conj_ofReal]
          push_cast
          ring
        rw [hconj]
        have hassoc : g p * (((coefR D x mu1 mu2 rho h p / ‖coefB D x mu1 rho h p‖ : ℝ) : ℂ) *
            starRingEnd ℂ (coefB D x mu1 rho h p)) =
            ((coefR D x mu1 mu2 rho h p / ‖coefB D x mu1 rho h p‖ : ℝ) : ℂ) *
              (g p * starRingEnd ℂ (coefB D x mu1 rho h p)) := by ring
        rw [hassoc, Complex.re_ofReal_mul, h2_zero, hnorm_eq]
        have hbn : ‖coefB D x mu1 rho h p‖ ≠ 0 := norm_ne_zero_iff.mpr (hb p)
        field_simp [hbn]
      rw [hre_ghat]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdist_sq))
