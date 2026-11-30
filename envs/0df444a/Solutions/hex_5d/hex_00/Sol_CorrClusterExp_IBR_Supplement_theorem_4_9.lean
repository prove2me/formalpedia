-- Prove2me | solution 1 for CorrClusterExp.IBR.Supplement.theorem_4_9
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:13:18.457644+00:00
-- url     : https://prove2.me/submissions/30c0a667-da8d-4161-8ebd-597fdcd625d6

import Mathlib
import Definitions.hex_86.hex_a6.Def_CorrClusterExp_IBR_Setting

open CorrClusterExp
open CorrClusterExp.IBR

open Finset

theorem solution (q : ℝ) (hq0 : 0 < q) (hq : q ≤ 1 / 2) (n : ℕ) (c : Composition n)
    (hK : 0 < c.length) (v : Fin c.length → ℝ) (hv : StrictAnti v) (hvpos : ∀ k, 0 < v k)
    (w : Fin n → ℝ) (hw : ∀ (k : Fin c.length) (i : Fin (c.blocksFun k)), w (c.embedding k i) = v k) :
    VIBR q w c - VLB w ≤
        1 / 4 * ∑ k : Fin c.length, v k ^ 2 *
          (min (c.blocksFun k : ℝ) (v ⟨0, hK⟩ ^ 2 * n / (v k ^ 2 * c.blocksFun k)) +
            2 / (q * (1 - q)) + 4) ∧
      (1 / 4 * ∑ k : Fin c.length, v k ^ 2 *
          (min (c.blocksFun k : ℝ) (v ⟨0, hK⟩ ^ 2 * n / (v k ^ 2 * c.blocksFun k)) +
            2 / (q * (1 - q)) + 4) ≤
        1 / 4 * ∑ k : Fin c.length,
          (v ⟨0, hK⟩ * v k * Real.sqrt n + v k ^ 2 * (2 / (q * (1 - q)) + 4)) ∧
        v ⟨c.length - 1, Nat.sub_lt hK Nat.one_pos⟩ ^ 2 / 4 * n ≤ VLB w ∧
        VLB w ≤ v ⟨0, hK⟩ ^ 2 * n) ∧
      ∀ α : Fin c.length → ℝ, (∀ k, 0 < α k ∧ α k < 1) →
        (∀ k, (c.blocksFun k : ℝ) = α k * n) →
        VIBR q w c - VLB w ≤
          ∑ k : Fin c.length, (v ⟨0, hK⟩ ^ 2 / (4 * α k) +
            v k ^ 2 * (1 / (2 * q * (1 - q)) + 1)) := by
              open Matrix in
              · have hblock : ∀ (m : ℕ), 1 ≤ m → ∀ (v : ℝ), 0 < v → ∀ (y : Fin m → ℝ), (∀ i, 0 ≤ y i ∧ y i ≤ v) →    (∑ x : Fin m → Bool, fracLaw q m x = 1) ∧    (∑ x : Fin m → Bool, fracLaw q m x * (∑ i, y i * (if x i then (1:ℝ) else 0)) = q * ∑ i, y i) ∧    (∑ x : Fin m → Bool, fracLaw q m x * (∑ i, y i * (if x i then (1:ℝ) else 0))^2 - q^2 * (∑ i, y i)^2 ≤ q*(1-q)*m*v^2/4 + v^2/2 + q*(1-q)*v^2)  := by
                    have keyId : ∀ q r S X V W M : ℝ, r * M ^ 2 + (q - r) * M = W → V = W - (q * M) ^ 2 → M * (M - 1) * (r * S^2 + (q - r) * X - q^2 * S^2) = q*(1-q)*M*(M*X - S^2) + V*(S^2 - X) := by
                      intro q r S X V W M hEN2' hV
                      have : r * (M * (M-1)) = W - q*M := by linear_combination hEN2'
                      rw [hV]; linear_combination (S^2 - X) * this
                    have fin1 : ∀ q r S v : ℝ, 0 < q → q ≤ 1/2 → 0 ≤ S → S ≤ v → r*S^2 + (q-r)*S^2 - q^2*S^2 ≤ q*(1-q)*1*v^2/4 + v^2/2 + q*(1-q)*v^2 := by
                      intro q r S v hq0 hq hS0 hSv
                      have hq1 : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
                      have h3 : S^2 ≤ v^2 := pow_le_pow_left₀ hS0 hSv 2
                      have h4 : q * (1 - q) * S^2 ≤ q * (1-q) * v^2 := mul_le_mul_of_nonneg_left h3 hq1.le
                      have h5 := mul_nonneg hq1.le (sq_nonneg v)
                      have h6 := sq_nonneg v
                      linear_combination h4 + (1/4) * h5 + (1/2) * h6
                    have finalIneq : ∀ q r S X V W M v : ℝ, 0 < q → q ≤ 1/2 → 2 ≤ M → 0 ≤ S → 0 ≤ X → X ≤ v*S → X ≤ S^2 → S ≤ M*v → 0 ≤ V → V ≤ 1/4 → r*M^2 + (q-r)*M = W → V = W - (q*M)^2 → r * S^2 + (q - r) * X - q^2 * S^2 ≤ q*(1-q)*M*v^2/4 + v^2/2 + q*(1-q)*v^2 := by
                      intro q r S X V W M v hq0 hq hM2 hS0 hX0 hXS hXS2 hSm hV0 hV1 hEN2' hV
                      have hq1 : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
                      have key := keyId q r S X V W M hEN2' hV
                      have b1 : M*X - S^2 ≤ M^2*v^2/4 := by linear_combination (mul_le_mul_of_nonneg_left hXS (show 0 ≤ M by linarith)) + sq_nonneg (M*v/2 - S)
                      have b2 : V*(S^2 - X) ≤ M^2*v^2/4 := by
                        have hSMv : S^2 ≤ (M*v)^2 := pow_le_pow_left₀ hS0 hSm 2
                        linear_combination (mul_le_mul_of_nonneg_right hV1 (show 0 ≤ S^2 - X by linarith)) + (1/4) * hX0 + (1/4) * hSMv
                      have b3 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ q*(1-q)*M by positivity)
                      have hK : 0 < M * (M-1) := mul_pos (by linarith) (by linarith)
                      refine le_of_mul_le_mul_left ?_ hK
                      rw [key]
                      have c1 := mul_nonneg (mul_nonneg hq1.le (sq_nonneg v)) (show (0:ℝ) ≤ M*(3*M/4-1) from mul_nonneg (by linarith) (by linarith))
                      have c2 := mul_nonneg (sq_nonneg v) (show (0:ℝ) ≤ M*(M-2) from mul_nonneg (by linarith) (by linarith))
                      linear_combination b3 + b2 + c1 + (1/4) * c2
                    intro m hm v hv y hy
                    set N : (Fin m → Bool) → ℕ := fun x => (univ.filter fun i => x i = true).card with hN
                    set f := ⌊q * m⌋₊ with hf
                    set c := ⌈q * m⌉₊ with hc
                    set p : ℝ := (c : ℝ) - q * m with hp
                    have hqm0 : 0 ≤ q * m := by positivity
                    have hfle : (f:ℝ) ≤ q * m := Nat.floor_le hqm0
                    have hcge : q * m ≤ c := Nat.le_ceil _
                    have hcf : c ≤ f + 1 := Nat.ceil_le_floor_add_one _
                    have hcm : c ≤ m := Nat.ceil_le.mpr (by have : (0:ℝ) ≤ m := by positivity
                                                            nlinarith)
                    have hfc : f ≤ c := Nat.floor_le_ceil _
                    have hφ : ∀ x, fracLaw q m x = (if N x = f then p / (m.choose f : ℝ) else 0) + (if N x = c then (1 - p) / (m.choose c : ℝ) else 0) := by
                      intro x; rfl
                    have hcount : ∀ s, ((univ.filter fun x : Fin m → Bool => N x = s).card) = m.choose s := by
                      intro s
                      rw [show m.choose s = (powersetCard s (univ : Finset (Fin m))).card by simp]
                      refine Finset.card_nbij' (fun x => univ.filter fun j => x j = true) (fun T j => decide (j ∈ T)) ?_ ?_ ?_ ?_
                      · intro x hx; simp only [coe_filter, mem_univ, true_and] at hx; simpa [mem_powersetCard] using hx
                      · intro T hT; simp only [mem_coe, mem_powersetCard] at hT; simp [hN, hT.2]
                      · intro x _; funext j; simp
                      · intro T _; ext j; simp
                    have hCf : (m.choose f : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (le_trans hfc hcm)).ne'
                    have hCc : (m.choose c : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hcm).ne'
                    have hE : ∀ g : ℕ → ℝ, ∑ x, fracLaw q m x * g (N x) = p * g f + (1 - p) * g c := by
                      intro g
                      have : ∀ x, fracLaw q m x * g (N x) = (if N x = f then p / (m.choose f : ℝ) * g f else 0) + (if N x = c then (1 - p) / (m.choose c : ℝ) * g c else 0) := by
                        intro x; rw [hφ x, add_mul]
                        congr 1 <;> split_ifs with h <;> simp [h]
                      simp only [this, sum_add_distrib]
                      rw [← sum_filter, ← sum_filter, sum_const, sum_const, hcount, hcount, nsmul_eq_mul, nsmul_eq_mul]
                      field_simp
                    have hEN : p * f + (1 - p) * c = q * m ∧ 0 ≤ p * f^2 + (1-p) * c^2 - (q*m)^2 ∧ p * f^2 + (1-p) * c^2 - (q*m)^2 ≤ 1/4 := by
                      rcases (show c = f ∨ c = f + 1 by omega) with h | h
                      · have hcf' : (c:ℝ) = f := by exact_mod_cast h
                        have : q * m = c := by linarith
                        have hp0 : p = 0 := by rw [hp]; linarith
                        have e : p * f^2 + (1-p) * c^2 - (q*m)^2 = 0 := by rw [hp0, hcf', this, hcf']; ring
                        refine ⟨by rw [hp0, hcf', this, hcf']; ring, by rw [e], by rw [e]; norm_num⟩
                      · have hcf' : (c:ℝ) = f + 1 := by exact_mod_cast h
                        have hp1 : 0 ≤ p := by rw [hp]; linarith
                        have hp2 : p ≤ 1 := by rw [hp]; linarith
                        refine ⟨by rw [hp, hcf']; ring, ?_, ?_⟩
                        · have : p * f^2 + (1-p) * c^2 - (q*m)^2 = p * (1 - p) := by
                            have hqm : q * m = c - p := by rw [hp]; ring
                            rw [hqm, hcf']; ring
                          rw [this]; exact mul_nonneg hp1 (by linarith)
                        · have : p * f^2 + (1-p) * c^2 - (q*m)^2 = p * (1 - p) := by
                            have hqm : q * m = c - p := by rw [hp]; ring
                            rw [hqm, hcf']; ring
                          rw [this]; linear_combination sq_nonneg (p - 1/2)
                    set R : Fin m → Fin m → ℝ := fun i j => ∑ x : Fin m → Bool, fracLaw q m x * ((if x i then (1:ℝ) else 0) * (if x j then (1:ℝ) else 0)) with hR
                    have hNσ : ∀ (σ : Equiv.Perm (Fin m)) x, N (fun i => x (σ i)) = N x := by
                      intro σ x
                      simp only [hN]
                      exact Finset.card_nbij' (fun i => σ i) (fun i => σ.symm i) (fun a ha => by simpa using ha) (fun a ha => by simpa using ha) (fun a _ => by simp) (fun a _ => by simp)
                    have hperm : ∀ (σ : Equiv.Perm (Fin m)) i j, R (σ i) (σ j) = R i j := by
                      intro σ i j
                      let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
                        { toFun := fun x i => x (σ i), invFun := fun x i => x (σ.symm i),
                          left_inv := fun x => by funext i; simp, right_inv := fun x => by funext i; simp }
                      refine Fintype.sum_equiv e _ _ ?_
                      intro x
                      simp only [e, Equiv.coe_fn_mk]
                      rw [hφ, hφ, hNσ]
                    have hoff : ∀ i j i' j', i ≠ j → i' ≠ j' → R i j = R i' j' := by
                      intro i j i' j' hij hij'
                      set j1 := Equiv.swap i i' j with hj1
                      have hne : i' ≠ j1 := by
                        intro h
                        apply hij
                        have := congrArg (Equiv.swap i i') h
                        simp only [Equiv.swap_apply_right, hj1, Equiv.swap_apply_self] at this
                        exact this
                      have h1 : (Equiv.swap j1 j' * Equiv.swap i i') i = i' := by
                        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne hij']
                      have h2 : (Equiv.swap j1 j' * Equiv.swap i i') j = j' := by
                        rw [Equiv.Perm.mul_apply, ← hj1, Equiv.swap_apply_left]
                      rw [← hperm (Equiv.swap j1 j' * Equiv.swap i i') i j, h1, h2]
                    have hdiag : ∀ i i', R i i = R i' i' := by
                      intro i i'
                      rw [← hperm (Equiv.swap i i') i i, Equiv.swap_apply_left]
                    have hNsum : ∀ x : Fin m → Bool, (∑ i, (if x i then (1:ℝ) else 0)) = (N x : ℝ) := by
                      intro x; simp [hN, Finset.sum_boole]
                    have hRdiag_sum : ∑ i, R i i = ∑ x, fracLaw q m x * (N x : ℝ) := by
                      simp only [hR]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun x _ => ?_
                      rw [← Finset.mul_sum, ← hNsum x]
                      congr 1
                      refine Finset.sum_congr rfl fun i _ => ?_
                      split_ifs <;> simp
                    have hRsum : ∑ i, ∑ j, R i j = ∑ x, fracLaw q m x * (N x : ℝ)^2 := by
                      have : ∀ x : Fin m → Bool, fracLaw q m x * (N x:ℝ)^2 = ∑ i, ∑ j, fracLaw q m x * ((if x i then (1:ℝ) else 0) * (if x j then (1:ℝ) else 0)) := by
                        intro x; rw [← hNsum x, sq, Finset.sum_mul_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]
                      rw [Finset.sum_congr rfl (fun x _ => this x)]
                      simp only [hR]
                      symm
                      rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
                    have hsum1 : ∑ x : Fin m → Bool, fracLaw q m x = 1 := by
                      have := hE (fun _ => 1); simp only [mul_one] at this; rw [this]; ring
                    have hEN1 : ∑ x, fracLaw q m x * (N x : ℝ) = q * m := by
                      rw [hE (fun s => (s:ℝ))]; exact hEN.1
                    have hEN2 : ∑ x, fracLaw q m x * (N x : ℝ)^2 = p * f^2 + (1-p) * c^2 := by
                      exact hE (fun s => (s:ℝ)^2)
                    have hmpos : (0:ℝ) < m := by exact_mod_cast hm
                    have hRii : ∀ i, R i i = q := by
                      intro i
                      have h1 : ∑ i, R i i = m * R i i := by
                        rw [Finset.sum_congr rfl (fun i' _ => hdiag i' i)]; simp
                      rw [hRdiag_sum, hEN1] at h1
                      have h2 : (m:ℝ) * R i i = m * q := by linarith
                      exact mul_left_cancel₀ (ne_of_gt hmpos) h2
                    have hform : ∃ r : ℝ, ∀ i j, R i j = r + (q - r) * (if i = j then 1 else 0) := by
                      by_cases hm2 : 2 ≤ m
                      · refine ⟨R ⟨0, by omega⟩ ⟨1, by omega⟩, fun i j => ?_⟩
                        by_cases hij : i = j
                        · subst hij; simp [hRii]
                        · simp only [hij, if_false, mul_zero, add_zero]
                          exact hoff i j _ _ hij (by simp [Fin.ext_iff])
                      · refine ⟨q, fun i j => ?_⟩
                        have : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
                        subst this; simp [hRii]
                    have hEA : ∑ x : Fin m → Bool, fracLaw q m x * (∑ i, y i * (if x i then (1:ℝ) else 0)) = q * ∑ i, y i := by
                      have : ∀ i, R i i = ∑ x : Fin m → Bool, fracLaw q m x * (if x i then (1:ℝ) else 0) := by
                        intro i; simp only [hR]; refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
                      simp_rw [Finset.mul_sum]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      calc ∑ x : Fin m → Bool, fracLaw q m x * (y i * (if x i then (1:ℝ) else 0)) = y i * R i i := by
                            rw [this i, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
                        _ = q * y i := by rw [hRii]; ring
                    have hEA2 : ∑ x : Fin m → Bool, fracLaw q m x * (∑ i, y i * (if x i then (1:ℝ) else 0))^2 = ∑ i, ∑ j, y i * y j * R i j := by
                      have : ∀ x : Fin m → Bool, fracLaw q m x * (∑ i, y i * (if x i then (1:ℝ) else 0))^2 = ∑ i, ∑ j, y i * y j * (fracLaw q m x * ((if x i then (1:ℝ) else 0) * (if x j then (1:ℝ) else 0))) := by
                        intro x; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
                      rw [Finset.sum_congr rfl (fun x _ => this x)]
                      simp only [hR, Finset.mul_sum]
                      rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
                    obtain ⟨r, hr⟩ := hform
                    have hQ : ∑ i, ∑ j, y i * y j * R i j = r * (∑ i, y i)^2 + (q - r) * ∑ i, y i ^ 2 := by
                      have : ∀ i j, y i * y j * R i j = r * (y i * y j) + (if i = j then (q-r) * y i ^2 else 0) := by
                        intro i j; rw [hr]; split_ifs with h
                        · subst h; ring
                        · ring
                      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
                      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
                      simp only [Finset.mul_sum]
                    have hEN2' : r * m^2 + (q - r) * m = p * f^2 + (1-p) * c^2 := by
                      rw [← hEN2, ← hRsum]
                      simp only [hr, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                      ring
                    have hXS : ∑ i, y i ^ 2 ≤ v * ∑ i, y i := by
                      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hy i).2 (hy i).1
                    have hSm : ∑ i, y i ≤ m * v := by
                      calc ∑ i, y i ≤ ∑ _i : Fin m, v := Finset.sum_le_sum fun i _ => (hy i).2
                        _ = m * v := by simp
                    have hS0 : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => (hy i).1
                    have hX0 : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
                    have hXS2 : ∑ i, y i ^ 2 ≤ (∑ i, y i)^2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => (hy i).1
                    refine ⟨hsum1, hEA, ?_⟩
                    rw [hEA2, hQ]
                    obtain ⟨hE1, hV0, hV1⟩ := hEN
                    rcases (show m = 1 ∨ 2 ≤ m by omega) with h1 | h2
                    · have hX1 : ∑ i, y i ^ 2 = (∑ i, y i)^2 := by clear_value N f c p R; subst h1; simp
                      have hmr : (m:ℝ) = 1 := by exact_mod_cast h1
                      rw [hX1, hmr]
                      rw [hmr] at hSm
                      exact fin1 q r (∑ i, y i) v hq0 hq hS0 (by linarith)
                    · have hM2 : (2:ℝ) ≤ m := by exact_mod_cast h2
                      exact finalIneq q r (∑ i, y i) (∑ i, y i ^ 2) _ _ m v hq0 hq hM2 hS0 hX0 hXS hXS2 hSm hV0 hV1 hEN2' rfl
                have hq1 : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
                have hw' : ∀ i, w i = v (c.index i) := fun i => by
                  rw [← hw (c.index i) (c.invEmbedding i), c.embedding_comp_inv]
                have hwpos : ∀ i, 0 < w i := fun i => by rw [hw']; exact hvpos _
                have hwge : ∀ i, v ⟨c.length - 1, Nat.sub_lt hK Nat.one_pos⟩ ≤ w i := fun i => by
                  rw [hw']; exact hv.antitone (show c.index i ≤ ⟨c.length - 1, Nat.sub_lt hK Nat.one_pos⟩ from
                    Nat.le_sub_one_of_lt (c.index i).isLt)
                have hLB : ∀ S : Matrix (Fin n) (Fin n) ℝ, IsCorrMatrix S → ∑ i, w i ^ 2 / 4 ≤ worstCase S w := by
                  intro S hS
                  have hbox : CorrClusterExp.IBR.box w = Set.univ.pi (fun i => Set.Icc 0 (w i)) := by
                    ext y; simp only [CorrClusterExp.IBR.box, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
                  have hbdd : BddAbove ((fun y => y ⬝ᵥ (S *ᵥ y)) '' CorrClusterExp.IBR.box w) := by
                    rw [hbox]
                    exact (isCompact_univ_pi fun i => isCompact_Icc).bddAbove_image (Continuous.continuousOn (by fun_prop))
                  have para : ∀ y u : Fin n → ℝ, (y + u) ⬝ᵥ (S *ᵥ (y + u)) + (y - u) ⬝ᵥ (S *ᵥ (y - u)) =
                      2 * (y ⬝ᵥ (S *ᵥ y)) + 2 * (u ⬝ᵥ (S *ᵥ u)) := by
                    intro y u
                    simp only [mulVec_add, mulVec_sub, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct]
                    ring
                  have single : ∀ a : Fin n, (Pi.single a (w a / 2) : Fin n → ℝ) ⬝ᵥ (S *ᵥ Pi.single a (w a / 2)) = w a ^ 2 / 4 := by
                    intro a
                    rw [mulVec_single, single_dotProduct]; simp [hS.2 a]; ring
                  have key : ∀ T : Finset (Fin n), ∃ y ∈ CorrClusterExp.IBR.box w, (∀ i ∉ T, y i = w i / 2) ∧
                      ∑ i ∈ T, w i ^ 2 / 4 ≤ y ⬝ᵥ (S *ᵥ y) := by
                    intro T
                    induction T using Finset.induction_on with
                    | empty =>
                      refine ⟨fun i => w i / 2, fun i => ⟨by linarith [hwpos i], by linarith [hwpos i]⟩, fun i _ => rfl, ?_⟩
                      have := hS.1.dotProduct_mulVec_nonneg (fun i => w i / 2)
                      simpa using this
                    | insert a T ha ih =>
                      obtain ⟨y, hy, hyT, hF⟩ := ih
                      have hya : y a = w a / 2 := hyT a ha
                      set u : Fin n → ℝ := Pi.single a (w a / 2) with hu
                      have hp := para y u
                      rw [single a] at hp
                      have hmem : ∀ s : ℝ, s = 1 ∨ s = -1 → (y + s • u) ∈ CorrClusterExp.IBR.box w ∧ ∀ i ∉ insert a T, (y + s • u) i = w i / 2 := by
                        intro s hs
                        constructor
                        · intro i
                          by_cases hia : i = a
                          · subst hia; simp only [Pi.add_apply, Pi.smul_apply, hu, Pi.single_eq_same, smul_eq_mul, hya]
                            have := hwpos i
                            rcases hs with rfl | rfl <;> constructor <;> linarith
                          · simp only [Pi.add_apply, Pi.smul_apply, hu, Pi.single_eq_of_ne hia, smul_zero, add_zero]; exact hy i
                        · intro i hi
                          have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self _ _)
                          simp only [Pi.add_apply, Pi.smul_apply, hu, Pi.single_eq_of_ne hia, smul_zero, add_zero]
                          exact hyT i (fun h => hi (Finset.mem_insert_of_mem h))
                      rw [Finset.sum_insert ha]
                      by_cases hc : y ⬝ᵥ (S *ᵥ y) + w a ^ 2 / 4 ≤ (y + u) ⬝ᵥ (S *ᵥ (y + u))
                      · obtain ⟨h1, h2⟩ := hmem 1 (Or.inl rfl)
                        rw [one_smul] at h1 h2
                        exact ⟨y + u, h1, h2, by linarith⟩
                      · obtain ⟨h1, h2⟩ := hmem (-1) (Or.inr rfl)
                        rw [neg_one_smul, ← sub_eq_add_neg] at h1 h2
                        exact ⟨y - u, h1, h2, by linarith⟩
                  obtain ⟨y, hy, -, hF⟩ := key univ
                  exact hF.trans (le_csSup hbdd ⟨y, hy, rfl⟩)
                have hVLBlow : ∑ i, w i ^ 2 / 4 ≤ VLB w :=
                  le_csInf ⟨_, 1, ⟨PosSemidef.one, fun i => by simp⟩, rfl⟩ (by rintro _ ⟨S, hS, rfl⟩; exact hLB S hS)
                have hVLB3 : v ⟨c.length - 1, Nat.sub_lt hK Nat.one_pos⟩ ^ 2 / 4 * n ≤ VLB w := by
                  refine le_trans ?_ hVLBlow
                  calc v ⟨c.length - 1, Nat.sub_lt hK Nat.one_pos⟩ ^ 2 / 4 * n
                      = ∑ _i : Fin n, v ⟨c.length - 1, Nat.sub_lt hK Nat.one_pos⟩ ^ 2 / 4 := by simp [mul_comm]
                    _ ≤ ∑ i, w i ^ 2 / 4 := Finset.sum_le_sum fun i _ => by
                        have h1 := hwge i
                        have h0 := hvpos ⟨c.length - 1, Nat.sub_lt hK Nat.one_pos⟩
                        have : v ⟨c.length - 1, Nat.sub_lt hK Nat.one_pos⟩ ^ 2 ≤ w i ^ 2 :=
                          pow_le_pow_left₀ h0.le h1 2
                        linarith
                have hwsum : ∑ i, w i ^ 2 / 4 = ∑ k : Fin c.length, (c.blocksFun k : ℝ) * v k ^ 2 / 4 := by
                  rw [← Fintype.sum_equiv c.blocksFinEquiv (fun p => w (c.blocksFinEquiv p) ^ 2 / 4) _ (fun _ => rfl),
                    Fintype.sum_sigma]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  have : ∀ j, w (c.blocksFinEquiv ⟨k, j⟩) = v k := fun j => hw k j
                  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  ring
                have hVIBR : VIBR q w c ≤ ∑ k : Fin c.length,
                    ((c.blocksFun k : ℝ) * v k ^ 2 / 4 + v k ^ 2 * (1 / (2 * q * (1 - q)) + 1)) := by
                  have hfact : ∀ F : ∀ j : Fin c.length, (Fin (c.blocksFun j) → Bool) → ℝ,
                      ∑ z : Fin n → Bool, ∏ j, F j (fun i => z (c.embedding j i)) = ∏ j, ∑ x, F j x := by
                    intro F
                    let e : (Fin n → Bool) ≃ (∀ j : Fin c.length, Fin (c.blocksFun j) → Bool) :=
                      (c.blocksFinEquiv.arrowCongr (Equiv.refl Bool)).symm.trans (Equiv.piCurry fun _ _ => Bool)
                    rw [Finset.prod_univ_sum (fun _ => univ) F, Fintype.piFinset_univ]
                    exact Fintype.sum_equiv e _ _ (fun z => rfl)
                  have hE1 : ∀ G : ∀ j : Fin c.length, (Fin (c.blocksFun j) → Bool) → ℝ,
                      ∑ z : Fin n → Bool, ibrLaw q c z * ∏ j, G j (fun i => z (c.embedding j i)) =
                        ∏ j, ∑ x, fracLaw q (c.blocksFun j) x * G j x := by
                    intro G
                    rw [← hfact]
                    refine Finset.sum_congr rfl fun z _ => ?_
                    rw [ibrLaw, ← Finset.prod_mul_distrib]
                  have hbound : (∑ k : Fin c.length,
                      ((c.blocksFun k : ℝ) * v k ^ 2 / 4 + v k ^ 2 * (1 / (2 * q * (1 - q)) + 1))) = 
                      (∑ k : Fin c.length, (q*(1-q)*(c.blocksFun k : ℝ)*(v k)^2/4 + (v k)^2/2 + q*(1-q)*(v k)^2)) / (q * (1 - q)) := by
                    rw [Finset.sum_div]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    have h1q : (1 - q) ≠ 0 := by linarith
                    field_simp
                    ring
                  rw [hbound]
                  refine Real.sSup_le ?_ (div_nonneg (Finset.sum_nonneg fun k _ => by have := hvpos k; positivity) hq1.le)
                  rintro _ ⟨y, hy, rfl⟩
                  rw [le_div_iff₀ hq1]
                  set S : ∀ j : Fin c.length, (Fin (c.blocksFun j) → Bool) → ℝ :=
                    fun j x => ∑ i, y (c.embedding j i) * (if x i then (1:ℝ) else 0) with hS
                  set T : Fin c.length → ℝ := fun j => ∑ i, y (c.embedding j i) with hT
                  have hyb : ∀ j i, 0 ≤ y (c.embedding j i) ∧ y (c.embedding j i) ≤ v j := fun j i =>
                    ⟨(hy _).1, (hy _).2.trans (hw j i).le⟩
                  have hmass : ∀ j, ∑ x, fracLaw q (c.blocksFun j) x = 1 := fun j =>
                    (hblock _ (c.one_le_blocksFun j) (v j) (hvpos j) _ (hyb j)).1
                  have hmean : ∀ j, ∑ x, fracLaw q (c.blocksFun j) x * S j x = q * T j := fun j =>
                    (hblock _ (c.one_le_blocksFun j) (v j) (hvpos j) _ (hyb j)).2.1
                  have hvar : ∀ j, ∑ x, fracLaw q (c.blocksFun j) x * S j x ^ 2 - q ^ 2 * T j ^ 2 ≤
                      q*(1-q)*(c.blocksFun j : ℝ)*(v j)^2/4 + (v j)^2/2 + q*(1-q)*(v j)^2 := fun j =>
                    (hblock _ (c.one_le_blocksFun j) (v j) (hvpos j) _ (hyb j)).2.2
                  have hcross : ∀ k l, k ≠ l → ∑ z : Fin n → Bool, ibrLaw q c z *
                      (S k (fun i => z (c.embedding k i)) * S l (fun i => z (c.embedding l i))) = q * T k * (q * T l) := by
                    intro k l hkl
                    have := hE1 (fun j x => (if j = k then S j x else 1) * (if j = l then S j x else 1))
                    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true] at this
                    rw [this]
                    have h2 : ∀ j, ∑ x, fracLaw q (c.blocksFun j) x * ((if j = k then S j x else 1) * (if j = l then S j x else 1))
                        = (if j = k then q * T j else 1) * (if j = l then q * T j else 1) := by
                      intro j
                      by_cases hk : j = k
                      · subst hk
                        simp only [hkl, if_true, if_false, mul_one]
                        exact hmean j
                      · by_cases hl : j = l
                        · subst hl
                          simp only [hk, if_true, if_false, one_mul]
                          exact hmean j
                        · simp only [hk, hl, if_false, mul_one]; exact hmass j
                    simp only [h2, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
                  have hdiag : ∀ k, ∑ z : Fin n → Bool, ibrLaw q c z *
                      S k (fun i => z (c.embedding k i)) ^ 2 =
                        ∑ x, fracLaw q (c.blocksFun k) x * S k x ^ 2 := by
                    intro k
                    have := hE1 (fun j x => if j = k then S j x ^ 2 else 1)
                    simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true] at this
                    rw [this]
                    have h2 : ∀ j, ∑ x, fracLaw q (c.blocksFun j) x * (if j = k then S j x ^ 2 else 1)
                        = if j = k then ∑ x, fracLaw q (c.blocksFun k) x * S k x ^ 2 else 1 := by
                      intro j
                      by_cases hk : j = k
                      · subst hk; simp
                      · simp only [hk, if_false, mul_one]; exact hmass j
                    simp only [h2, Finset.prod_ite_eq', Finset.mem_univ, if_true]
                  have hquad : y ⬝ᵥ (corr q (ibrLaw q c) *ᵥ y) * (q * (1 - q)) =
                      ∑ z : Fin n → Bool, ibrLaw q c z * (∑ i, y i * (if z i then (1:ℝ) else 0)) ^ 2 - q ^ 2 * (∑ i, y i) ^ 2 := by
                    have hc : ∀ i l, corr q (ibrLaw q c) i l * (q * (1 - q)) =
                        ∑ z : Fin n → Bool, ibrLaw q c z * ((if z i then (1:ℝ) else 0) * (if z l then (1:ℝ) else 0)) - q ^ 2 := by
                      intro i l
                      rw [corr, div_mul_cancel₀ _ hq1.ne']
                      congr 1
                      refine Finset.sum_congr rfl fun z _ => ?_
                      by_cases h1 : z i = true <;> by_cases h2 : z l = true <;> simp [h1, h2]
                    have lhs : y ⬝ᵥ (corr q (ibrLaw q c) *ᵥ y) * (q * (1 - q)) =
                        ∑ i, ∑ l, y i * y l * (corr q (ibrLaw q c) i l * (q * (1 - q))) := by
                      simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
                      ring
                    rw [lhs]
                    simp_rw [hc]
                    simp only [mul_sub, Finset.sum_sub_distrib]
                    congr 1
                    · have : ∀ z : Fin n → Bool, ibrLaw q c z * (∑ i, y i * (if z i then (1:ℝ) else 0)) ^ 2 =
                          ∑ i, ∑ l, y i * y l * (ibrLaw q c z * ((if z i then (1:ℝ) else 0) * (if z l then (1:ℝ) else 0))) := by
                        intro z; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun i _ => ?_
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring
                      simp only [this, Finset.mul_sum]
                      symm
                      rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
                    · rw [sq (∑ i, y i), Finset.sum_mul_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring
                  have hsplit : ∀ g : Fin n → ℝ, ∑ i, g i = ∑ k : Fin c.length, ∑ i : Fin (c.blocksFun k), g (c.embedding k i) := by
                    intro g
                    rw [← Fintype.sum_equiv c.blocksFinEquiv (fun p => g (c.blocksFinEquiv p)) _ (fun _ => rfl),
                      Fintype.sum_sigma]
                    rfl
                  have hST : ∀ z : Fin n → Bool, ∑ i, y i * (if z i then (1:ℝ) else 0) = ∑ k, S k (fun i => z (c.embedding k i)) :=
                    fun z => hsplit _
                  have hTT : ∑ i, y i = ∑ k, T k := hsplit _
                  have hQ : ∑ z : Fin n → Bool, ibrLaw q c z * (∑ i, y i * (if z i then (1:ℝ) else 0)) ^ 2 =
                      ∑ k, ∑ l, (q * T k * (q * T l) + if k = l then
                        (∑ x, fracLaw q (c.blocksFun k) x * S k x ^ 2 - q * T k * (q * T k)) else 0) := by
                    have hexp : ∀ z : Fin n → Bool, ibrLaw q c z * (∑ k, S k (fun i => z (c.embedding k i))) ^ 2 =
                        ∑ k, ∑ l, ibrLaw q c z * (S k (fun i => z (c.embedding k i)) * S l (fun i => z (c.embedding l i))) := by
                      intro z; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
                      exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
                    simp only [hST, hexp]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun l _ => ?_
                    by_cases hkl : k = l
                    · subst hkl
                      have := hdiag k
                      simp only [sq] at this ⊢
                      rw [this]
                      split_ifs with h
                      · ring
                      · exact absurd trivial h
                    · rw [hcross k l hkl, if_neg hkl, add_zero]
                  rw [hquad, hQ, hTT]
                  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
                  have e2 : ∑ k, ∑ l, q * T k * (q * T l) = q ^ 2 * (∑ k, T k) ^ 2 := by
                    rw [sq (∑ k, T k : ℝ), Finset.sum_mul_sum]
                    simp only [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
                  rw [e2]
                  have hfin : ∑ k, (∑ x, fracLaw q (c.blocksFun k) x * S k x ^ 2 - q * T k * (q * T k)) ≤
                      ∑ k, (q*(1-q)*(c.blocksFun k : ℝ)*(v k)^2/4 + (v k)^2/2 + q*(1-q)*(v k)^2) :=
                    Finset.sum_le_sum fun k _ => by have := hvar k; linarith
                  simp only [Finset.sum_add_distrib] at hfin
                  linarith
                have hwle : ∀ i, w i ≤ v ⟨0, hK⟩ := fun i => by
                  rw [hw']; exact hv.antitone (show (⟨0, hK⟩ : Fin c.length) ≤ c.index i from Nat.zero_le _)
                have hwpos : ∀ i, 0 < w i := fun i => by rw [hw']; exact hvpos _
                have hnn : ∀ S : Matrix (Fin n) (Fin n) ℝ, IsCorrMatrix S → 0 ≤ worstCase S w := fun S hS =>
                  Real.sSup_nonneg (by
                    rintro _ ⟨y, -, rfl⟩
                    have := hS.1.dotProduct_mulVec_nonneg y
                    simpa using this)
                have hVLB4 : VLB w ≤ v ⟨0, hK⟩ ^ 2 * n := by
                  calc VLB w ≤ worstCase 1 w := csInf_le ⟨0, by rintro _ ⟨S, hS, rfl⟩; exact hnn S hS⟩
                          ⟨1, ⟨PosSemidef.one, fun i => by simp⟩, rfl⟩
                    _ ≤ v ⟨0, hK⟩ ^ 2 * n := by
                      refine Real.sSup_le ?_ (by have := hvpos ⟨0, hK⟩; positivity)
                      rintro _ ⟨y, hy, rfl⟩
                      simp only [one_mulVec, dotProduct]
                      calc ∑ i, y i * y i ≤ ∑ _i : Fin n, v ⟨0, hK⟩ ^ 2 := Finset.sum_le_sum fun i _ => by
                            have h1 := (hy i).1; have h2 := (hy i).2; have h3 := hwle i
                            have h4 : y i ≤ v ⟨0, hK⟩ := h2.trans h3
                            rw [sq]; exact mul_le_mul h4 h4 h1 (h1.trans h4)
                        _ = v ⟨0, hK⟩ ^ 2 * n := by simp [mul_comm]
                have hcore : VIBR q w c - VLB w ≤ ∑ k : Fin c.length, v k ^ 2 * (1 / (2 * q * (1 - q)) + 1) := by
                  rw [Finset.sum_add_distrib, ← hwsum] at hVIBR
                  linarith
                have hbpos : ∀ k, (0:ℝ) < c.blocksFun k := fun k => by exact_mod_cast c.one_le_blocksFun k
                refine ⟨le_trans hcore ?_, ⟨?_, hVLB3, hVLB4⟩, ?_⟩
                · rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun k _ => ?_
                  have hmin : 0 ≤ min (c.blocksFun k : ℝ) (v ⟨0, hK⟩ ^ 2 * n / (v k ^ 2 * c.blocksFun k)) :=
                    le_min (hbpos k).le (by have := hvpos k; positivity)
                  have e : 1 / (2 * q * (1 - q)) = (1/4) * (2 / (q * (1 - q))) := by field_simp; ring
                  rw [e]
                  linear_combination (1/4) * mul_nonneg (sq_nonneg (v k)) hmin
                · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
                  set M := min (c.blocksFun k : ℝ) (v ⟨0, hK⟩ ^ 2 * n / (v k ^ 2 * c.blocksFun k))
                  have hvk := hvpos k
                  have hv0 := hvpos ⟨0, hK⟩
                  have hM0 : 0 ≤ M := le_min (hbpos k).le (by positivity)
                  have hM1 : M ≤ c.blocksFun k := min_le_left _ _
                  have hM2 : M ≤ v ⟨0, hK⟩ ^ 2 * n / (v k ^ 2 * c.blocksFun k) := min_le_right _ _
                  have hMM : M * M ≤ (c.blocksFun k) * (v ⟨0, hK⟩ ^ 2 * n / (v k ^ 2 * c.blocksFun k)) :=
                    mul_le_mul hM1 hM2 hM0 (hbpos k).le
                  have hprod : (c.blocksFun k : ℝ) * (v ⟨0, hK⟩ ^ 2 * n / (v k ^ 2 * c.blocksFun k)) = v ⟨0, hK⟩ ^ 2 * n / v k ^ 2 := by
                    have := (hbpos k).ne'; field_simp
                  have hsq : (v k ^ 2 * M) ^ 2 ≤ (v ⟨0, hK⟩ * v k * Real.sqrt n) ^ 2 := by
                    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
                    have : (v k ^ 2) ^ 2 * (M * M) ≤ (v k ^ 2) ^ 2 * (v ⟨0, hK⟩ ^ 2 * n / v k ^ 2) :=
                      mul_le_mul_of_nonneg_left (hprod ▸ hMM) (by positivity)
                    have e2 : (v k ^ 2) ^ 2 * (v ⟨0, hK⟩ ^ 2 * n / v k ^ 2) = (v ⟨0, hK⟩ ^ 2 * v k ^ 2) * n := by
                      field_simp
                    linear_combination this + e2
                  have h1 : v k ^ 2 * M ≤ v ⟨0, hK⟩ * v k * Real.sqrt n :=
                    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
                  linarith
                · intro α hα _
                  refine le_trans hcore (Finset.sum_le_sum fun k _ => ?_)
                  have : 0 ≤ v ⟨0, hK⟩ ^ 2 / (4 * α k) := by have := (hα k).1; positivity
                  linarith
