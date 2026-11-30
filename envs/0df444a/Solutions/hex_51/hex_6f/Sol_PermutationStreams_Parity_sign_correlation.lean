-- Prove2me | solution 1 for PermutationStreams.Parity.sign_correlation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:24:27.142545+00:00
-- url     : https://prove2.me/submissions/9738acdb-3821-42b8-a7d1-3f9aa59af763

import Definitions.hex_43.hex_38.Def_PermutationStreams_Parity_SignProblem

open Finset ComplexConjugate

namespace PSLC

abbrev V (m : ℕ) := Fin m → Fin 3
abbrev P (m : ℕ) := V m × V m
abbrev Q := Fin 3 × Fin 3

def kpow (k : Q → Q → ℂ) (m : ℕ) (p q : P m) : ℂ := ∏ i, k (p.1 i, p.2 i) (q.1 i, q.2 i)

def sesq (k : Q → Q → ℂ) (m : ℕ) (Ψ Φ : P m → ℂ) : ℂ :=
  ∑ p, ∑ q, kpow k m p q * (conj (Ψ p) * Φ q)

def cons2 {m : ℕ} (ab : Q) (p : P m) : P (m + 1) := (Fin.cons ab.1 p.1, Fin.cons ab.2 p.2)

def slice {m : ℕ} (Ψ : P (m + 1) → ℂ) (ab : Q) : P m → ℂ := fun p => Ψ (cons2 ab p)

lemma sumV_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (f : V (m + 1) → M) :
    ∑ v, f v = ∑ a, ∑ v : V m, f (Fin.cons a v) := by
  rw [← (Fin.consEquiv (fun _ => Fin 3)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sumP_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (f : P (m + 1) → M) :
    ∑ p, f p = ∑ ab : Q, ∑ p : P m, f (cons2 ab p) := by
  rw [Fintype.sum_prod_type, sumV_succ]
  simp_rw [sumV_succ]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, cons2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

lemma kpow_cons (k : Q → Q → ℂ) {m : ℕ} (ab cd : Q) (p q : P m) :
    kpow k (m + 1) (cons2 ab p) (cons2 cd q) = k ab cd * kpow k m p q := by
  simp [kpow, cons2, Fin.prod_univ_succ]

lemma kpow_zero (k : Q → Q → ℂ) (p q : P 0) : kpow k 0 p q = 1 := by
  simp [kpow]

lemma sesq_succ (k : Q → Q → ℂ) {m : ℕ} (Ψ Φ : P (m + 1) → ℂ) :
    sesq k (m + 1) Ψ Φ = ∑ ab, ∑ cd, k ab cd * sesq k m (slice Ψ ab) (slice Φ cd) := by
  unfold sesq
  rw [sumP_succ]
  refine Finset.sum_congr rfl fun ab _ => ?_
  simp_rw [sumP_succ (fun q => kpow k (m + 1) _ q * _), kpow_cons, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun cd _ => ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [slice]; ring

lemma sum_swap4 {M : Type*} [AddCommMonoid M] {α β ι κ : Type*} (A : Finset α) (B : Finset β)
    (s : Finset ι) (t : Finset κ) (F : α → β → ι → κ → M) :
    ∑ x ∈ A, ∑ y ∈ B, ∑ j ∈ t, ∑ i ∈ s, F x y i j = ∑ i ∈ s, ∑ j ∈ t, ∑ x ∈ A, ∑ y ∈ B, F x y i j := by
  calc _ = ∑ x ∈ A, ∑ y ∈ B, ∑ i ∈ s, ∑ j ∈ t, F x y i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x ∈ A, ∑ i ∈ s, ∑ y ∈ B, ∑ j ∈ t, F x y i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ s, ∑ x ∈ A, ∑ y ∈ B, ∑ j ∈ t, F x y i j := Finset.sum_comm
    _ = ∑ i ∈ s, ∑ x ∈ A, ∑ j ∈ t, ∑ y ∈ B, F x y i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- sesquilinearity over finite sums -/
lemma sesq_sum (k : Q → Q → ℂ) (m : ℕ) {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (c : ι → ℂ) (Ψ : ι → P m → ℂ) (d : κ → ℂ) (Φ : κ → P m → ℂ) :
    sesq k m (fun p => ∑ i ∈ s, c i * Ψ i p) (fun p => ∑ j ∈ t, d j * Φ j p) =
      ∑ i ∈ s, ∑ j ∈ t, conj (c i) * d j * sesq k m (Ψ i) (Φ j) := by
  unfold sesq
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_swap4]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

lemma sesq_add_left (k : Q → Q → ℂ) (m : ℕ) (u v w : P m → ℂ) :
    sesq k m (u + v) w = sesq k m u w + sesq k m v w := by
  unfold sesq; simp only [Pi.add_apply, map_add, add_mul, mul_add, Finset.sum_add_distrib]

lemma sesq_add_right (k : Q → Q → ℂ) (m : ℕ) (u v w : P m → ℂ) :
    sesq k m w (u + v) = sesq k m w u + sesq k m w v := by
  unfold sesq; simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

lemma sesq_sub_left (k : Q → Q → ℂ) (m : ℕ) (u v w : P m → ℂ) :
    sesq k m (u - v) w = sesq k m u w - sesq k m v w := by
  unfold sesq; simp only [Pi.sub_apply, map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]

lemma sesq_sub_right (k : Q → Q → ℂ) (m : ℕ) (u v w : P m → ℂ) :
    sesq k m w (u - v) = sesq k m w u - sesq k m w v := by
  unfold sesq; simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]

lemma sum_swapQ {M : Type*} [AddCommMonoid M] (f : Q → M) : ∑ ab : Q, f ab.swap = ∑ ab, f ab :=
  (Equiv.prodComm (Fin 3) (Fin 3)).sum_comp f

/-- the comparison kernel `(6 I - 4 S)/5` -/
def kYi (ab cd : Q) : ℤ := (if ab = cd then 6 else 0) - (if cd = ab.swap then 4 else 0)

noncomputable def kY (ab cd : Q) : ℂ := (kYi ab cd : ℂ) / 5

lemma kY_eq (ab cd : Q) :
    kY ab cd = (if ab = cd then 6 / 5 else 0) - (if cd = ab.swap then 4 / 5 else 0) := by
  unfold kY kYi; split_ifs <;> push_cast <;> norm_num

lemma sum_kY (S : Q → Q → ℂ) :
    ∑ ab, ∑ cd, kY ab cd * S ab cd = 6 / 5 * ∑ ab, S ab ab - 4 / 5 * ∑ ab, S ab ab.swap := by
  simp [kY_eq, sub_mul, ite_mul, Finset.sum_sub_distrib, Finset.mul_sum]

instance uniqueP0 : Unique (P 0) :=
  ⟨⟨(Fin.elim0, Fin.elim0)⟩, fun p => Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)⟩

lemma sesq_zero (k : Q → Q → ℂ) (Ψ Φ : P 0 → ℂ) (p : P 0) :
    sesq k 0 Ψ Φ = conj (Ψ p) * Φ p := by
  simp only [sesq, kpow_zero, one_mul]
  rw [Fintype.sum_subsingleton _ p, Fintype.sum_subsingleton _ p]

lemma sesq_zero_re (k : Q → Q → ℂ) (Ψ : P 0 → ℂ) (p : P 0) :
    (sesq k 0 Ψ Ψ).re = Complex.normSq (Ψ p) := by
  rw [sesq_zero k Ψ Ψ p, Complex.normSq_apply]; simp

lemma kY_psd (m : ℕ) (Ψ : P m → ℂ) : 0 ≤ (sesq kY m Ψ Ψ).re := by
  induction m with
  | zero => rw [sesq_zero_re _ _ default]; exact Complex.normSq_nonneg _
  | succ m ih =>
    have key : sesq kY (m + 1) Ψ Ψ =
        1 / 2 * ∑ ab : Q, sesq kY m (slice Ψ ab - slice Ψ ab.swap) (slice Ψ ab - slice Ψ ab.swap)
        + 1 / 10 * ∑ ab : Q, sesq kY m (slice Ψ ab + slice Ψ ab.swap)
            (slice Ψ ab + slice Ψ ab.swap) := by
      rw [sesq_succ, sum_kY]
      simp only [sesq_add_left, sesq_add_right, sesq_sub_left, sesq_sub_right,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 := sum_swapQ (fun ab => sesq kY m (slice Ψ ab) (slice Ψ ab))
      have h2 := sum_swapQ (fun ab => sesq kY m (slice Ψ ab) (slice Ψ ab.swap))
      simp only [Prod.swap_swap] at h1 h2
      rw [h1, h2]
      ring
    rw [key]
    simp only [Complex.add_re, Complex.re_sum, Complex.mul_re]
    have : ∀ x : ℂ, (1 / 2 : ℂ).re = 1 / 2 ∧ (1/2 : ℂ).im = 0 ∧ (1/10 : ℂ).re = 1/10 ∧
        (1/10 : ℂ).im = 0 := by intro; norm_num
    simp only [(this 0).1, (this 0).2.1, (this 0).2.2.1, (this 0).2.2.2, zero_mul, sub_zero,
      Complex.im_sum]
    apply add_nonneg
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun ab _ => ih _)
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun ab _ => ih _)

/-- Levi-Civita symbol on `Fin 3`. -/
def lc (a b c : Fin 3) : ℤ := if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if b - a = 1 then 1 else -1) else 0

lemma lc_contract (a b c d : Fin 3) :
    ∑ x, lc x a b * lc x c d =
      (if (a, b) = (c, d) then 1 else 0) - (if (c, d) = (b, a) then 1 else 0) := by
  revert a b c d; decide

def lcm {m : ℕ} (x : V m) (p : P m) : ℂ := ∏ i, (lc (x i) (p.1 i) (p.2 i) : ℂ)

def Bm {m : ℕ} (Ψ : P m → ℂ) (x : V m) : ℂ := ∑ p, lcm x p * Ψ p

lemma lcm_cons {m : ℕ} (x0 : Fin 3) (x : V m) (ab : Q) (p : P m) :
    lcm (Fin.cons x0 x : V (m + 1)) (cons2 ab p) = (lc x0 ab.1 ab.2 : ℂ) * lcm x p := by
  simp [lcm, cons2, Fin.prod_univ_succ]

lemma Bm_cons {m : ℕ} (Ψ : P (m + 1) → ℂ) (x0 : Fin 3) (x : V m) :
    Bm Ψ (Fin.cons x0 x) = Bm (fun p => ∑ ab, (lc x0 ab.1 ab.2 : ℂ) * slice Ψ ab p) x := by
  unfold Bm
  rw [sumP_succ]
  simp only [lcm_cons, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun ab _ => ?_
  simp [slice]; ring

lemma Bm_zero (Ψ : P 0 → ℂ) (x : V 0) (p : P 0) : Bm Ψ x = Ψ p := by
  simp only [Bm, lcm, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  exact Fintype.sum_subsingleton _ p

lemma sum_kE (S : Q → Q → ℂ) :
    ∑ ab : Q, ∑ cd : Q, ((∑ x, lc x ab.1 ab.2 * lc x cd.1 cd.2 : ℤ) : ℂ) * S ab cd =
      ∑ ab, S ab ab - ∑ ab, S ab ab.swap := by
  simp only [lc_contract, Prod.mk.eta]
  simp [sub_mul, ite_mul, Finset.sum_sub_distrib, Prod.swap]

lemma Bm_le (m : ℕ) (Ψ : P m → ℂ) : ∑ x, Complex.normSq (Bm Ψ x) ≤ (sesq kY m Ψ Ψ).re := by
  induction m with
  | zero =>
    rw [sesq_zero_re _ _ default, Fintype.sum_subsingleton _ default, Bm_zero _ _ default]
  | succ m ih =>
    rw [sumV_succ]
    simp_rw [Bm_cons]
    set Φ : Fin 3 → P m → ℂ := fun x0 p => ∑ ab, (lc x0 ab.1 ab.2 : ℂ) * slice Ψ ab p with hΦ
    have h1 : ∀ x0, ∑ x : V m, Complex.normSq (Bm (Φ x0) x) ≤ (sesq kY m (Φ x0) (Φ x0)).re :=
      fun x0 => ih _
    refine (Finset.sum_le_sum fun x0 _ => h1 x0).trans ?_
    have key : sesq kY (m + 1) Ψ Ψ - ∑ x0, sesq kY m (Φ x0) (Φ x0) =
        1 / 10 * ∑ ab : Q, sesq kY m (slice Ψ ab + slice Ψ ab.swap)
            (slice Ψ ab + slice Ψ ab.swap) := by
      have hs : ∀ x0, sesq kY m (Φ x0) (Φ x0) = ∑ ab : Q, ∑ cd : Q,
          ((lc x0 ab.1 ab.2 * lc x0 cd.1 cd.2 : ℤ) : ℂ) *
            sesq kY m (slice Ψ ab) (slice Ψ cd) := by
        intro x0
        rw [hΦ, sesq_sum]
        refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun cd _ => ?_
        simp [map_intCast]
      simp_rw [hs]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), ← Finset.sum_mul]
      simp_rw [← Int.cast_sum]
      rw [sum_kE, sesq_succ, sum_kY]
      simp only [sesq_add_left, sesq_add_right, Finset.sum_add_distrib]
      have h1 := sum_swapQ (fun ab => sesq kY m (slice Ψ ab) (slice Ψ ab))
      have h2 := sum_swapQ (fun ab => sesq kY m (slice Ψ ab) (slice Ψ ab.swap))
      simp only [Prod.swap_swap] at h1 h2
      rw [h1, h2]
      ring
    have hre := congrArg Complex.re key
    simp only [Complex.sub_re, Complex.re_sum] at hre
    have : 0 ≤ (1 / 10 * ∑ ab : Q, sesq kY m (slice Ψ ab + slice Ψ ab.swap)
            (slice Ψ ab + slice Ψ ab.swap)).re := by
      rw [Complex.mul_re]
      have e1 : (1 / 10 : ℂ).re = 1 / 10 := by norm_num
      have e2 : (1 / 10 : ℂ).im = 0 := by norm_num
      rw [e1, e2, zero_mul, sub_zero, Complex.re_sum]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun ab _ => kY_psd _ _)
    linarith

def kXi (ab cd : Q) : ℤ := (if ab = cd then 6 else 0) - (if ab.1 = ab.2 ∧ cd.1 = cd.2 then 4 else 0)

noncomputable def kX (ab cd : Q) : ℂ := (kXi ab cd : ℂ) / 5

lemma kXi_sq (cd ef : Q) : ∑ ab, kXi ab cd * kXi ab ef = if cd = ef then 36 else 0 := by
  revert cd ef; decide

lemma kYi_eq_kXi : ∀ a b a' b' : Fin 3, kYi (a, b) (a', b') = kXi (a, b') (a', b) := by decide

lemma kY_eq_kX (a b a' b' : Fin 3) : kY (a, b) (a', b') = kX (a, b') (a', b) := by
  unfold kY kX; rw [kYi_eq_kXi]

lemma kpow_kY_eq (m : ℕ) (y z y' z' : V m) :
    kpow kY m (y, z) (y', z') = kpow kX m (y, z') (y', z) := by
  simp only [kpow, kY_eq_kX]

lemma sesq_tensor (m : ℕ) (G H : V m → ℂ) :
    sesq kY m (fun p => G p.1 * H p.2) (fun p => G p.1 * H p.2) =
      sesq kX m (fun p => G p.1 * conj (H p.2)) (fun p => G p.1 * conj (H p.2)) := by
  unfold sesq
  simp only [Fintype.sum_prod_type, kpow_kY_eq]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc _ = ∑ z : V m, ∑ y' : V m, ∑ z' : V m, kpow kX m (y, z') (y', z) *
        (conj (G y * conj (H z')) * (G y' * conj (H z))) := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y' _ =>
            Finset.sum_congr rfl fun z' _ => ?_
          simp only [map_mul, Complex.conj_conj]; ring
    _ = ∑ z : V m, ∑ z' : V m, ∑ y' : V m, kpow kX m (y, z') (y', z) *
        (conj (G y * conj (H z')) * (G y' * conj (H z))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z' : V m, ∑ z : V m, ∑ y' : V m, kpow kX m (y, z') (y', z) *
        (conj (G y * conj (H z')) * (G y' * conj (H z))) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

noncomputable def Rop (m : ℕ) (W : P m → ℂ) (p : P m) : ℂ := ∑ q, kpow kX m p q * W q

lemma Rop_cons {m : ℕ} (W : P (m + 1) → ℂ) (ab : Q) (p : P m) :
    Rop (m + 1) W (cons2 ab p) = Rop m (fun q => ∑ cd, kX ab cd * slice W cd q) p := by
  unfold Rop
  rw [sumP_succ]
  simp only [kpow_cons, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun cd _ => ?_
  simp [slice]; ring

lemma normSq_sum_kX (w : Q → ℂ) :
    ∑ ab, Complex.normSq (∑ cd, kX ab cd * w cd) = 36 / 25 * ∑ cd, Complex.normSq (w cd) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  have hc : ∀ ab cd, conj (kX ab cd) = kX ab cd := by
    intro ab cd; simp [kX, map_div₀, map_intCast, map_ofNat]
  simp only [hc]
  calc _ = ∑ cd, ∑ ef, ((∑ ab, kXi ab cd * kXi ab ef : ℤ) : ℂ) / 25 * (conj (w ef) * w cd) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun cd _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ef _ => ?_
        push_cast
        rw [Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ab _ => ?_
        simp only [kX]; ring
    _ = _ := by
        simp only [kXi_sq]
        refine Finset.sum_congr rfl fun cd _ => ?_
        have : ∀ ef : Q, (((if cd = ef then 36 else 0 : ℤ)) : ℂ) / 25 * (conj (w ef) * w cd) =
            if cd = ef then 36 / 25 * (conj (w cd) * w cd) else 0 := by
          intro ef; split_ifs with h <;> simp [h]
        simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma Rop_isom (m : ℕ) (W : P m → ℂ) :
    ∑ p, Complex.normSq (Rop m W p) = (36 / 25) ^ m * ∑ p, Complex.normSq (W p) := by
  induction m with
  | zero =>
    have : ∀ p, Rop 0 W p = W p := by
      intro p; simp only [Rop, kpow_zero, one_mul]; exact Fintype.sum_subsingleton _ p
    simp [this]
  | succ m ih =>
    rw [sumP_succ, sumP_succ]
    simp_rw [Rop_cons, ih]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [normSq_sum_kX]
    rw [← Finset.mul_sum, Finset.sum_comm, pow_succ]
    simp only [slice]
    ring

lemma normSq_sum_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    Complex.normSq (∑ i ∈ s, a i * b i) ≤
      (∑ i ∈ s, Complex.normSq (a i)) * (∑ i ∈ s, Complex.normSq (b i)) := by
  simp only [Complex.normSq_eq_norm_sq]
  have h1 : ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖)
  calc ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖ * ‖b i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma sesq_kX_le (m : ℕ) (W : P m → ℂ) :
    (sesq kX m W W).re ≤ (6 / 5) ^ m * ∑ p, Complex.normSq (W p) := by
  have e : sesq kX m W W = ∑ p, conj (W p) * Rop m W p := by
    unfold sesq Rop
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have h := normSq_sum_le Finset.univ (fun p => conj (W p)) (Rop m W)
  rw [← e, Rop_isom] at h
  simp only [Complex.normSq_conj] at h
  have hS : 0 ≤ ∑ p, Complex.normSq (W p) := Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
  have hre : (sesq kX m W W).re ^ 2 ≤ Complex.normSq (sesq kX m W W) := by
    rw [Complex.normSq_apply]; nlinarith [sq_nonneg (sesq kX m W W).im]
  have : (sesq kX m W W).re ^ 2 ≤ ((6 / 5) ^ m * ∑ p, Complex.normSq (W p)) ^ 2 := by
    calc _ ≤ _ := hre
      _ ≤ _ := h
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num; ring
  exact (abs_le_of_sq_le_sq this (by positivity)).trans' (le_abs_self _)

lemma main_l2 (m : ℕ) (F G H : V m → ℂ) :
    Complex.normSq (∑ x, ∑ y, ∑ z, lcm x (y, z) * F x * G y * H z) ≤
      (6 / 5) ^ m * ((∑ x, Complex.normSq (F x)) * (∑ y, Complex.normSq (G y)) *
        (∑ z, Complex.normSq (H z))) := by
  set Ψ : P m → ℂ := fun p => G p.1 * H p.2 with hΨ
  have e : (∑ x, ∑ y, ∑ z, lcm x (y, z) * F x * G y * H z) = ∑ x, F x * Bm Ψ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Bm, Fintype.sum_prod_type, Finset.mul_sum, hΨ]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [e]
  refine (normSq_sum_le _ _ _).trans ?_
  have h1 := Bm_le m Ψ
  rw [hΨ, sesq_tensor] at h1
  have h2 := sesq_kX_le m (fun p => G p.1 * conj (H p.2))
  have h3 : ∑ p : P m, Complex.normSq (G p.1 * conj (H p.2)) =
      (∑ y, Complex.normSq (G y)) * (∑ z, Complex.normSq (H z)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp [Complex.normSq_mul, Complex.normSq_conj]
  rw [h3] at h2
  have hF : 0 ≤ ∑ x, Complex.normSq (F x) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  calc (∑ x, Complex.normSq (F x)) * ∑ x, Complex.normSq (Bm Ψ x)
      ≤ (∑ x, Complex.normSq (F x)) * ((6 / 5) ^ m *
          ((∑ y, Complex.normSq (G y)) * (∑ z, Complex.normSq (H z)))) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hF
    _ = _ := by ring

end PSLC

open PermutationStreams.Parity PSLC ComplexConjugate

lemma eps_lc : ∀ t : Fin 3 × Fin 3 × Fin 3, IsPermTriple t → ((eps t : ℤˣ) : ℤ) = lc t.1 t.2.1 t.2.2 := by
  decide

lemma nperm_lc : ∀ t : Fin 3 × Fin 3 × Fin 3, ¬ IsPermTriple t → lc t.1 t.2.1 t.2.2 = 0 := by
  decide

lemma mu6_eps (t : Fin 3 × Fin 3 × Fin 3) :
    ((mu6 t : ℝ) : ℂ) * (((eps t : ℤˣ) : ℤ) : ℂ) = 1 / 6 * (lc t.1 t.2.1 t.2.2 : ℂ) := by
  unfold mu6
  by_cases h : IsPermTriple t
  · rw [if_pos h, eps_lc t h]; push_cast; ring
  · rw [if_neg h, nperm_lc t h]; simp

lemma sum_triples {m : ℕ} (f : V m → V m → V m → ℂ) :
    ∑ w : Fin m → Fin 3 × Fin 3 × Fin 3, f (fun i => (w i).1) (fun i => (w i).2.1)
        (fun i => (w i).2.2) = ∑ x, ∑ y, ∑ z, f x y z := by
  let e1 := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin 3) (fun _ => Fin 3 × Fin 3)
  let e2 := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin 3) (fun _ => Fin 3)
  let e : (Fin m → Fin 3 × Fin 3 × Fin 3) ≃ V m × V m × V m :=
    e1.trans (Equiv.prodCongr (Equiv.refl _) e2)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

lemma expect_eq (m : ℕ) (F G H : V m → ℂ) :
    prodExpect mu6 m (fun w =>
        (((fm m (fun i => (w i).1) (fun i => (w i).2.1) (fun i => (w i).2.2) : ℤˣ) : ℤ) : ℂ) *
        F (fun i => (w i).1) * G (fun i => (w i).2.1) * H (fun i => (w i).2.2)) =
      (1 / 6) ^ m * ∑ x, ∑ y, ∑ z, lcm x (y, z) * F x * G y * H z := by
  unfold prodExpect
  simp only [Finset.mul_sum]
  rw [← sum_triples (fun x y z => (1 / 6) ^ m * (lcm x (y, z) * F x * G y * H z))]
  refine Finset.sum_congr rfl fun w _ => ?_
  have : ((∏ i, mu6 (w i) : ℝ) : ℂ) *
      (((fm m (fun i => (w i).1) (fun i => (w i).2.1) (fun i => (w i).2.2) : ℤˣ) : ℤ) : ℂ) =
      (1 / 6) ^ m * lcm (fun i => (w i).1) ((fun i => (w i).2.1), (fun i => (w i).2.2)) := by
    simp only [fm, Units.coe_prod, Int.cast_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib,
      mu6_eps, PSLC.lcm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, this]
  ring

lemma sum_normSq_le (m : ℕ) (F : V m → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) :
    ∑ x, Complex.normSq (F x) ≤ 3 ^ m := by
  calc ∑ x, Complex.normSq (F x) ≤ ∑ _x : V m, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Complex.normSq_eq_norm_sq]
        have := hF x
        nlinarith [norm_nonneg (F x)]
    _ = 3 ^ m := by simp

theorem solution : ∃ α : ℝ, 0 < α ∧ SignCorrelationBound α := by
  refine ⟨1 / 16, by norm_num, ?_⟩
  intro m _ F G H hF hG hH
  rw [expect_eq]
  set T := ∑ x, ∑ y, ∑ z, lcm x (y, z) * F x * G y * H z
  have hT := main_l2 m F G H
  have hb : Complex.normSq T ≤ (6 / 5) ^ m * (3 ^ m * 3 ^ m * 3 ^ m) := by
    refine hT.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have a := sum_normSq_le m F hF
    have b := sum_normSq_le m G hG
    have c := sum_normSq_le m H hH
    have a0 : 0 ≤ ∑ x, Complex.normSq (F x) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have b0 : 0 ≤ ∑ x, Complex.normSq (G x) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have c0 : 0 ≤ ∑ x, Complex.normSq (H x) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    calc _ ≤ 3 ^ m * 3 ^ m * ∑ x, Complex.normSq (H x) := by gcongr
      _ ≤ _ := by gcongr
  -- the norm of the expectation squared
  have hnorm : ‖(1 / 6 : ℂ) ^ m * T‖ ^ 2 ≤ (9 / 10) ^ m := by
    rw [norm_mul, norm_pow, mul_pow, ← Complex.normSq_eq_norm_sq T]
    have : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
    rw [this]
    calc ((1 / 6 : ℝ) ^ m) ^ 2 * Complex.normSq T
        ≤ ((1 / 6 : ℝ) ^ m) ^ 2 * ((6 / 5) ^ m * (3 ^ m * 3 ^ m * 3 ^ m)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (9 / 10) ^ m := by
          rw [← pow_mul, mul_comm m 2, pow_mul]
          rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
          norm_num
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have key : (2 : ℝ) ^ (-(1 / 16 * (m : ℝ))) = ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]; ring_nf
  rw [key]
  set a : ℝ := (2 : ℝ) ^ (-(1 / 16 : ℝ)) with ha
  have apos : 0 < a := Real.rpow_pos_of_pos h2pos _
  have a16 : a ^ 16 = 1 / 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]; norm_num
  have ha2 : (9 / 10 : ℝ) ≤ a ^ 2 := by
    have : ((9 / 10 : ℝ)) ^ 8 ≤ (a ^ 2) ^ 8 := by
      rw [← pow_mul]; norm_num [a16]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
  have : ‖(1 / 6 : ℂ) ^ m * T‖ ^ 2 ≤ (a ^ m) ^ 2 := by
    calc _ ≤ (9 / 10 : ℝ) ^ m := hnorm
      _ ≤ (a ^ 2) ^ m := pow_le_pow_left₀ (by norm_num) ha2 m
      _ = (a ^ m) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
