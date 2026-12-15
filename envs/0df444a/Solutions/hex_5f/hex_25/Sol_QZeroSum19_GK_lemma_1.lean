-- Prove2me | solution 1 for QZeroSum19.GK.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:07:20.09682+00:00
-- url     : https://prove2.me/submissions/caaeca0b-a1ba-4ea1-81a5-e29b67c5e350

import Mathlib
import Definitions.hex_e2.hex_39.Def_QZeroSum19_GK_Setting
open Matrix QZeroSum19.GK

namespace E414

variable {n m : ℕ}

lemma xAfter_snoc_le {t s : ℕ} (η : ℕ → ℝ) (ω : SamplePath n m t) (c : Fin m × Fin n) (hs : s ≤ t) :
    xAfter η (Fin.snoc (α := fun _ => Fin m × Fin n) ω c : SamplePath n m (t+1)) s = xAfter η ω s := by
  unfold xAfter
  rw [Fin.sum_univ_castSucc]
  have : ¬ (t < s) := by omega
  simp [this]

lemma yAfter_snoc_le {t s : ℕ} (η : ℕ → ℝ) (ω : SamplePath n m t) (c : Fin m × Fin n) (hs : s ≤ t) :
    yAfter η (Fin.snoc (α := fun _ => Fin m × Fin n) ω c : SamplePath n m (t+1)) s = yAfter η ω s := by
  unfold yAfter
  rw [Fin.sum_univ_castSucc]
  have : ¬ (t < s) := by omega
  simp [this]

lemma xAfter_snoc_succ {t : ℕ} (η : ℕ → ℝ) (ω : SamplePath n m t) (c : Fin m × Fin n) :
    xAfter η (Fin.snoc (α := fun _ => Fin m × Fin n) ω c : SamplePath n m (t+1)) (t+1)
      = xAfter η ω t + η (t+1) • Pi.single c.2 (1:ℝ) := by
  unfold xAfter
  rw [Fin.sum_univ_castSucc]
  simp [Fin.is_lt]

lemma yAfter_snoc_succ {t : ℕ} (η : ℕ → ℝ) (ω : SamplePath n m t) (c : Fin m × Fin n) :
    yAfter η (Fin.snoc (α := fun _ => Fin m × Fin n) ω c : SamplePath n m (t+1)) (t+1)
      = yAfter η ω t + η (t+1) • Pi.single c.1 (1:ℝ) := by
  unfold yAfter
  rw [Fin.sum_univ_castSucc]
  simp [Fin.is_lt]

lemma xAfter_of_le {t s : ℕ} (η : ℕ → ℝ) (ω : SamplePath n m t) (h : t ≤ s) :
    xAfter η ω s = xAfter η ω t := by
  unfold xAfter
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h1 : (τ:ℕ) < s := lt_of_lt_of_le τ.2 h
  have h2 : (τ:ℕ) < t := τ.2
  simp [h1, h2]

lemma pathProb_snoc {t : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (η : ℕ → ℝ) (ω : SamplePath n m t)
    (c : Fin m × Fin n) :
    pathProb A η (Fin.snoc (α := fun _ => Fin m × Fin n) ω c : SamplePath n m (t+1)) =
      pathProb A η ω * (gibbs (-(Aᵀ *ᵥ xAfter η ω t)) c.1 * gibbs (A *ᵥ yAfter η ω t) c.2) := by
  unfold pathProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [xAfter_snoc_le η ω c (by simp), yAfter_snoc_le η ω c (by simp)]
    simp
  · rw [Fin.val_last, xAfter_snoc_le η ω c le_rfl, yAfter_snoc_le η ω c le_rfl]
    simp

lemma expect_succ {t : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (η : ℕ → ℝ)
    (f : SamplePath n m (t+1) → ℝ) :
    expect A η (t+1) f = expect A η t (fun ω => ∑ c : Fin m × Fin n,
      (gibbs (-(Aᵀ *ᵥ xAfter η ω t)) c.1 * gibbs (A *ᵥ yAfter η ω t) c.2) *
        f (Fin.snoc (α := fun _ => Fin m × Fin n) ω c)) := by
  unfold expect
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => Fin m × Fin n)), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : (Fin.snocEquiv (fun _ => Fin m × Fin n)) (c, ω) = Fin.snoc ω c := rfl
  rw [this, pathProb_snoc]
  ring


lemma exp_le_quad {z : ℝ} (hz : |z| ≤ 1) : Real.exp z ≤ 1 + z + z^2 := by
  have := Real.abs_exp_sub_one_sub_id_le hz
  have := (abs_le.mp this).2
  linarith

lemma mulT_add {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (η : ℝ) (b : Fin n) (j : Fin m) :
    (Aᵀ *ᵥ (x + η • Pi.single b (1:ℝ))) j = (Aᵀ *ᵥ x) j + η * A b j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_comm]

lemma mul_add' {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (y : Fin m → ℝ) (η : ℝ) (a : Fin m) (i : Fin n) :
    (A *ᵥ (y + η • Pi.single a (1:ℝ))) i = (A *ᵥ y) i + η * A i a := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_comm]

lemma step {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (x : Fin n → ℝ) (y : Fin m → ℝ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1/2) :
    ∑ c : Fin m × Fin n, (gibbs (-(Aᵀ *ᵥ x)) c.1 * gibbs (A *ᵥ y) c.2) *
      potential A (x + η • Pi.single c.2 (1:ℝ)) (y + η • Pi.single c.1 (1:ℝ))
      ≤ Real.exp (2 * η^2) * potential A x y := by
  set P : Fin m → ℝ := fun j => Real.exp (-(Aᵀ *ᵥ x) j) with hP
  set Q : Fin n → ℝ := fun i => Real.exp ((A *ᵥ y) i) with hQ
  have hPpos : ∀ j, 0 < P j := fun j => Real.exp_pos _
  have hQpos : ∀ i, 0 < Q i := fun i => Real.exp_pos _
  have hmne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hnne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set SP := ∑ j, P j with hSP
  set SQ := ∑ i, Q i with hSQ
  have hSPpos : 0 < SP := Finset.sum_pos (fun j _ => hPpos j) hmne
  have hSQpos : 0 < SQ := Finset.sum_pos (fun j _ => hQpos j) hnne
  have hp : ∀ a, gibbs (-(Aᵀ *ᵥ x)) a = P a / SP := by
    intro a; simp [gibbs, hP, hSP]
  have hq : ∀ b, gibbs (A *ᵥ y) b = Q b / SQ := by
    intro b; simp [gibbs, hQ, hSQ]
  have hpot : ∀ c : Fin m × Fin n,
      potential A (x + η • Pi.single c.2 (1:ℝ)) (y + η • Pi.single c.1 (1:ℝ)) =
        (∑ j, P j * Real.exp (-(η * A c.2 j))) * (∑ i, Q i * Real.exp (η * A i c.1)) := by
    intro c
    unfold potential
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulT_add, hP]; simp only [Pi.neg_apply]
      rw [← Real.exp_add]; congr 1; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_add', hQ]
      rw [← Real.exp_add]
  set U : Fin n → ℝ := fun b => ∑ j, P j * A b j with hU
  set V : Fin m → ℝ := fun a => ∑ i, Q i * A i a with hV
  set T : ℝ := ∑ b, Q b * U b with hT
  have hTV : ∑ a, P a * V a = T := by
    simp only [hT, hU, hV, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have hη2 : η ^ 2 ≤ 1 := by nlinarith
  have hB : ∀ b, ∑ j, P j * Real.exp (-(η * A b j)) ≤ SP * (1 + η^2) - η * U b := by
    intro b
    have : ∀ j, P j * Real.exp (-(η * A b j)) ≤ P j * (1 + η^2) - η * (P j * A b j) := by
      intro j
      have hz : |-(η * A b j)| ≤ 1 := by
        rw [abs_neg, abs_mul, abs_of_nonneg h0]
        have := hA b j
        nlinarith [abs_nonneg (A b j)]
      have h := exp_le_quad hz
      have hAA : (A b j)^2 ≤ 1 := by
        have := hA b j
        have h' := sq_abs (A b j)
        nlinarith [abs_nonneg (A b j)]
      have : (-(η * A b j))^2 ≤ η^2 := by nlinarith [sq_nonneg η]
      have := hPpos j
      nlinarith [mul_le_mul_of_nonneg_left h this.le, mul_le_mul_of_nonneg_left (show (-(η * A b j))^2 ≤ η^2 from by assumption) this.le]
    calc _ ≤ ∑ j, (P j * (1 + η^2) - η * (P j * A b j)) := Finset.sum_le_sum fun j _ => this j
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hC : ∀ a, ∑ i, Q i * Real.exp (η * A i a) ≤ SQ * (1 + η^2) + η * V a := by
    intro a
    have : ∀ i, Q i * Real.exp (η * A i a) ≤ Q i * (1 + η^2) + η * (Q i * A i a) := by
      intro i
      have hz : |η * A i a| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg h0]
        have := hA i a
        nlinarith [abs_nonneg (A i a)]
      have h := exp_le_quad hz
      have hAA : (A i a)^2 ≤ 1 := by
        have := hA i a
        have h' := sq_abs (A i a)
        nlinarith [abs_nonneg (A i a)]
      have h3 : (η * A i a)^2 ≤ η^2 := by nlinarith [sq_nonneg η]
      have := hQpos i
      nlinarith [mul_le_mul_of_nonneg_left h this.le, mul_le_mul_of_nonneg_left h3 this.le]
    calc _ ≤ ∑ i, (Q i * (1 + η^2) + η * (Q i * A i a)) := Finset.sum_le_sum fun i _ => this i
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hBnn : ∀ b, 0 ≤ ∑ j, P j * Real.exp (-(η * A b j)) :=
    fun b => Finset.sum_nonneg fun j _ => (mul_pos (hPpos j) (Real.exp_pos _)).le
  have hCnn : ∀ a, 0 ≤ ∑ i, Q i * Real.exp (η * A i a) :=
    fun a => Finset.sum_nonneg fun j _ => (mul_pos (hQpos j) (Real.exp_pos _)).le
  have hterm : ∀ c : Fin m × Fin n,
      (∑ j, P j * Real.exp (-(η * A c.2 j))) * (∑ i, Q i * Real.exp (η * A i c.1)) ≤
        (SP * (1 + η^2) - η * U c.2) * (SQ * (1 + η^2) + η * V c.1) := by
    intro c
    have h1 := hB c.2
    have h2 := hC c.1
    have h3 := hBnn c.2
    have h4 := hCnn c.1
    calc _ ≤ (SP * (1 + η^2) - η * U c.2) * (∑ i, Q i * Real.exp (η * A i c.1)) :=
          mul_le_mul_of_nonneg_right h1 h4
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (le_trans h3 h1)
  have hmain : ∑ c : Fin m × Fin n, (gibbs (-(Aᵀ *ᵥ x)) c.1 * gibbs (A *ᵥ y) c.2) *
      potential A (x + η • Pi.single c.2 (1:ℝ)) (y + η • Pi.single c.1 (1:ℝ))
      ≤ ∑ c : Fin m × Fin n, (P c.1 / SP * (Q c.2 / SQ)) *
        ((SP * (1 + η^2) - η * U c.2) * (SQ * (1 + η^2) + η * V c.1)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    rw [hpot, hp, hq]
    exact mul_le_mul_of_nonneg_left (hterm c) (by
      have := hPpos c.1; have := hQpos c.2; positivity)
  refine hmain.trans ?_
  have hsum : ∑ c : Fin m × Fin n, (P c.1 / SP * (Q c.2 / SQ)) *
        ((SP * (1 + η^2) - η * U c.2) * (SQ * (1 + η^2) + η * V c.1))
      = (∑ b, Q b / SQ * (SP * (1 + η^2) - η * U b)) * (∑ a, P a / SP * (SQ * (1 + η^2) + η * V a)) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hsum]
  have e1 : ∑ b, Q b / SQ * (SP * (1 + η^2) - η * U b) = (SP * SQ * (1 + η^2) - η * T) / SQ := by
    have : ∑ b, Q b / SQ * (SP * (1 + η^2) - η * U b) =
        (∑ b, Q b * (SP * (1 + η^2) - η * U b)) / SQ := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun b _ => ?_; ring
    rw [this]; congr 1
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hT]
    have : ∑ b, Q b * (η * U b) = η * ∑ b, Q b * U b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
    rw [this]; ring
  have e2 : ∑ a, P a / SP * (SQ * (1 + η^2) + η * V a) = (SP * SQ * (1 + η^2) + η * T) / SP := by
    have : ∑ a, P a / SP * (SQ * (1 + η^2) + η * V a) =
        (∑ a, P a * (SQ * (1 + η^2) + η * V a)) / SP := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => ?_; ring
    rw [this]; congr 1
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have : ∑ a, P a * (η * V a) = η * ∑ a, P a * V a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
    rw [this, hTV]; ring
  rw [e1, e2]
  have hexp : (1 + η^2)^2 ≤ Real.exp (2 * η^2) := by
    have h := Real.add_one_le_exp (η^2)
    have : Real.exp (2 * η^2) = Real.exp (η^2) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have : 0 ≤ 1 + η^2 := by positivity
    nlinarith
  have hpotxy : potential A x y = SP * SQ := by
    unfold potential; rfl
  rw [hpotxy]
  have hPQ : 0 < SP * SQ := mul_pos hSPpos hSQpos
  have : (SP * SQ * (1 + η^2) - η * T) / SQ * ((SP * SQ * (1 + η^2) + η * T) / SP) =
      ((SP*SQ)^2 * (1+η^2)^2 - η^2 * T^2) / (SP * SQ) := by
    field_simp; ring
  rw [this, div_le_iff₀ hPQ]
  have : (SP*SQ)^2 * (1+η^2)^2 ≤ Real.exp (2 * η^2) * (SP * SQ) * (SP * SQ) := by
    have := mul_le_mul_of_nonneg_left hexp (sq_nonneg (SP*SQ))
    nlinarith
  nlinarith [sq_nonneg (η * T)]

lemma gibbs_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) (k : ι) : 0 ≤ gibbs v k := by
  unfold gibbs; positivity

lemma gibbs_sum_one {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) : ∑ k, gibbs v k = 1 := by
  unfold gibbs
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty).ne'

lemma pathProb_nonneg {t : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (η : ℕ → ℝ) (ω : SamplePath n m t) :
    0 ≤ pathProb A η ω :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (gibbs_nonneg _ _) (gibbs_nonneg _ _)

lemma weight_sum {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)] (v : Fin m → ℝ) (w : Fin n → ℝ) :
    ∑ c : Fin m × Fin n, gibbs v c.1 * gibbs w c.2 = 1 := by
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, gibbs_sum_one, gibbs_sum_one, one_mul]

lemma potential_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    potential A (0 : Fin n → ℝ) (0 : Fin m → ℝ) = n * m := by
  simp [potential]; ring

lemma expect_prefix {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (η : ℕ → ℝ) (hη : ∀ τ, 1 ≤ τ → 0 ≤ η τ ∧ η τ ≤ 1 / 2) :
    ∀ t s : ℕ, s ≤ t →
      expect A η t (fun ω => potential A (xAfter η ω s) (yAfter η ω s)) ≤
        (n : ℝ) * m * Real.exp (3 * ∑ τ ∈ Finset.Icc 1 s, η τ ^ 2) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  intro t
  induction t with
  | zero =>
    intro s hs
    have : s = 0 := by omega
    subst this
    simp [expect, pathProb, xAfter, yAfter, potential_zero]
  | succ t ih =>
    intro s hs
    rw [expect_succ]
    rcases Nat.lt_or_ge s (t+1) with h | h
    · have hs' : s ≤ t := by omega
      have : ∀ ω : SamplePath n m t, (∑ c : Fin m × Fin n,
          (gibbs (-(Aᵀ *ᵥ xAfter η ω t)) c.1 * gibbs (A *ᵥ yAfter η ω t) c.2) *
          potential A (xAfter η (Fin.snoc (α := fun _ => Fin m × Fin n) ω c : SamplePath n m (t+1)) s)
            (yAfter η (Fin.snoc (α := fun _ => Fin m × Fin n) ω c : SamplePath n m (t+1)) s))
          = potential A (xAfter η ω s) (yAfter η ω s) := by
        intro ω
        simp only [xAfter_snoc_le η ω _ hs', yAfter_snoc_le η ω _ hs']
        rw [← Finset.sum_mul, weight_sum, one_mul]
      simp only [this]
      exact ih s hs'
    · have hs1 : s = t + 1 := by omega
      subst hs1
      have hηt := hη (t+1) (by omega)
      calc _ ≤ expect A η t (fun ω => Real.exp (2 * η (t+1)^2) *
            potential A (xAfter η ω t) (yAfter η ω t)) := by
            unfold expect
            refine Finset.sum_le_sum fun ω _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (pathProb_nonneg A η ω)
            simp only [xAfter_snoc_succ, yAfter_snoc_succ]
            exact step hn hm A hA _ _ _ hηt.1 hηt.2
        _ = Real.exp (2 * η (t+1)^2) * expect A η t
              (fun ω => potential A (xAfter η ω t) (yAfter η ω t)) := by
            unfold expect
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            ring
        _ ≤ Real.exp (3 * η (t+1)^2) * ((n : ℝ) * m * Real.exp (3 * ∑ τ ∈ Finset.Icc 1 t, η τ ^ 2)) := by
            have h1 := ih t le_rfl
            have h2 : Real.exp (2 * η (t+1)^2) ≤ Real.exp (3 * η (t+1)^2) :=
              Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (η (t+1))])
            have hE : 0 ≤ expect A η t (fun ω => potential A (xAfter η ω t) (yAfter η ω t)) := by
              unfold expect
              refine Finset.sum_nonneg fun ω _ => mul_nonneg (pathProb_nonneg A η ω) ?_
              unfold potential
              exact mul_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
                (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
            exact mul_le_mul h2 h1 hE (Real.exp_pos _).le
        _ = _ := by
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t+1), mul_add, Real.exp_add]
            ring

lemma sum_Icc_eq_range (g : ℕ → ℝ) (s : ℕ) : ∑ τ ∈ Finset.Icc 1 s, g τ = ∑ i ∈ Finset.range s, g (i+1) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma sum_xAfter {t : ℕ} (η : ℕ → ℝ) (ω : SamplePath n m t) (s : ℕ) (hs : s ≤ t) :
    ∑ k, xAfter η ω s k = ∑ τ ∈ Finset.Icc 1 s, η τ := by
  unfold xAfter
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  have : ∀ τ : Fin t, ∑ k : Fin n, (if (τ:ℕ) < s then η ((τ:ℕ)+1) • Pi.single (ω τ).2 (1:ℝ) else 0 : Fin n → ℝ) k
      = (fun i : ℕ => if i < s then η (i+1) else 0) τ := by
    intro τ
    by_cases h : (τ:ℕ) < s
    · simp [h, Pi.single_apply]
    · simp [h]
  rw [Finset.sum_congr rfl fun τ _ => this τ, Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < s then η (i+1) else 0) t,
    sum_Icc_eq_range]
  rw [← Finset.sum_filter]
  congr 1
  ext i; simp; omega

lemma sum_yAfter {t : ℕ} (η : ℕ → ℝ) (ω : SamplePath n m t) (s : ℕ) (hs : s ≤ t) :
    ∑ k, yAfter η ω s k = ∑ τ ∈ Finset.Icc 1 s, η τ := by
  unfold yAfter
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  have : ∀ τ : Fin t, ∑ k : Fin m, (if (τ:ℕ) < s then η ((τ:ℕ)+1) • Pi.single (ω τ).1 (1:ℝ) else 0 : Fin m → ℝ) k
      = (fun i : ℕ => if i < s then η (i+1) else 0) τ := by
    intro τ
    by_cases h : (τ:ℕ) < s
    · simp [h, Pi.single_apply]
    · simp [h]
  rw [Finset.sum_congr rfl fun τ _ => this τ, Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < s then η (i+1) else 0) t,
    sum_Icc_eq_range]
  rw [← Finset.sum_filter]
  congr 1
  ext i; simp; omega

lemma xAfter_nonneg {t : ℕ} (η : ℕ → ℝ) (hη : ∀ τ, 1 ≤ τ → 0 ≤ η τ) (ω : SamplePath n m t) (s : ℕ) (k : Fin n) :
    0 ≤ xAfter η ω s k := by
  unfold xAfter
  rw [Finset.sum_apply]
  refine Finset.sum_nonneg fun τ _ => ?_
  by_cases h : (τ:ℕ) < s
  · simp only [h, if_true, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    have := hη ((τ:ℕ)+1) (by omega)
    split_ifs <;> simp [this]
  · simp [h]

lemma yAfter_nonneg {t : ℕ} (η : ℕ → ℝ) (hη : ∀ τ, 1 ≤ τ → 0 ≤ η τ) (ω : SamplePath n m t) (s : ℕ) (k : Fin m) :
    0 ≤ yAfter η ω s k := by
  unfold yAfter
  rw [Finset.sum_apply]
  refine Finset.sum_nonneg fun τ _ => ?_
  by_cases h : (τ:ℕ) < s
  · simp only [h, if_true, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    have := hη ((τ:ℕ)+1) (by omega)
    split_ifs <;> simp [this]
  · simp [h]

lemma expect_one {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)] (A : Matrix (Fin n) (Fin m) ℝ) (η : ℕ → ℝ) :
    ∀ t, expect A η t (fun _ => 1) = 1 := by
  intro t
  induction t with
  | zero => simp [expect, pathProb]
  | succ t ih =>
    rw [expect_succ]
    simp only [mul_one, weight_sum]
    exact ih

lemma prob_compl {n m : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)] (A : Matrix (Fin n) (Fin m) ℝ) (η : ℕ → ℝ) (t : ℕ)
    (E : SamplePath n m t → Prop) : prob A η t E = 1 - prob A η t (fun ω => ¬ E ω) := by
  have h := expect_one A η t (n := n) (m := m)
  unfold expect at h
  unfold prob
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  rw [← h]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hE : E ω <;> simp [hE]

lemma gap_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) {Sx Sy : ℝ}
    (hx : ∑ k, x k = Sx) (hy : ∑ k, y k = Sy) (hS : Sx = Sy) (i : Fin n) (j : Fin m) :
    (A *ᵥ normalize y) i - (Aᵀ *ᵥ normalize x) j = ((A *ᵥ y) i - (Aᵀ *ᵥ x) j) / Sx := by
  unfold QZeroSum19.GK.normalize
  rw [hx, hy, ← hS, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma bad_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (η : ℕ → ℝ) (hη : ∀ τ, 1 ≤ τ → 0 < η τ ∧ η τ ≤ 1 / 2)
    (δ' : ℝ) (hδ' : 0 < δ') (t s : ℕ) (hs1 : 1 ≤ s) (hst : s ≤ t) :
    prob A η t (fun ω => ¬ ∀ i j,
      (A *ᵥ normalize (yAfter η ω s)) i - (Aᵀ *ᵥ normalize (xAfter η ω s)) j ≤
        (Real.log ((n : ℝ) * m / δ') + 3 * ∑ τ ∈ Finset.Icc 1 s, η τ ^ 2) /
          ∑ τ ∈ Finset.Icc 1 s, η τ) ≤ δ' := by
  have hnm : (0:ℝ) < (n:ℝ) * m := by positivity
  set K : ℝ := (n:ℝ) * m * Real.exp (3 * ∑ τ ∈ Finset.Icc 1 s, η τ ^ 2) with hK
  have hKpos : 0 < K := by positivity
  set c : ℝ := K / δ' with hc
  have hcpos : 0 < c := by positivity
  have hSpos : 0 < ∑ τ ∈ Finset.Icc 1 s, η τ :=
    Finset.sum_pos (fun τ hτ => (hη τ (Finset.mem_Icc.mp hτ).1).1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩⟩
  have hη' : ∀ τ, 1 ≤ τ → 0 ≤ η τ ∧ η τ ≤ 1 / 2 := fun τ h => ⟨(hη τ h).1.le, (hη τ h).2⟩
  have hE := expect_prefix hn hm A hA η hη' t s hst
  have key : ∀ ω : SamplePath n m t, (¬ ∀ i j,
      (A *ᵥ normalize (yAfter η ω s)) i - (Aᵀ *ᵥ normalize (xAfter η ω s)) j ≤
        (Real.log ((n : ℝ) * m / δ') + 3 * ∑ τ ∈ Finset.Icc 1 s, η τ ^ 2) /
          ∑ τ ∈ Finset.Icc 1 s, η τ) → c ≤ potential A (xAfter η ω s) (yAfter η ω s) := by
    intro ω hbad
    push Not at hbad
    obtain ⟨i, j, hij⟩ := hbad
    rw [gap_eq A _ _ (sum_xAfter η ω s hst) (sum_yAfter η ω s hst) rfl i j,
      div_lt_div_iff_of_pos_right hSpos] at hij
    have h1 : Real.exp (Real.log ((n : ℝ) * m / δ') + 3 * ∑ τ ∈ Finset.Icc 1 s, η τ ^ 2) ≤
        Real.exp ((A *ᵥ yAfter η ω s) i - (Aᵀ *ᵥ xAfter η ω s) j) := Real.exp_le_exp.mpr hij.le
    rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_sub] at h1
    have h2 : c ≤ Real.exp ((A *ᵥ yAfter η ω s) i) * Real.exp (-(Aᵀ *ᵥ xAfter η ω s) j) := by
      have : c = (n:ℝ) * m / δ' * Real.exp (3 * ∑ τ ∈ Finset.Icc 1 s, η τ ^ 2) := by
        rw [hc, hK]; field_simp
      rw [this]
      have e2 : Real.exp ((A *ᵥ yAfter η ω s) i) * Real.exp (-(Aᵀ *ᵥ xAfter η ω s) j) =
          Real.exp ((A *ᵥ yAfter η ω s) i) / Real.exp ((Aᵀ *ᵥ xAfter η ω s) j) := by
        rw [Real.exp_neg]; ring
      rw [e2]; exact h1
    have h3 : Real.exp (-(Aᵀ *ᵥ xAfter η ω s) j) ≤ ∑ j, Real.exp (-(Aᵀ *ᵥ xAfter η ω s) j) :=
      Finset.single_le_sum (f := fun j => Real.exp (-(Aᵀ *ᵥ xAfter η ω s) j))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j)
    have h4 : Real.exp ((A *ᵥ yAfter η ω s) i) ≤ ∑ i, Real.exp ((A *ᵥ yAfter η ω s) i) :=
      Finset.single_le_sum (f := fun i => Real.exp ((A *ᵥ yAfter η ω s) i))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    unfold potential
    calc c ≤ _ := h2
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul h3 h4 (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hle : prob A η t (fun ω => ¬ ∀ i j,
      (A *ᵥ normalize (yAfter η ω s)) i - (Aᵀ *ᵥ normalize (xAfter η ω s)) j ≤
        (Real.log ((n : ℝ) * m / δ') + 3 * ∑ τ ∈ Finset.Icc 1 s, η τ ^ 2) /
          ∑ τ ∈ Finset.Icc 1 s, η τ) ≤
      expect A η t (fun ω => potential A (xAfter η ω s) (yAfter η ω s)) / c := by
    unfold prob expect
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hw := pathProb_nonneg A η ω
    have hΦ : 0 ≤ potential A (xAfter η ω s) (yAfter η ω s) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    split_ifs with hb
    · rw [le_div_iff₀ hcpos]
      exact mul_le_mul_of_nonneg_left (key ω hb) hw |>.trans_eq' (by ring) |>.trans_eq (by ring)
    · positivity
  refine hle.trans ?_
  rw [div_le_iff₀ hcpos]
  calc _ ≤ K := hE
    _ = δ' * c := by rw [hc]; field_simp

lemma optimal_of_gap {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (hx : x ∈ stdSimplex ℝ (Fin n)) (hy : y ∈ stdSimplex ℝ (Fin m))
    (g ε : ℝ) (hg : g ≤ ε) (h : ∀ i j, (A *ᵥ y) i - (Aᵀ *ᵥ x) j ≤ g) :
    IsEpsOptimalAlice A ε x ∧ IsEpsOptimalBob A ε y := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m)) (fun j => (Aᵀ *ᵥ x) j)
    Finset.univ_nonempty
  have hL : ∀ y' ∈ stdSimplex ℝ (Fin m), (Aᵀ *ᵥ x) j0 ≤ ⨆ i, (A *ᵥ y') i := by
    intro y' hy'
    have e : x ⬝ᵥ (A *ᵥ y') = (Aᵀ *ᵥ x) ⬝ᵥ y' := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have h1 : (Aᵀ *ᵥ x) j0 ≤ (Aᵀ *ᵥ x) ⬝ᵥ y' := by
      calc (Aᵀ *ᵥ x) j0 = ∑ j, (Aᵀ *ᵥ x) j0 * y' j := by rw [← Finset.mul_sum, hy'.2, mul_one]
        _ ≤ ∑ j, (Aᵀ *ᵥ x) j * y' j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hj0 j (Finset.mem_univ _)) (hy'.1 j)
    have h2 : x ⬝ᵥ (A *ᵥ y') ≤ ⨆ i, (A *ᵥ y') i := by
      calc x ⬝ᵥ (A *ᵥ y') = ∑ i, x i * (A *ᵥ y') i := rfl
        _ ≤ ∑ i, x i * (⨆ i, (A *ᵥ y') i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (le_ciSup (Finite.bddAbove_range _) i) (hx.1 i)
        _ = ⨆ i, (A *ᵥ y') i := by rw [← Finset.sum_mul, hx.2, one_mul]
    linarith
  have hbdd : BddBelow ((fun y => ⨆ i, (A *ᵥ y) i) '' stdSimplex ℝ (Fin m)) := by
    refine ⟨(Aᵀ *ᵥ x) j0, ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    exact hL y' hy'
  have hne : ((fun y => ⨆ i, (A *ᵥ y) i) '' stdSimplex ℝ (Fin m)).Nonempty := ⟨_, y, hy, rfl⟩
  have hv1 : (Aᵀ *ᵥ x) j0 ≤ gameValue A := by
    unfold gameValue
    refine le_csInf hne ?_
    rintro _ ⟨y', hy', rfl⟩
    exact hL y' hy'
  have hv2 : gameValue A ≤ ⨆ i, (A *ᵥ y) i := by
    unfold gameValue
    exact csInf_le hbdd ⟨y, hy, rfl⟩
  refine ⟨⟨hx, fun j => ?_⟩, ⟨hy, fun i => ?_⟩⟩
  · have : (⨆ i, (A *ᵥ y) i) ≤ (Aᵀ *ᵥ x) j + g := ciSup_le fun i => by linarith [h i j]
    linarith
  · linarith [h i j0]

lemma normalize_mem_x {n m t : ℕ} (hn : 0 < n) (η : ℕ → ℝ) (hη : ∀ τ, 1 ≤ τ → 0 < η τ)
    (ω : SamplePath n m t) (s : ℕ) (hs1 : 1 ≤ s) (hst : s ≤ t) :
    normalize (xAfter η ω s) ∈ stdSimplex ℝ (Fin n) := by
  have hS : 0 < ∑ τ ∈ Finset.Icc 1 s, η τ :=
    Finset.sum_pos (fun τ hτ => hη τ (Finset.mem_Icc.mp hτ).1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩⟩
  refine ⟨fun k => ?_, ?_⟩
  · unfold QZeroSum19.GK.normalize
    rw [sum_xAfter η ω s hst]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hS.le) (xAfter_nonneg η (fun τ h => (hη τ h).le) ω s k)
  · unfold QZeroSum19.GK.normalize
    rw [sum_xAfter η ω s hst]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, sum_xAfter η ω s hst]
    exact inv_mul_cancel₀ hS.ne'

lemma normalize_mem_y {n m t : ℕ} (hm : 0 < m) (η : ℕ → ℝ) (hη : ∀ τ, 1 ≤ τ → 0 < η τ)
    (ω : SamplePath n m t) (s : ℕ) (hs1 : 1 ≤ s) (hst : s ≤ t) :
    normalize (yAfter η ω s) ∈ stdSimplex ℝ (Fin m) := by
  have hS : 0 < ∑ τ ∈ Finset.Icc 1 s, η τ :=
    Finset.sum_pos (fun τ hτ => hη τ (Finset.mem_Icc.mp hτ).1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩⟩
  refine ⟨fun k => ?_, ?_⟩
  · unfold QZeroSum19.GK.normalize
    rw [sum_yAfter η ω s hst]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hS.le) (yAfter_nonneg η (fun τ h => (hη τ h).le) ω s k)
  · unfold QZeroSum19.GK.normalize
    rw [sum_yAfter η ω s hst]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, sum_yAfter η ω s hst]
    exact inv_mul_cancel₀ hS.ne'

lemma prob_mono {n m t : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (η : ℕ → ℝ) (E F : SamplePath n m t → Prop)
    (h : ∀ ω, E ω → F ω) : prob A η t E ≤ prob A η t F := by
  unfold prob
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hE : E ω
  · simp [hE, h ω hE]
  · simp only [hE, if_false]
    split_ifs
    · exact pathProb_nonneg A η ω
    · exact le_rfl

end E414

theorem solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (δ ε : ℝ) (hδ : 0 < δ) (hδ3 : δ < 1 / 3) (hε : 0 < ε)
    (hε1 : ε < 1) (t : ℕ) (ht : ⌈16 * Real.log ((n : ℝ) * m / δ) / ε ^ 2⌉₊ ≤ t) :
    1 - δ ≤ prob A (etaFixed ε) t (fun ω =>
      IsEpsOptimalAlice A ε (normalize (xAfter (etaFixed ε) ω t)) ∧
      IsEpsOptimalBob A ε (normalize (yAfter (etaFixed ε) ω t))) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set L := Real.log ((n : ℝ) * m / δ) with hL
  have hnm : (1:ℝ) ≤ (n:ℝ) * m := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hLpos : 0 < L := by
    rw [hL]
    apply Real.log_pos
    rw [lt_div_iff₀ hδ]; linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hT : 16 * L / ε ^ 2 ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast ht)
  have ht1 : 1 ≤ t := by
    have : 0 < 16 * L / ε ^ 2 := by positivity
    have h : (0:ℝ) < t := lt_of_lt_of_le this hT
    exact_mod_cast h
  have hη : ∀ τ, 1 ≤ τ → 0 < etaFixed ε τ ∧ etaFixed ε τ ≤ 1 / 2 := by
    intro τ _; unfold etaFixed; constructor <;> linarith
  have hbad := E414.bad_le hn hm A hA (etaFixed ε) hη δ hδ t t ht1 le_rfl
  have hgood : 1 - δ ≤ prob A (etaFixed ε) t (fun ω => ∀ i j,
      (A *ᵥ normalize (yAfter (etaFixed ε) ω t)) i - (Aᵀ *ᵥ normalize (xAfter (etaFixed ε) ω t)) j ≤
        (Real.log ((n : ℝ) * m / δ) + 3 * ∑ τ ∈ Finset.Icc 1 t, etaFixed ε τ ^ 2) /
          ∑ τ ∈ Finset.Icc 1 t, etaFixed ε τ) := by
    rw [E414.prob_compl]; linarith
  refine hgood.trans (E414.prob_mono A _ _ _ fun ω hω => ?_)
  have hsum1 : ∑ τ ∈ Finset.Icc 1 t, etaFixed ε τ = t * (ε / 4) := by simp [etaFixed]
  have hsum2 : ∑ τ ∈ Finset.Icc 1 t, etaFixed ε τ ^ 2 = t * (ε / 4) ^ 2 := by simp [etaFixed]
  have htpos : (0:ℝ) < t := by exact_mod_cast ht1
  have hbound : (Real.log ((n : ℝ) * m / δ) + 3 * ∑ τ ∈ Finset.Icc 1 t, etaFixed ε τ ^ 2) /
          ∑ τ ∈ Finset.Icc 1 t, etaFixed ε τ ≤ ε := by
    rw [hsum1, hsum2, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε2] at hT
    nlinarith
  exact E414.optimal_of_gap hn hm A _ _ (E414.normalize_mem_x hn _ (fun τ h => (hη τ h).1) ω t ht1 le_rfl)
    (E414.normalize_mem_y hm _ (fun τ h => (hη τ h).1) ω t ht1 le_rfl) _ ε hbound hω
