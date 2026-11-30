-- Prove2me | solution 1 for FourBlockIP.Cor8.lp_unbounded_ip_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:40:23.201738+00:00
-- url     : https://prove2.me/submissions/2683769e-2bf4-4d36-bb50-4dadfc8f9316

import Mathlib

namespace FourBlockIP.Cor8.LPUAux

open Finset

variable {m N : ℕ}

def Ker (A : Matrix (Fin m) (Fin N) ℤ) (v : Fin N → ℝ) : Prop :=
  ∀ i, ∑ j, (A i j : ℝ) * v j = 0

def Conf (x y : Fin N → ℝ) : Prop := ∀ j, x j ≠ 0 → 0 < x j * y j

noncomputable def supp (v : Fin N → ℝ) : Finset (Fin N) := univ.filter (fun j => v j ≠ 0)

def Uniq (A : Matrix (Fin m) (Fin N) ℤ) (v : Fin N → ℝ) : Prop :=
  ∀ x, Ker A x → (∀ j, v j = 0 → x j = 0) → ∃ α : ℝ, ∀ j, x j = α * v j

theorem conf_self (w : Fin N → ℝ) : Conf w w := fun _ h => mul_self_pos.mpr h

theorem conf_trans {x y z : Fin N → ℝ} (h1 : Conf x y) (h2 : Conf y z) : Conf x z := by
  intro j hx
  have a := h1 j hx
  have hy : y j ≠ 0 := by
    intro h; rw [h, mul_zero] at a; exact lt_irrefl _ a
  have b := h2 j hy
  by_contra hc
  push Not at hc
  have : (x j * z j) * (y j * y j) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (mul_self_nonneg _)
  nlinarith [mul_pos a b]

theorem conf_smul {v w x : Fin N → ℝ} (h : Conf v w) {γ : ℝ} (hγ : 0 < γ)
    (hx : ∀ j, x j = γ * v j) : Conf x w := by
  intro j hj
  have hv : v j ≠ 0 := by intro h0; apply hj; rw [hx j, h0, mul_zero]
  rw [hx j, mul_assoc]
  exact mul_pos hγ (h j hv)

theorem ker_sub {A : Matrix (Fin m) (Fin N) ℤ} {v z : Fin N → ℝ} (hv : Ker A v) (hz : Ker A z)
    (t : ℝ) : Ker A (fun j => v j - t * z j) := by
  intro i
  have h1 := hv i
  have h2 := hz i
  simp only [mul_sub, Finset.sum_sub_distrib]
  have : ∑ j, (A i j : ℝ) * (t * z j) = t * ∑ j, (A i j : ℝ) * z j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [this, h1, h2]; ring

theorem reduce (v z : Fin N → ℝ) (hsub : ∀ j, z j ≠ 0 → v j ≠ 0) (hpos : ∃ j, 0 < z j * v j) :
    ∃ t : ℝ, 0 < t ∧ Conf (fun j => v j - t * z j) v ∧ ∃ j1, v j1 ≠ 0 ∧ v j1 - t * z j1 = 0 := by
  classical
  have hPne : (univ.filter (fun j => 0 < z j * v j)).Nonempty := by
    obtain ⟨j, hj⟩ := hpos; exact ⟨j, by simp [hj]⟩
  obtain ⟨j1, hj1P, hmin⟩ := (univ.filter (fun j => 0 < z j * v j)).exists_min_image
    (fun j => v j / z j) hPne
  have hj1 : 0 < z j1 * v j1 := (mem_filter.mp hj1P).2
  have hz1 : z j1 ≠ 0 := by intro h; rw [h, zero_mul] at hj1; exact lt_irrefl _ hj1
  have hv1 : v j1 ≠ 0 := by intro h; rw [h, mul_zero] at hj1; exact lt_irrefl _ hj1
  have htpos : 0 < v j1 / z j1 := by
    have : v j1 / z j1 = (z j1 * v j1) / (z j1 * z j1) := by field_simp
    rw [this]; exact div_pos hj1 (mul_self_pos.mpr hz1)
  refine ⟨v j1 / z j1, htpos, ?_, j1, hv1, ?_⟩
  · intro j hj
    by_cases hzj : z j = 0
    · simp only [hzj, mul_zero, sub_zero] at hj ⊢; exact mul_self_pos.mpr hj
    · have hvj := hsub j hzj
      rcases lt_or_ge 0 (z j * v j) with hp | hn
      · have hle : v j1 / z j1 ≤ v j / z j := hmin j (by simp [hp])
        have h0 : 0 ≤ (v j - v j1 / z j1 * z j) * v j := by
          have : (v j - v j1 / z j1 * z j) * v j = (z j * v j) * (v j / z j - v j1 / z j1) := by
            field_simp; try ring
          rw [this]; exact mul_nonneg hp.le (by linarith)
        rcases h0.lt_or_eq with h | h
        · exact h
        · exact absurd h.symm (mul_ne_zero hj hvj)
      · have hn' : z j * v j < 0 := lt_of_le_of_ne hn (mul_ne_zero hzj hvj)
        have : (v j - v j1 / z j1 * z j) * v j = v j * v j - v j1 / z j1 * (z j * v j) := by ring
        rw [this]
        nlinarith [mul_self_pos.mpr hvj, mul_pos htpos (neg_pos.mpr hn')]
  · rw [div_mul_cancel₀ _ hz1, sub_self]

theorem card_lt {v' v : Fin N → ℝ} (hc : Conf v' v) (j1 : Fin N) (h1 : v j1 ≠ 0) (h2 : v' j1 = 0) :
    (supp v').card < (supp v).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j1, by simp [supp, h1], by simp [supp, h2]⟩
  · intro j hj
    simp only [supp, mem_filter, mem_univ, true_and] at hj ⊢
    have := hc j hj
    intro h; rw [h, mul_zero] at this; exact lt_irrefl _ this

theorem circuit (A : Matrix (Fin m) (Fin N) ℤ) (w : Fin N → ℝ) (hw : Ker A w)
    (hw0 : ∃ j, w j ≠ 0) :
    ∃ v, Ker A v ∧ (∃ j, v j ≠ 0) ∧ Conf v w ∧ Uniq A v := by
  classical
  have hex : ∃ n, ∃ v, Ker A v ∧ (∃ j, v j ≠ 0) ∧ Conf v w ∧ (supp v).card = n :=
    ⟨_, w, hw, hw0, conf_self w, rfl⟩
  obtain ⟨v, hv, hv0, hvc, hvn⟩ := Nat.find_spec hex
  refine ⟨v, hv, hv0, hvc, ?_⟩
  intro x hx hxs
  obtain ⟨j0, hj0⟩ := hv0
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = x j0 / v j0 := ⟨_, rfl⟩
  by_cases hz : ∀ j, x j - β * v j = 0
  · exact ⟨β, fun j => by have := hz j; linarith⟩
  · exfalso
    push Not at hz
    obtain ⟨j, hj⟩ := hz
    have hzsub : ∀ j, x j - β * v j ≠ 0 → v j ≠ 0 := by
      intro j hj hvj; apply hj; rw [hxs j hvj, hvj]; ring
    have hvj := hzsub j hj
    have hzj0 : x j0 - β * v j0 = 0 := by rw [hβ, div_mul_cancel₀ _ hj0, sub_self]
    have hzker : Ker A (fun j => x j - β * v j) := ker_sub hx hv β
    obtain ⟨z', hz'ker, hz'sub, hz'pos, hz'j0⟩ : ∃ z' : Fin N → ℝ, Ker A z' ∧
        (∀ j, z' j ≠ 0 → v j ≠ 0) ∧ (∃ j, 0 < z' j * v j) ∧ z' j0 = 0 := by
      rcases lt_or_gt_of_ne (mul_ne_zero hj hvj) with h | h
      · refine ⟨fun j => 0 - 1 * (x j - β * v j), ?_, ?_, ⟨j, by show 0 < (0 - 1 * (x j - β * v j)) * v j; nlinarith⟩, ?_⟩
        · have := ker_sub (A := A) (v := fun _ => 0) (fun i => by simp) hzker 1
          exact this
        · intro j' hj'; apply hzsub j'; intro h'; apply hj'; simp only; rw [h']; ring
        · simp only; rw [hzj0]; ring
      · exact ⟨_, hzker, hzsub, ⟨j, h⟩, hzj0⟩
    obtain ⟨t, _, hconf, j1, hj1, hj1'⟩ := reduce v z' hz'sub hz'pos
    have hlt := card_lt hconf j1 hj1 hj1'
    have hmin := Nat.find_min hex (by rw [← hvn]; exact hlt)
    apply hmin
    refine ⟨_, ker_sub hv hz'ker t, ⟨j0, ?_⟩, conf_trans hconf hvc, rfl⟩
    show v j0 - t * z' j0 ≠ 0; rw [hz'j0, mul_zero, sub_zero]; exact hj0

theorem rational (A : Matrix (Fin m) (Fin N) ℤ) (v : Fin N → ℝ) (hv : Ker A v)
    (hv0 : ∃ j, v j ≠ 0) (hU : Uniq A v) :
    ∃ e : Fin N → ℤ, (∀ i, ∑ j, A i j * e j = 0) ∧
      ∃ α : ℝ, α ≠ 0 ∧ ∀ j, (e j : ℝ) = α * v j := by
  classical
  obtain ⟨j0, hj0⟩ := hv0
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℚ ℝ, f 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℚ (1 : ℝ)).mp h)
  let φ : ℝ →ₗ[ℚ] ℚ := (f 1)⁻¹ • f
  have hφ1 : φ 1 = 1 := by simp [φ, hf]
  let q : Fin N → ℚ := fun j => φ (v j / v j0)
  have hq0 : ∀ i, ∑ j, (A i j : ℚ) * q j = 0 := by
    intro i
    have h1 : ∑ j, (A i j : ℚ) * q j = φ (∑ j, (A i j : ℝ) * (v j / v j0)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (A i j : ℝ) * (v j / v j0) = (A i j : ℚ) • (v j / v j0) by
        rw [Rat.smul_def]; push_cast; ring, map_smul, smul_eq_mul]
    have h2 : ∑ j, (A i j : ℝ) * (v j / v j0) = (∑ j, (A i j : ℝ) * v j) / v j0 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [h1, h2, hv i, zero_div, map_zero]
  have hxker : Ker A (fun j => (q j : ℝ)) := by
    intro i
    have := congrArg (fun r : ℚ => (r : ℝ)) (hq0 i)
    push_cast at this; exact this
  have hxs : ∀ j, v j = 0 → (q j : ℝ) = 0 := by intro j h; simp [q, h]
  obtain ⟨α, hα⟩ := hU _ hxker hxs
  have hqj0 : q j0 = 1 := by simp only [q]; rw [div_self hj0, hφ1]
  have hα0 : α ≠ 0 := by
    intro h; have := hα j0; rw [hqj0, h] at this; simp at this
  obtain ⟨D, hDpos, hD⟩ : ∃ D : ℕ, 0 < D ∧ ∀ j, ∃ n : ℤ, (n : ℚ) = q j * D := by
    refine ⟨∏ j, (q j).den, Finset.prod_pos (fun j _ => (q j).den_pos), fun j => ?_⟩
    obtain ⟨k, hk⟩ : (q j).den ∣ ∏ j, (q j).den := Finset.dvd_prod_of_mem _ (mem_univ j)
    refine ⟨(q j).num * k, ?_⟩
    rw [hk]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
  choose e he using hD
  refine ⟨e, ?_, D * α, mul_ne_zero (by exact_mod_cast hDpos.ne') hα0, fun j => ?_⟩
  · intro i
    have : ((∑ j, A i j * e j : ℤ) : ℚ) = 0 := by
      push_cast
      simp_rw [he]
      calc ∑ j, (A i j : ℚ) * (q j * D) = (∑ j, (A i j : ℚ) * q j) * D := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_; ring
        _ = 0 := by rw [hq0 i, zero_mul]
    exact_mod_cast this
  · have := congrArg (fun r : ℚ => (r : ℝ)) (he j)
    push_cast at this
    rw [this, hα j]; ring

open Classical in
noncomputable def gen (A : Matrix (Fin m) (Fin N) ℤ) (p : Finset (Fin N) × Bool) : Fin N → ℤ :=
  if h : ∃ e : Fin N → ℤ, (∀ i, ∑ j, A i j * e j = 0) ∧ ∀ j, (e j ≠ 0 ↔ j ∈ p.1) then
    (if p.2 then h.choose else -h.choose) else 0

theorem gen_eq (A : Matrix (Fin m) (Fin N) ℤ) (S : Finset (Fin N))
    (h : ∃ e : Fin N → ℤ, (∀ i, ∑ j, A i j * e j = 0) ∧ ∀ j, (e j ≠ 0 ↔ j ∈ S)) (b : Bool) :
    gen A (S, b) = if b then h.choose else -h.choose := by
  unfold gen; rw [dif_pos h]

theorem gen_ker (A : Matrix (Fin m) (Fin N) ℤ) (p : Finset (Fin N) × Bool) :
    ∀ i, ∑ j, A i j * gen A p j = 0 := by
  intro i
  unfold gen
  split_ifs with h h2
  · exact h.choose_spec.1 i
  · have := h.choose_spec.1 i
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, this, neg_zero]
  · simp

theorem gen_ker' (A : Matrix (Fin m) (Fin N) ℤ) (p : Finset (Fin N) × Bool) :
    Ker A (fun j => (gen A p j : ℝ)) := by
  intro i
  have := gen_ker A p i
  beta_reduce
  exact_mod_cast this

theorem key (A : Matrix (Fin m) (Fin N) ℤ) (w : Fin N → ℝ) (hw : Ker A w)
    (hw0 : ∃ j, w j ≠ 0) :
    ∃ p, (∃ j, gen A p j ≠ 0) ∧ Conf (fun j => (gen A p j : ℝ)) w := by
  classical
  obtain ⟨v, hv, hv0, hvc, hU⟩ := circuit A w hw hw0
  obtain ⟨e0, he0, α, hα, he0v⟩ := rational A v hv hv0 hU
  let S : Finset (Fin N) := univ.filter (fun j => v j ≠ 0)
  have h : ∃ e : Fin N → ℤ, (∀ i, ∑ j, A i j * e j = 0) ∧ ∀ j, (e j ≠ 0 ↔ j ∈ S) := by
    refine ⟨e0, he0, fun j => ?_⟩
    simp only [S, mem_filter, mem_univ, true_and]
    have := he0v j
    constructor
    · intro h1 h2; apply h1
      have : (e0 j : ℝ) = 0 := by rw [this, h2, mul_zero]
      exact_mod_cast this
    · intro h1 h2; rw [h2] at this; simp at this
      rcases this.symm with h3 | h3
      · exact h1 h3
      · exact hα h3
  have he1 := h.choose_spec
  have he1ker : Ker A (fun j => (h.choose j : ℝ)) := by
    intro i; have := he1.1 i; beta_reduce; exact_mod_cast this
  obtain ⟨β, hβ⟩ := hU _ he1ker (fun j hj => by
      have : h.choose j = 0 := by
        by_contra hne
        have := (he1.2 j).mp hne
        simp only [S, mem_filter, mem_univ, true_and] at this
        exact this hj
      simp [this])
  obtain ⟨j0, hj0⟩ := hv0
  have hj0S : h.choose j0 ≠ 0 := (he1.2 j0).mpr (by simp [S, hj0])
  have hβ0 : β ≠ 0 := by
    intro hb
    apply hj0S
    have := hβ j0; rw [hb, zero_mul] at this; exact_mod_cast this
  rcases lt_or_gt_of_ne hβ0 with hneg | hpos
  · refine ⟨(S, false), ⟨j0, ?_⟩, conf_smul hvc (neg_pos.mpr hneg) (fun j => ?_)⟩
    · rw [gen_eq A S h]; simpa using hj0S
    · rw [gen_eq A S h]; simp only [Bool.false_eq_true, if_false, Pi.neg_apply, Int.cast_neg]
      rw [hβ j]; ring
  · refine ⟨(S, true), ⟨j0, ?_⟩, conf_smul hvc hpos (fun j => ?_)⟩
    · rw [gen_eq A S h]; simpa using hj0S
    · rw [gen_eq A S h]; simp only [if_true]
      rw [hβ j]

theorem decomp (A : Matrix (Fin m) (Fin N) ℤ) : ∀ n, ∀ w : Fin N → ℝ, Ker A w →
    (supp w).card = n →
    ∃ μ : (Finset (Fin N) × Bool) → ℝ, (∀ p, 0 ≤ μ p) ∧
      (∀ p, 0 < μ p → Conf (fun j => (gen A p j : ℝ)) w) ∧
      ∀ j, w j = ∑ p, μ p * gen A p j := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn
  by_cases hw0 : ∃ j, w j ≠ 0
  · obtain ⟨p, ⟨j, hj⟩, hc⟩ := key A w hw hw0
    obtain ⟨t, ht, hconf, j1, hj1, hj1'⟩ := reduce w (fun j => (gen A p j : ℝ))
      (fun j hj => by
        have := hc j hj; intro h; rw [h, mul_zero] at this; exact lt_irrefl _ this)
      ⟨j, hc j (by beta_reduce; exact_mod_cast hj)⟩
    have hlt := card_lt hconf j1 hj1 hj1'
    obtain ⟨μ, hμ0, hμc, hμ⟩ := ih _ (hn ▸ hlt) _ (ker_sub hw (gen_ker' A p) t) rfl
    refine ⟨fun p' => μ p' + if p' = p then t else 0, ?_, ?_, ?_⟩
    · intro p'; have := hμ0 p'; show 0 ≤ μ p' + if p' = p then t else 0; split_ifs <;> linarith
    · intro p' hp'
      by_cases hpp : p' = p
      · subst hpp; exact hc
      · simp only [hpp, if_false, add_zero] at hp'; exact conf_trans (hμc p' hp') hconf
    · intro j'
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [← hμ j']; ring
  · push Not at hw0
    exact ⟨fun _ => 0, fun _ => le_rfl, fun p h => absurd h (lt_irrefl _),
      fun j => by simp [hw0 j]⟩

theorem scal (μ g w : ℝ) (hμ : 0 ≤ μ) (hg : 1 ≤ |g|) (hgw : 0 < g * w)
    (h : μ * (g * w) ≤ w * w) : μ ≤ |w| := by
  have hw : 0 < |w| := abs_pos.mpr (by rintro rfl; simp at hgw)
  have h1 : g * w = |g| * |w| := by rw [← abs_mul, abs_of_pos hgw]
  have h2 : w * w = |w| * |w| := (abs_mul_abs_self w).symm
  rw [h1, h2] at h
  have h3 : μ * |w| ≤ μ * (|g| * |w|) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hw.le hg) hμ
  exact le_of_mul_le_mul_right (h3.trans h) hw

theorem term_bound (A : Matrix (Fin m) (Fin N) ℤ) (l u : Fin N → Option ℤ) (c : Fin N → ℝ)
    (x0 : Fin N → ℤ) (y : Fin N → ℝ)
    (hyl : ∀ j a, l j = some a → (a : ℝ) ≤ y j) (hyu : ∀ j a, u j = some a → y j ≤ a)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hBl : ∀ j a, l j = some a → (x0 j : ℝ) - a ≤ B) (hBu : ∀ j a, u j = some a → (a : ℝ) - x0 j ≤ B)
    (hno : ∀ d : Fin N → ℤ, (∀ i, ∑ j, A i j * d j = 0) → (∀ j a, l j = some a → 0 ≤ d j) →
      (∀ j a, u j = some a → d j ≤ 0) → 0 ≤ ∑ j, c j * (d j : ℝ))
    (μ : (Finset (Fin N) × Bool) → ℝ) (hμ0 : ∀ p, 0 ≤ μ p)
    (hμc : ∀ p, 0 < μ p → Conf (fun j => (gen A p j : ℝ)) (fun j => y j - x0 j))
    (hμ : ∀ j, y j - x0 j = ∑ p, μ p * gen A p j) (p : Finset (Fin N) × Bool) :
    -(B * |∑ j, c j * (gen A p j : ℝ)|) ≤ μ p * ∑ j, c j * (gen A p j : ℝ) := by
  rcases (hμ0 p).lt_or_eq with hpos | hzero
  · -- bound on μ p from a violated coordinate
    have hbound : ∀ j, gen A p j ≠ 0 → μ p ≤ |y j - x0 j| := by
      intro j hj
      have hc := hμc p hpos j (by beta_reduce; exact_mod_cast hj)
      simp only at hc
      refine scal (μ p) (gen A p j) (y j - x0 j) (hμ0 p) ?_ hc ?_
      · have : (1 : ℤ) ≤ |gen A p j| := Int.one_le_abs hj
        have h2 : ((1 : ℤ) : ℝ) ≤ ((|gen A p j| : ℤ) : ℝ) := by exact_mod_cast this
        simpa using h2
      · have hsum : (y j - x0 j) * (y j - x0 j) =
            ∑ p', μ p' * ((gen A p' j : ℝ) * (y j - x0 j)) := by
          have : ∑ p', μ p' * ((gen A p' j : ℝ) * (y j - x0 j)) =
              (∑ p', μ p' * (gen A p' j : ℝ)) * (y j - x0 j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p' _ => ?_; ring
          rw [this, ← hμ j]
        rw [hsum]
        refine Finset.single_le_sum (f := fun p' => μ p' * ((gen A p' j : ℝ) * (y j - x0 j)))
          (fun p' _ => ?_) (Finset.mem_univ p)
        rcases (hμ0 p').lt_or_eq with h' | h'
        · by_cases hg : (gen A p' j : ℝ) = 0
          · simp [hg]
          · exact mul_nonneg h'.le (hμc p' h' j hg).le
        · rw [← h', zero_mul]
    by_cases hK : (∀ j a, l j = some a → 0 ≤ gen A p j) ∧ (∀ j a, u j = some a → gen A p j ≤ 0)
    · have := hno (gen A p) (gen_ker A p) hK.1 hK.2
      have : 0 ≤ μ p * ∑ j, c j * (gen A p j : ℝ) := mul_nonneg (hμ0 p) this
      nlinarith [abs_nonneg (∑ j, c j * (gen A p j : ℝ))]
    · have hμB : μ p ≤ B := by
        rw [not_and_or] at hK
        push Not at hK
        rcases hK with ⟨j, a, ha, hneg⟩ | ⟨j, a, ha, hposj⟩
        · have h1 := hbound j hneg.ne
          have hc := hμc p hpos j (by beta_reduce; exact_mod_cast hneg.ne)
          simp only at hc
          have hg : (gen A p j : ℝ) < 0 := by exact_mod_cast hneg
          have hw : y j - x0 j < 0 := by
            by_contra hh; push Not at hh; nlinarith
          rw [abs_of_neg hw] at h1
          have := hyl j a ha
          have := hBl j a ha
          linarith
        · have h1 := hbound j hposj.ne'
          have hc := hμc p hpos j (by beta_reduce; exact_mod_cast hposj.ne')
          simp only at hc
          have hg : (0 : ℝ) < gen A p j := by exact_mod_cast hposj
          have hw : 0 < y j - x0 j := by
            by_contra hh; push Not at hh; nlinarith
          rw [abs_of_pos hw] at h1
          have := hyu j a ha
          have := hBu j a ha
          linarith
      have h1 := neg_abs_le (∑ j, c j * (gen A p j : ℝ))
      have h2 : μ p * (-|∑ j, c j * (gen A p j : ℝ)|) ≤ μ p * ∑ j, c j * (gen A p j : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (hμ0 p)
      have h3 : B * (-|∑ j, c j * (gen A p j : ℝ)|) ≤ μ p * (-|∑ j, c j * (gen A p j : ℝ)|) :=
        mul_le_mul_of_nonpos_right hμB (neg_nonpos.mpr (abs_nonneg _))
      linarith
  · rw [← hzero, zero_mul]
    exact neg_nonpos.mpr (mul_nonneg hB0 (abs_nonneg _))

end FourBlockIP.Cor8.LPUAux

open FourBlockIP.Cor8.LPUAux in
theorem solution {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℤ) (b : Fin m → ℤ)
    (l u : Fin N → Option ℤ) (c : Fin N → ℝ)
    (hunb : ∀ M : ℝ, ∃ y : Fin N → ℝ, (∀ i, ∑ j, (A i j : ℝ) * y j = b i) ∧
      (∀ j a, l j = some a → (a : ℝ) ≤ y j) ∧ (∀ j a, u j = some a → y j ≤ a) ∧
      ∑ j, c j * y j < M)
    (hfeas : ∃ x : Fin N → ℤ, (∀ i, ∑ j, A i j * x j = b i) ∧
      (∀ j a, l j = some a → a ≤ x j) ∧ (∀ j a, u j = some a → x j ≤ a)) :
    ∀ M : ℝ, ∃ x : Fin N → ℤ, (∀ i, ∑ j, A i j * x j = b i) ∧
      (∀ j a, l j = some a → a ≤ x j) ∧ (∀ j a, u j = some a → x j ≤ a) ∧
      ∑ j, c j * (x j : ℝ) < M := by
  classical
  obtain ⟨x0, hx0A, hx0l, hx0u⟩ := hfeas
  have hd : ∃ d : Fin N → ℤ, (∀ i, ∑ j, A i j * d j = 0) ∧ (∀ j a, l j = some a → 0 ≤ d j) ∧
      (∀ j a, u j = some a → d j ≤ 0) ∧ ∑ j, c j * (d j : ℝ) < 0 := by
    by_contra hno
    push Not at hno
    let F : Fin N → ℝ := fun j => |(l j).elim 0 (fun a => (x0 j : ℝ) - a)| +
      |(u j).elim 0 (fun a => (a : ℝ) - x0 j)|
    have hF0 : ∀ j, 0 ≤ F j := fun j => add_nonneg (abs_nonneg _) (abs_nonneg _)
    let B : ℝ := ∑ j, F j
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => hF0 j
    have hFB : ∀ j, F j ≤ B := fun j =>
      Finset.single_le_sum (f := F) (fun j _ => hF0 j) (Finset.mem_univ j)
    have hBl : ∀ j a, l j = some a → (x0 j : ℝ) - a ≤ B := by
      intro j a ha
      have h1 := hFB j
      simp only [F, ha, Option.elim_some] at h1
      have := le_abs_self ((x0 j : ℝ) - a)
      have := abs_nonneg ((u j).elim 0 (fun a => (a : ℝ) - x0 j))
      linarith
    have hBu : ∀ j a, u j = some a → (a : ℝ) - x0 j ≤ B := by
      intro j a ha
      have h1 := hFB j
      simp only [F, ha, Option.elim_some] at h1
      have := le_abs_self ((a : ℝ) - x0 j)
      have := abs_nonneg ((l j).elim 0 (fun a => (x0 j : ℝ) - a))
      linarith
    let C : ℝ := ∑ p, |∑ j, c j * (gen A p j : ℝ)|
    obtain ⟨y, hyA, hyl, hyu, hyc⟩ := hunb (∑ j, c j * (x0 j : ℝ) - B * C - 1)
    have hw : Ker A (fun j => y j - x0 j) := by
      intro i
      have h1 := hyA i
      have h2 : ∑ j, (A i j : ℝ) * (x0 j : ℝ) = b i := by exact_mod_cast hx0A i
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [h1, h2, sub_self]
    obtain ⟨μ, hμ0, hμc, hμ⟩ := decomp A _ _ hw rfl
    have hcw : ∑ j, c j * (y j - x0 j) = ∑ p, μ p * ∑ j, c j * (gen A p j : ℝ) := by
      simp_rw [hμ, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hterm := term_bound A l u c x0 y hyl hyu B hB0 hBl hBu hno μ hμ0 hμc hμ
    have hlow : -(B * C) ≤ ∑ j, c j * (y j - x0 j) := by
      rw [hcw]
      have : -(B * C) = ∑ p, -(B * |∑ j, c j * (gen A p j : ℝ)|) := by
        simp only [C, Finset.mul_sum, Finset.sum_neg_distrib]
      rw [this]
      exact Finset.sum_le_sum fun p _ => hterm p
    have hsplit : ∑ j, c j * (y j - x0 j) = ∑ j, c j * y j - ∑ j, c j * (x0 j : ℝ) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  obtain ⟨d, hdA, hdl, hdu, hdc⟩ := hd
  intro M
  have hs : 0 < -(∑ j, c j * (d j : ℝ)) := neg_pos.mpr hdc
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑ j, c j * (x0 j : ℝ) - M) / (-(∑ j, c j * (d j : ℝ))))
  rw [div_lt_iff₀ hs] at hn
  refine ⟨fun j => x0 j + n * d j, ?_, ?_, ?_, ?_⟩
  · intro i
    have h1 : ∑ j, A i j * (n * d j) = n * ∑ j, A i j * d j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    simp only [mul_add, Finset.sum_add_distrib]
    rw [h1, hdA i, hx0A i]; ring
  · intro j a ha
    have h1 := hx0l j a ha
    have h2 := hdl j a ha
    have : (0 : ℤ) ≤ n * d j := mul_nonneg (by positivity) h2
    simp only; linarith
  · intro j a ha
    have h1 := hx0u j a ha
    have h2 := hdu j a ha
    have : (n : ℤ) * d j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
    simp only; linarith
  · have h1 : ∑ j, c j * ((x0 j + n * d j : ℤ) : ℝ) =
        ∑ j, c j * (x0 j : ℝ) + n * ∑ j, c j * (d j : ℝ) := by
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [h1]; linarith
