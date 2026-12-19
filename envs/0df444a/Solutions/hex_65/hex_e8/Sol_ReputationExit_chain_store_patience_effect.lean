-- Prove2me | solution 1 for ReputationExit.chain_store_patience_effect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:02:50.343386+00:00
-- url     : https://prove2.me/submissions/96994868-d956-4e6c-be3e-1c6620187701

import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
import Definitions.hex_79.hex_27.Def_ReputationExit_Model
import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore

set_option autoImplicit false



open Set Filter Topology

namespace ReputationExit.PatienceAux

/-- `ψ_{d,d'}(y) = log((1-dy)/(1-d'y))`. -/
noncomputable def psi (d d' y : ℝ) : ℝ := Real.log ((1 - d * y) / (1 - d' * y))

lemma psi_sub_lower {ξ d d' y₁ y₂ : ℝ} (hξ : 0 < ξ) (hd : 0 < d) (hdd : d < d') (hd' : d' < 1)
    (hy₁ : 0 ≤ y₁) (hy₁' : y₁ ≤ 1 - ξ) (hy₂ : 0 ≤ y₂) (hy₂' : y₂ ≤ 1 - ξ) (h12 : y₁ ≤ y₂) :
    (d' - d) * (y₂ - y₁) ≤ psi d d' y₂ - psi d d' y₁ := by
  have a1 : 0 < 1 - d * y₁ := by nlinarith
  have a2 : 0 < 1 - d * y₂ := by nlinarith
  have b1 : 0 < 1 - d' * y₁ := by nlinarith
  have b2 : 0 < 1 - d' * y₂ := by nlinarith
  unfold psi
  rw [← Real.log_div (by positivity) (by positivity)]
  set Q := (1 - d * y₂) / (1 - d' * y₂) / ((1 - d * y₁) / (1 - d' * y₁)) with hQ
  have hQpos : 0 < Q := by positivity
  have key : 1 - 1 / Q = (d' - d) * (y₂ - y₁) / ((1 - d * y₂) * (1 - d' * y₁)) := by
    have e : (d' - d) * (y₂ - y₁) = (1 - d * y₂) * (1 - d' * y₁) - (1 - d' * y₂) * (1 - d * y₁) := by
      ring
    rw [e, hQ]
    generalize 1 - d * y₂ = A2 at *
    generalize 1 - d * y₁ = A1 at *
    generalize 1 - d' * y₂ = B2 at *
    generalize 1 - d' * y₁ = B1 at *
    field_simp
  have hlog : 1 - 1 / Q ≤ Real.log Q := by
    have := Real.add_one_le_exp (-Real.log Q)
    rw [Real.exp_neg, Real.exp_log hQpos] at this
    have : 1 / Q = Q⁻¹ := one_div Q
    linarith
  rw [key] at hlog
  refine le_trans ?_ hlog
  have hnum : 0 ≤ (d' - d) * (y₂ - y₁) := mul_nonneg (by linarith) (by linarith)
  have hden : (1 - d * y₂) * (1 - d' * y₁) ≤ 1 := by
    have : 1 - d * y₂ ≤ 1 := by nlinarith
    have : 1 - d' * y₁ ≤ 1 := by nlinarith
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma psi_sub_upper {ξ d d' y₁ y₂ : ℝ} (hξ : 0 < ξ) (hd : 0 < d) (hdd : d < d') (hd' : d' < 1)
    (hy₁ : 0 ≤ y₁) (hy₁' : y₁ ≤ 1 - ξ) (hy₂ : 0 ≤ y₂) (hy₂' : y₂ ≤ 1 - ξ) (h12 : y₁ ≤ y₂) :
    psi d d' y₂ - psi d d' y₁ ≤ (d' - d) * (y₂ - y₁) / ξ ^ 2 := by
  have a1 : 0 < 1 - d * y₁ := by nlinarith
  have a2 : 0 < 1 - d * y₂ := by nlinarith
  have b1 : 0 < 1 - d' * y₁ := by nlinarith
  have b2 : 0 < 1 - d' * y₂ := by nlinarith
  unfold psi
  rw [← Real.log_div (by positivity) (by positivity)]
  set Q := (1 - d * y₂) / (1 - d' * y₂) / ((1 - d * y₁) / (1 - d' * y₁)) with hQ
  have hQpos : 0 < Q := by positivity
  have key : Q - 1 = (d' - d) * (y₂ - y₁) / ((1 - d' * y₂) * (1 - d * y₁)) := by
    have e : (d' - d) * (y₂ - y₁) = (1 - d * y₂) * (1 - d' * y₁) - (1 - d' * y₂) * (1 - d * y₁) := by
      ring
    rw [e, hQ]
    generalize 1 - d * y₂ = A2 at *
    generalize 1 - d * y₁ = A1 at *
    generalize 1 - d' * y₂ = B2 at *
    generalize 1 - d' * y₁ = B1 at *
    field_simp
  have hlog : Real.log Q ≤ Q - 1 := Real.log_le_sub_one_of_pos hQpos
  rw [key] at hlog
  refine le_trans hlog ?_
  have hnum : 0 ≤ (d' - d) * (y₂ - y₁) := mul_nonneg (by linarith) (by linarith)
  have hden : ξ ^ 2 ≤ (1 - d' * y₂) * (1 - d * y₁) := by
    have e1 : ξ ≤ 1 - d' * y₂ := by nlinarith
    have e2 : ξ ≤ 1 - d * y₁ := by nlinarith
    have : ξ ^ 2 = ξ * ξ := by ring
    rw [this]; exact mul_le_mul e1 e2 hξ.le (by linarith)
  exact div_le_div_of_nonneg_left hnum (by positivity) hden

section Env
variable {R Y : Type*} (E : Env R Y) (ξ : ℝ) (a : ℝ → E.C → R)

/-- Standing bounds used: survival in `[0, 1-ξ]`, survival-weighted payoff nonnegative,
and `a δ c` a minimizing Nash reply. -/
structure Hyp : Prop where
  hξ : 0 < ξ
  surv_nonneg : ∀ r c, 0 ≤ E.surv r c
  surv_le : ∀ r c, E.surv r c ≤ 1 - ξ
  pay_nonneg : ∀ r c, 0 ≤ E.pay r c
  mem : ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ c, a δ c ∈ E.resp (PMF.pure c)
  min : ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ c, ∀ r ∈ E.resp (PMF.pure c),
    E.repeatedValue δ (a δ c) c ≤ E.repeatedValue δ r c

variable {E ξ a}

/-- `w c δ`: the repeated value of the minimizing reply. -/
noncomputable def w (c : E.C) (δ : ℝ) : ℝ := E.repeatedValue δ (a δ c) c
/-- `F c δ = f*_δ(c)`. -/
noncomputable def F (c : E.C) (δ : ℝ) : ℝ := E.surv (a δ c) c

lemma one_sub_pos (H : Hyp E ξ a) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (r : R) (c : E.C) :
    ξ ≤ 1 - δ * E.surv r c := by
  have h0 := H.surv_nonneg r c
  have h1 := H.surv_le r c
  nlinarith [hδ.1, hδ.2]

lemma lowerResp_eq (H : Hyp E ξ a) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (c : E.C) :
    E.lowerResp δ c = w (a := a) c δ := by
  unfold Env.lowerResp w
  apply IsLeast.csInf_eq
  refine ⟨⟨a δ c, H.mem δ hδ c, rfl⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact H.min δ hδ c r hr

lemma w_nonneg (H : Hyp E ξ a) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (c : E.C) :
    0 ≤ w (a := a) c δ := by
  unfold w Env.repeatedValue
  exact div_nonneg (H.pay_nonneg _ _) (le_trans H.hξ.le (one_sub_pos H hδ _ _))

lemma w_mul (H : Hyp E ξ a) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (c : E.C) :
    w (a := a) c δ * (1 - δ * F (a := a) c δ) = E.pay (a δ c) c := by
  unfold w F Env.repeatedValue
  have := lt_of_lt_of_le H.hξ (one_sub_pos H hδ (a δ c) c)
  field_simp

lemma two_point_i (H : Hyp E ξ a) {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1)
    (c : E.C) : w (a := a) c d * (1 - d * F (a := a) c d') ≤ w (a := a) c d' * (1 - d' * F (a := a) c d') := by
  rw [w_mul H hd' c]
  have hpos := lt_of_lt_of_le H.hξ (one_sub_pos H hd (a d' c) c)
  have := H.min d hd c (a d' c) (H.mem d' hd' c)
  unfold w F
  unfold Env.repeatedValue at this ⊢
  rwa [le_div_iff₀ hpos] at this

lemma two_point_ii (H : Hyp E ξ a) {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1)
    (c : E.C) : w (a := a) c d' * (1 - d' * F (a := a) c d) ≤ w (a := a) c d * (1 - d * F (a := a) c d) :=
  two_point_i H hd' hd c

lemma pos_of_pos (H : Hyp E ξ a) {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1)
    (c : E.C) (h : 0 < w (a := a) c d) : 0 < w (a := a) c d' := by
  have h1 := two_point_i H hd hd' c
  have e1 := lt_of_lt_of_le H.hξ (one_sub_pos H hd (a d' c) c)
  have e2 := lt_of_lt_of_le H.hξ (one_sub_pos H hd' (a d' c) c)
  have : 0 < w (a := a) c d * (1 - d * F (a := a) c d') := mul_pos h e1
  by_contra hc
  push Not at hc
  have := mul_nonpos_of_nonpos_of_nonneg hc e2.le
  unfold F at *
  linarith

lemma F_anti (H : Hyp E ξ a) {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1)
    (hlt : d < d') (c : E.C) (h : 0 < w (a := a) c d) : F (a := a) c d' ≤ F (a := a) c d := by
  have h' := pos_of_pos H hd hd' c h
  have h1 := two_point_i H hd hd' c
  have h2 := two_point_ii H hd hd' c
  have m := mul_le_mul h1 h2 (by
      have := lt_of_lt_of_le H.hξ (one_sub_pos H hd' (a d c) c)
      exact mul_nonneg h'.le this.le) (by
      have := lt_of_lt_of_le H.hξ (one_sub_pos H hd' (a d' c) c)
      exact mul_nonneg h'.le this.le)
  have hww : 0 < w (a := a) c d * w (a := a) c d' := mul_pos h h'
  have key : (w (a := a) c d * w (a := a) c d') * ((1 - d * F (a := a) c d') * (1 - d' * F (a := a) c d)) ≤
      (w (a := a) c d * w (a := a) c d') * ((1 - d' * F (a := a) c d') * (1 - d * F (a := a) c d)) := by
    nlinarith [m]
  have key2 := le_of_mul_le_mul_left key hww
  nlinarith

lemma F_mem (H : Hyp E ξ a) (c : E.C) (δ : ℝ) : 0 ≤ F (a := a) c δ ∧ F (a := a) c δ ≤ 1 - ξ :=
  ⟨H.surv_nonneg _ _, H.surv_le _ _⟩

lemma log_step_lower (H : Hyp E ξ a) {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hd' : d' ∈ Ioo (0 : ℝ) 1) (c : E.C) (h : 0 < w (a := a) c d) :
    psi d d' (F (a := a) c d') ≤ Real.log (w (a := a) c d') - Real.log (w (a := a) c d) := by
  have h' := pos_of_pos H hd hd' c h
  have h1 := two_point_i H hd hd' c
  have e1 := lt_of_lt_of_le H.hξ (one_sub_pos H hd (a d' c) c)
  have e2 := lt_of_lt_of_le H.hξ (one_sub_pos H hd' (a d' c) c)
  unfold F at *
  set y := E.surv (a d' c) c
  have hle : w (a := a) c d * ((1 - d * y) / (1 - d' * y)) ≤ w (a := a) c d' := by
    rw [mul_div_assoc', div_le_iff₀ e2]; exact h1
  have := Real.log_le_log (by positivity) hle
  rw [Real.log_mul h.ne' (div_pos e1 e2).ne'] at this
  unfold psi
  linarith

lemma log_step_upper (H : Hyp E ξ a) {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1)
    (hd' : d' ∈ Ioo (0 : ℝ) 1) (c : E.C) (h : 0 < w (a := a) c d) :
    Real.log (w (a := a) c d') - Real.log (w (a := a) c d) ≤ psi d d' (F (a := a) c d) := by
  have h' := pos_of_pos H hd hd' c h
  have h2 := two_point_ii H hd hd' c
  have e1 := lt_of_lt_of_le H.hξ (one_sub_pos H hd (a d c) c)
  have e2 := lt_of_lt_of_le H.hξ (one_sub_pos H hd' (a d c) c)
  unfold F at *
  set y := E.surv (a d c) c
  have hle : w (a := a) c d' ≤ w (a := a) c d * ((1 - d * y) / (1 - d' * y)) := by
    rw [mul_div_assoc', le_div_iff₀ e2]; exact h2
  have := Real.log_le_log h' hle
  rw [Real.log_mul h.ne' (div_pos e1 e2).ne'] at this
  unfold psi
  linarith

/-- `D(δ) = log w_s(δ) - log w_t(δ)`. -/
noncomputable def D (s t : E.C) (δ : ℝ) : ℝ :=
  Real.log (w (a := a) s δ) - Real.log (w (a := a) t δ)

lemma D_step (H : Hyp E ξ a) {s t : E.C} (hFst : ∀ x ∈ Ioo (0 : ℝ) 1, F (a := a) t x ≤ F (a := a) s x)
    (hs0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) s x) (ht0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) t x)
    {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1) (hlt : d < d') :
    (d' - d) * (F (a := a) s d' - F (a := a) t d') -
        (d' - d) * (F (a := a) t d - F (a := a) t d') / ξ ^ 2 ≤
      D (a := a) s t d' - D (a := a) s t d := by
  have l1 := log_step_lower H hd hd' s (hs0 d hd)
  have l2 := log_step_upper H hd hd' t (ht0 d hd)
  have hanti := F_anti H hd hd' hlt t (ht0 d hd)
  obtain ⟨a1, a2⟩ := F_mem H s d'
  obtain ⟨b1, b2⟩ := F_mem H t d'
  obtain ⟨c1, c2⟩ := F_mem H t d
  have p1 := psi_sub_lower H.hξ hd.1 hlt hd'.2 b1 b2 a1 a2 (hFst d' hd')
  have p2 := psi_sub_upper H.hξ hd.1 hlt hd'.2 b1 b2 c1 c2 hanti
  unfold D
  linarith

lemma D_partition (H : Hyp E ξ a) {s t : E.C}
    (hFst : ∀ x ∈ Ioo (0 : ℝ) 1, F (a := a) t x ≤ F (a := a) s x)
    (hs0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) s x) (ht0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) t x)
    {δ₁ δ₂ : ℝ} (h₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (h₂ : δ₂ ∈ Ioo (0 : ℝ) 1) (hlt : δ₁ < δ₂) (m : ℝ)
    (hm : ∀ x ∈ Ioc δ₁ δ₂, m ≤ F (a := a) s x - F (a := a) t x) :
    (δ₂ - δ₁) * m ≤ D (a := a) s t δ₂ - D (a := a) s t δ₁ := by
  have hξ := H.hξ
  -- for every `N ≥ 1` the defect is at most `(δ₂ - δ₁)/(N ξ²)`
  have main : ∀ N : ℕ, 0 < N →
      (δ₂ - δ₁) * m - (δ₂ - δ₁) / N / ξ ^ 2 ≤ D (a := a) s t δ₂ - D (a := a) s t δ₁ := by
    intro N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    set h := (δ₂ - δ₁) / N with hh
    have hpos : 0 < h := div_pos (by linarith) hNr
    let x : ℕ → ℝ := fun j => δ₁ + j * h
    have hx0 : x 0 = δ₁ := by simp [x]
    have hxN : x N = δ₂ := by simp only [x, hh]; field_simp; ring
    have hxmem : ∀ j ≤ N, x j ∈ Ioo (0 : ℝ) 1 := by
      intro j hj
      have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
      have : x j ≤ δ₂ := by
        rw [← hxN]; simp only [x]; nlinarith
      exact ⟨by simp only [x]; nlinarith [h₁.1], lt_of_le_of_lt this h₂.2⟩
    have hxsucc : ∀ j, x (j + 1) - x j = h := by intro j; simp [x]; ring
    have hstep : ∀ j < N, h * m - h * (F (a := a) t (x j) - F (a := a) t (x (j + 1))) / ξ ^ 2 ≤
        D (a := a) s t (x (j + 1)) - D (a := a) s t (x j) := by
      intro j hj
      have hm' : m ≤ F (a := a) s (x (j + 1)) - F (a := a) t (x (j + 1)) := by
        apply hm
        have hj1 : ((j:ℝ) + 1) ≤ N := by exact_mod_cast hj
        refine ⟨?_, ?_⟩
        · simp only [x]; push_cast; nlinarith
        · rw [← hxN]; simp only [x]; push_cast; nlinarith
      have := D_step H hFst hs0 ht0 (hxmem j hj.le) (hxmem (j + 1) hj)
        (by have := hxsucc j; linarith)
      rw [hxsucc j] at this
      nlinarith
    have hind : ∀ k ≤ N, (k * h) * m - h * (F (a := a) t δ₁ - F (a := a) t (x k)) / ξ ^ 2 ≤
        D (a := a) s t (x k) - D (a := a) s t δ₁ := by
      intro k
      induction k with
      | zero => intro _; simp [hx0]
      | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := hstep k hk
        push_cast
        have e : ((k:ℝ) + 1) * h * m - h * (F (a := a) t δ₁ - F (a := a) t (x (k + 1))) / ξ ^ 2 =
            ((k * h) * m - h * (F (a := a) t δ₁ - F (a := a) t (x k)) / ξ ^ 2) +
            (h * m - h * (F (a := a) t (x k) - F (a := a) t (x (k + 1))) / ξ ^ 2) := by ring
        rw [e]
        linarith
    have hfin := hind N le_rfl
    rw [hxN] at hfin
    have hF1 := F_mem H t δ₁
    have hF2 := F_mem H t δ₂
    have : (N : ℝ) * h * m = (δ₂ - δ₁) * m := by rw [hh]; field_simp
    have hb : h * (F (a := a) t δ₁ - F (a := a) t δ₂) / ξ ^ 2 ≤ h / ξ ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    rw [hh] at hb
    rw [hh] at this
    linarith
  -- let `N → ∞`
  by_contra hcon
  push Not at hcon
  set g := (δ₂ - δ₁) * m - (D (a := a) s t δ₂ - D (a := a) s t δ₁) with hg
  have hgpos : 0 < g := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((δ₂ - δ₁) / ξ ^ 2 / g)
  have hNpos : 0 < N := by
    have : (0:ℝ) < (δ₂ - δ₁) / ξ ^ 2 / g := by
      apply div_pos (div_pos (by linarith) (by positivity)) hgpos
    exact_mod_cast this.trans hN
  have := main N hNpos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have : g ≤ (δ₂ - δ₁) / N / ξ ^ 2 := by linarith
  rw [div_div, le_div_iff₀ (by positivity)] at this
  rw [div_div, div_lt_iff₀ (by positivity)] at hN
  nlinarith

lemma D_strict (H : Hyp E ξ a) {s t : E.C}
    (hFst : ∀ x ∈ Ioo (0 : ℝ) 1, F (a := a) t x < F (a := a) s x)
    (hs0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) s x) (ht0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) t x)
    {δ₁ δ₂ : ℝ} (h₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (h₂ : δ₂ ∈ Ioo (0 : ℝ) 1) (hlt : δ₁ < δ₂) :
    D (a := a) s t δ₁ < D (a := a) s t δ₂ := by
  have hFst' : ∀ x ∈ Ioo (0 : ℝ) 1, F (a := a) t x ≤ F (a := a) s x := fun x hx => (hFst x hx).le
  have antiT : AntitoneOn (F (a := a) t) (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    rcases hxy.lt_or_eq with h | h
    · exact F_anti H hx hy h t (ht0 x hx)
    · rw [h]
  have antiS : AntitoneOn (F (a := a) s) (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    rcases hxy.lt_or_eq with h | h
    · exact F_anti H hx hy h s (hs0 x hx)
    · rw [h]
  have hcount := antiT.countable_not_continuousWithinAt
  -- a continuity point `b ∈ (δ₁, δ₂)` of `F t`
  obtain ⟨b, hb, hbc⟩ : ∃ b ∈ Ioo δ₁ δ₂, ContinuousWithinAt (F (a := a) t) (Ioo (0 : ℝ) 1) b := by
    by_contra hcon
    push Not at hcon
    have hsub : Ioo δ₁ δ₂ ⊆ {x ∈ Ioo (0 : ℝ) 1 | ¬ContinuousWithinAt (F (a := a) t) (Ioo (0 : ℝ) 1) x} :=
      fun x hx => ⟨⟨h₁.1.trans hx.1, hx.2.trans h₂.2⟩, hcon x hx⟩
    have h0 := MeasureTheory.measure_mono_null hsub (hcount.measure_zero MeasureTheory.volume)
    rw [Real.volume_Ioo] at h0
    simp only [ENNReal.ofReal_eq_zero] at h0
    linarith
  have hbI : b ∈ Ioo (0 : ℝ) 1 := ⟨h₁.1.trans hb.1, hb.2.trans h₂.2⟩
  have hgap := hFst b hbI
  have hev : ∀ᶠ x in 𝓝[Ioo δ₁ b] b, F (a := a) t x < F (a := a) s b := by
    have h1 : ∀ᶠ x in 𝓝[Ioo (0 : ℝ) 1] b, F (a := a) t x < F (a := a) s b :=
      hbc.eventually (Iio_mem_nhds hgap)
    exact nhdsWithin_mono b (show Ioo δ₁ b ⊆ Ioo (0:ℝ) 1 from fun x hx => ⟨h₁.1.trans hx.1, hx.2.trans hbI.2⟩) h1
  have hmem : ∀ᶠ x in 𝓝[Ioo δ₁ b] b, x ∈ Ioo δ₁ b := self_mem_nhdsWithin
  have : (𝓝[Ioo δ₁ b] b).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hb.1]; infer_instance
  obtain ⟨a', ha'1, ha'2⟩ := (hev.and hmem).exists
  have ha'I : a' ∈ Ioo (0 : ℝ) 1 := ⟨h₁.1.trans ha'2.1, ha'2.2.trans hbI.2⟩
  have P1 := D_partition H hFst' hs0 ht0 h₁ ha'I ha'2.1 0 (fun x hx => by
    have := hFst' x ⟨h₁.1.trans hx.1, hx.2.trans_lt ha'I.2⟩; linarith)
  have P2 := D_partition H hFst' hs0 ht0 ha'I hbI ha'2.2 (F (a := a) s b - F (a := a) t a')
    (fun x hx => by
      have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨ha'I.1.trans hx.1, hx.2.trans_lt hbI.2⟩
      have e1 := antiS hxI hbI hx.2
      have e2 := antiT ha'I hxI hx.1.le
      linarith)
  have P3 := D_partition H hFst' hs0 ht0 hbI h₂ hb.2 0 (fun x hx => by
    have := hFst' x ⟨hbI.1.trans hx.1, hx.2.trans_lt h₂.2⟩; linarith)
  have : 0 < (b - a') * (F (a := a) s b - F (a := a) t a') :=
    mul_pos (by linarith [ha'2.2]) (by linarith)
  linarith

lemma pos_iff (H : Hyp E ξ a) {d d' : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hd' : d' ∈ Ioo (0 : ℝ) 1)
    (c : E.C) : 0 < w (a := a) c d ↔ 0 < w (a := a) c d' :=
  ⟨pos_of_pos H hd hd' c, pos_of_pos H hd' hd c⟩

theorem env_patience (H : Hyp E ξ a)
    (hmono : ∀ δ ∈ Ioo (0 : ℝ) 1, StrictMono (fun c : E.C => E.surv (a δ c) c)) :
    ∀ δ₁ ∈ Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ →
      StrongSetLE (E.stackelbergSet δ₁) (E.stackelbergSet δ₂) := by
  intro δ₁ h₁ δ₂ h₂ hle
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  -- `hs : s ∈ argmax at δ₁`, `ht : t ∈ argmax at δ₂`
  rcases le_or_gt s t with hst | hts
  · have e1 : (s : ℝ) ⊓ t = s := inf_of_le_left (Subtype.coe_le_coe.mpr hst)
    have e2 : (s : ℝ) ⊔ t = t := sup_of_le_right (Subtype.coe_le_coe.mpr hst)
    rw [e1, e2]
    exact ⟨⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩
  · -- `t < s`: show `t` is optimal at `δ₁` and `s` at `δ₂`
    have e1 : (s : ℝ) ⊓ t = t := inf_of_le_right (Subtype.coe_le_coe.mpr hts.le)
    have e2 : (s : ℝ) ⊔ t = s := sup_of_le_left (Subtype.coe_le_coe.mpr hts.le)
    rw [e1, e2]
    rcases hle.lt_or_eq with hlt | heq
    swap
    · subst heq; exact ⟨⟨t, ht, rfl⟩, ⟨s, hs, rfl⟩⟩
    have hs' : ∀ d, w (a := a) d δ₁ ≤ w (a := a) s δ₁ := by
      intro d; have := hs d; rwa [lowerResp_eq H h₁, lowerResp_eq H h₁] at this
    have ht' : ∀ d, w (a := a) d δ₂ ≤ w (a := a) t δ₂ := by
      intro d; have := ht d; rwa [lowerResp_eq H h₂, lowerResp_eq H h₂] at this
    by_cases hz : w (a := a) t δ₁ = 0
    · -- everything vanishes
      have hz2 : w (a := a) t δ₂ = 0 := by
        by_contra hne
        have := (pos_iff H h₁ h₂ t).mpr (lt_of_le_of_ne (w_nonneg H h₂ t) (Ne.symm hne))
        rw [hz] at this; exact lt_irrefl _ this
      have hall2 : ∀ d, w (a := a) d δ₂ = 0 := fun d =>
        le_antisymm (hz2 ▸ ht' d) (w_nonneg H h₂ d)
      have hall1 : ∀ d, w (a := a) d δ₁ = 0 := by
        intro d
        by_contra hne
        have := (pos_iff H h₁ h₂ d).mp (lt_of_le_of_ne (w_nonneg H h₁ d) (Ne.symm hne))
        rw [hall2 d] at this; exact lt_irrefl _ this
      refine ⟨⟨t, fun d => ?_, rfl⟩, ⟨s, fun d => ?_, rfl⟩⟩
      · rw [lowerResp_eq H h₁, lowerResp_eq H h₁, hall1, hall1]
      · rw [lowerResp_eq H h₂, lowerResp_eq H h₂, hall2, hall2]
    · exfalso
      have ht1 : 0 < w (a := a) t δ₁ := lt_of_le_of_ne (w_nonneg H h₁ t) (Ne.symm hz)
      have hs1 : 0 < w (a := a) s δ₁ := lt_of_lt_of_le ht1 (hs' t)
      have ht0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) t x := fun x hx => (pos_iff H h₁ hx t).mp ht1
      have hs0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w (a := a) s x := fun x hx => (pos_iff H h₁ hx s).mp hs1
      have hFst : ∀ x ∈ Ioo (0 : ℝ) 1, F (a := a) t x < F (a := a) s x :=
        fun x hx => hmono x hx hts
      have hD := D_strict H hFst hs0 ht0 h₁ h₂ hlt
      have hD1 : 0 ≤ D (a := a) s t δ₁ := by
        unfold D; have := Real.log_le_log ht1 (hs' t); linarith
      have hD2 : D (a := a) s t δ₂ ≤ 0 := by
        unfold D; have := Real.log_le_log (hs0 δ₂ h₂) (ht' s); linarith
      linarith

end Env

end ReputationExit.PatienceAux



namespace ReputationExit.ValueAux

open Filter Topology Finset

lemma pmf_summable {C : Type*} (τ : PMF C) : Summable (fun c => (τ c).toReal) :=
  ENNReal.summable_toReal (by simp [PMF.tsum_coe])

lemma pmf_tsum_toReal {C : Type*} (τ : PMF C) : ∑' c, (τ c).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top τ c), PMF.tsum_coe]; simp

lemma w_summable {C : Type*} (τ : PMF C) (g : C → ℝ) (K : ℝ) (hg : ∀ c, |g c| ≤ K) :
    Summable (fun c => (τ c).toReal * g c) :=
  Summable.of_norm_bounded ((pmf_summable τ).mul_right K) (fun c => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hg c) ENNReal.toReal_nonneg)

lemma w_const {C : Type*} (τ : PMF C) (k : ℝ) : ∑' c, (τ c).toReal * k = k := by
  rw [(pmf_summable τ).tsum_mul_right, pmf_tsum_toReal, one_mul]

lemma w_mono {C : Type*} (τ : PMF C) (g g' : C → ℝ) (K K' : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hg' : ∀ c, |g' c| ≤ K') (hle : ∀ c, g c ≤ g' c) :
    ∑' c, (τ c).toReal * g c ≤ ∑' c, (τ c).toReal * g' c :=
  Summable.tsum_le_tsum (fun c => mul_le_mul_of_nonneg_left (hle c) ENNReal.toReal_nonneg)
    (w_summable τ g K hg) (w_summable τ g' K' hg')

lemma w_le_const {C : Type*} (τ : PMF C) (g : C → ℝ) (K k : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hle : ∀ c, g c ≤ k) : ∑' c, (τ c).toReal * g c ≤ k := by
  calc _ ≤ ∑' c, (τ c).toReal * k := w_mono τ g (fun _ => k) K |k| hg (fun _ => le_refl _) hle
    _ = k := w_const τ k

lemma const_le_w {C : Type*} (τ : PMF C) (g : C → ℝ) (K k : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hle : ∀ c, k ≤ g c) : k ≤ ∑' c, (τ c).toReal * g c := by
  calc k = ∑' c, (τ c).toReal * k := (w_const τ k).symm
    _ ≤ _ := w_mono τ (fun _ => k) g |k| K (fun _ => le_refl _) hg hle

lemma w_abs_le {C : Type*} (τ : PMF C) (g : C → ℝ) (K : ℝ) (hg : ∀ c, |g c| ≤ K) :
    |∑' c, (τ c).toReal * g c| ≤ K := by
  rw [abs_le]; constructor
  · exact const_le_w τ g K (-K) hg (fun c => (abs_le.mp (hg c)).1)
  · exact w_le_const τ g K K hg (fun c => (abs_le.mp (hg c)).2)

lemma w_add {C : Type*} (τ : PMF C) (g g' : C → ℝ) (K K' : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hg' : ∀ c, |g' c| ≤ K') :
    ∑' c, (τ c).toReal * (g c + g' c) = ∑' c, (τ c).toReal * g c + ∑' c, (τ c).toReal * g' c := by
  simp_rw [mul_add]; exact (w_summable τ g K hg).tsum_add (w_summable τ g' K' hg')

lemma w_pure {C : Type*} (c0 : C) (g : C → ℝ) : ∑' c, ((PMF.pure c0) c).toReal * g c = g c0 := by
  rw [tsum_eq_single c0]
  · simp
  · intro c hc; simp [PMF.pure_apply, hc]

variable {R Y : Type*} [Fintype Y] (E : Env R Y)

/-- Standing bounds on an environment used by the value estimates. -/
structure Bounds (δ q B : ℝ) : Prop where
  hδ : 0 ≤ δ
  hq : 0 ≤ q
  hB : 0 ≤ B
  hss : ∀ r c y, 0 ≤ E.survSig r c y
  hsum : ∀ r c, ∑ y, E.survSig r c y ≤ q
  hpay : ∀ r c, |E.pay r c| ≤ B

lemma depth_succ (δ : ℝ) (τ : E.History → PMF E.C) (σS : E.History → R) (t : ℕ)
    (h : E.History) :
    E.depthValue δ τ σS (t + 1) h = δ * ∑' c, (τ h c).toReal *
      ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)]) := by
  simp only [Env.depthValue, Finset.mul_sum, mul_assoc]

lemma sum_ss_abs {δ q B : ℝ} (hb : Bounds E δ q B) (r : R) (c : E.C) (g : Y → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hg : ∀ y, |g y| ≤ K) : |∑ y, E.survSig r c y * g y| ≤ q * K := by
  calc |∑ y, E.survSig r c y * g y| ≤ ∑ y, |E.survSig r c y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, E.survSig r c y * K := by
        apply Finset.sum_le_sum; intro y _
        rw [abs_mul, abs_of_nonneg (hb.hss r c y)]
        exact mul_le_mul_of_nonneg_left (hg y) (hb.hss r c y)
    _ = (∑ y, E.survSig r c y) * K := by rw [Finset.sum_mul]
    _ ≤ q * K := mul_le_mul_of_nonneg_right (hb.hsum r c) hK

lemma depth_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) : ∀ t h, |E.depthValue δ τ σS t h| ≤ B * (δ * q) ^ t := by
  intro t
  induction t with
  | zero =>
    intro h
    simp only [Env.depthValue, Env.stageValue, pow_zero, mul_one]
    exact w_abs_le (τ h) _ B (fun c => hb.hpay _ c)
  | succ t ih =>
    intro h
    rw [depth_succ, abs_mul, abs_of_nonneg hb.hδ]
    have hK : 0 ≤ B * (δ * q) ^ t := mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
    have := w_abs_le (τ h)
      (fun c => ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)]))
      (q * (B * (δ * q) ^ t))
      (fun c => sum_ss_abs E hb (σS h) c (fun y => E.depthValue δ τ σS t (h ++ [(y, c)])) _ hK
        (fun y => ih _))
    calc δ * |_| ≤ δ * (q * (B * (δ * q) ^ t)) := mul_le_mul_of_nonneg_left this hb.hδ
      _ = B * (δ * q) ^ (t + 1) := by ring

/-- Partial sums of the continuation value. -/
noncomputable def psum (δ : ℝ) (τ : E.History → PMF E.C) (σS : E.History → R) (T : ℕ)
    (h : E.History) : ℝ :=
  ∑ t ∈ Finset.range T, E.depthValue δ τ σS t h

lemma psum_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (T : ℕ) (h : E.History) :
    |psum E δ τ σS T h| ≤ ∑ t ∈ Finset.range T, B * (δ * q) ^ t :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => depth_abs_le E hb τ σS t h)

lemma psum_succ {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (T : ℕ) (h : E.History) :
    psum E δ τ σS (T + 1) h = ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * psum E δ τ σS T (h ++ [(y, c)])) := by
  set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
  have hM : 0 ≤ M := Finset.sum_nonneg fun t _ =>
    mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
  have hpb : ∀ c, |E.pay (σS h) c| ≤ B := fun c => hb.hpay _ c
  have hrest : ∀ c, |δ * ∑ y, E.survSig (σS h) c y * psum E δ τ σS T (h ++ [(y, c)])|
      ≤ δ * (q * M) := fun c => by
    rw [abs_mul, abs_of_nonneg hb.hδ]
    exact mul_le_mul_of_nonneg_left (sum_ss_abs E hb _ c
      (fun y => psum E δ τ σS T (h ++ [(y, c)])) M hM
      (fun y => psum_abs_le E hb τ σS T _)) hb.hδ
  rw [w_add (τ h) _ _ B (δ * (q * M)) hpb hrest]
  unfold psum
  rw [Finset.sum_range_succ']
  simp only [depth_succ]
  rw [add_comm]
  congr 1
  have hsum : ∀ x ∈ Finset.range T, Summable (fun c => (τ h c).toReal *
      ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS x (h ++ [(y, c)])) := fun x _ =>
    w_summable (τ h) _ (q * (B * (δ * q) ^ x)) (fun c => sum_ss_abs E hb (σS h) c
      (fun y => E.depthValue δ τ σS x (h ++ [(y, c)])) _
      (mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _))
      (fun y => depth_abs_le E hb τ σS x _))
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hsum, ← tsum_mul_left]
  congr 1; funext c
  rw [← Finset.mul_sum]
  have : ∑ y, E.survSig (σS h) c y * ∑ t ∈ range T, E.depthValue δ τ σS t (h ++ [(y, c)]) =
      ∑ x ∈ range T, ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS x (h ++ [(y, c)]) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [this]; ring

lemma bell_abs {δ q B : ℝ} (hb : Bounds E δ q B) (r : R) (W : E.History → ℝ) (h : E.History)
    (K : ℝ) (hK : 0 ≤ K) (hW : ∀ h', |W h'| ≤ K) (c : E.C) :
    |E.pay r c + δ * ∑ y, E.survSig r c y * W (h ++ [(y, c)])| ≤ B + δ * (q * K) := by
  refine (abs_add_le _ _).trans (add_le_add (hb.hpay r c) ?_)
  rw [abs_mul, abs_of_nonneg hb.hδ]
  exact mul_le_mul_of_nonneg_left (sum_ss_abs E hb r c _ K hK (fun y => hW _)) hb.hδ

lemma psum_le_V {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K) (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) ≤ V h) :
    ∀ T h, psum E δ τ σS T h ≤ V h + K * (δ * q) ^ T := by
  have hdq : 0 ≤ δ * q := mul_nonneg hb.hδ hb.hq
  intro T
  induction T with
  | zero => intro h; simp [psum]; linarith [(abs_le.mp (hV h)).1]
  | succ T ih =>
    intro h
    rw [psum_succ E hb]
    set k := K * (δ * q) ^ T
    have hk : 0 ≤ k := mul_nonneg hK (pow_nonneg hdq _)
    set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
    have hM : 0 ≤ M := Finset.sum_nonneg fun t _ => mul_nonneg hb.hB (pow_nonneg hdq _)
    have hVk : ∀ h', |V h' + k| ≤ K + k := fun h' =>
      (abs_add_le _ _).trans (add_le_add (hV h') (abs_of_nonneg hk).le)
    have h1 := w_mono (τ h) _ _ (B + δ * (q * M)) (B + δ * (q * (K + k)))
      (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM (fun h' => psum_abs_le E hb τ σS T h'))
      (bell_abs E hb (σS h) (fun h' => V h' + k) h (K + k) (add_nonneg hK hk) hVk)
      (fun c => by
        gcongr with y _
        · exact hb.hδ
        · exact hb.hss _ _ _
        · exact ih _)
    refine h1.trans ?_
    have hsplit : ∀ c, E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * (V (h ++ [(y, c)]) + k)
        = (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) +
          δ * ((∑ y, E.survSig (σS h) c y) * k) := fun c => by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]; ring
    simp_rw [hsplit]
    have hkb : ∀ c, |δ * ((∑ y, E.survSig (σS h) c y) * k)| ≤ δ * (q * k) := fun c => by
      rw [abs_mul, abs_of_nonneg hb.hδ, abs_mul, abs_of_nonneg hk,
        abs_of_nonneg (Finset.sum_nonneg fun y _ => hb.hss _ _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb.hsum _ _) hk) hb.hδ
    rw [w_add (τ h) _ _ (B + δ * (q * K)) (δ * (q * k))
      (bell_abs E hb (σS h) V h K hK hV) hkb]
    have h2 := w_le_const (τ h) _ (δ * (q * k)) (δ * (q * k)) hkb
      (fun c => le_trans (le_abs_self _) (hkb c))
    have h3 := hbell h
    have : δ * (q * k) = K * (δ * q) ^ (T + 1) := by simp only [k]; ring
    linarith

lemma V_le_psum {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K) (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, V h ≤ ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)]))) :
    ∀ T h, V h - K * (δ * q) ^ T ≤ psum E δ τ σS T h := by
  have hdq : 0 ≤ δ * q := mul_nonneg hb.hδ hb.hq
  intro T
  induction T with
  | zero => intro h; simp [psum]; linarith [(abs_le.mp (hV h)).2]
  | succ T ih =>
    intro h
    rw [psum_succ E hb]
    set k := K * (δ * q) ^ T
    have hk : 0 ≤ k := mul_nonneg hK (pow_nonneg hdq _)
    set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
    have hM : 0 ≤ M := Finset.sum_nonneg fun t _ => mul_nonneg hb.hB (pow_nonneg hdq _)
    have hVk : ∀ h', |V h' - k| ≤ K + k := fun h' =>
      (abs_sub _ _).trans (add_le_add (hV h') (abs_of_nonneg hk).le)
    have h1 := w_mono (τ h) _ _ (B + δ * (q * (K + k))) (B + δ * (q * M))
      (bell_abs E hb (σS h) (fun h' => V h' - k) h (K + k) (add_nonneg hK hk) hVk)
      (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM (fun h' => psum_abs_le E hb τ σS T h'))
      (fun c => by
        gcongr with y _
        · exact hb.hδ
        · exact hb.hss _ _ _
        · exact ih _)
    refine le_trans ?_ h1
    have hsplit : ∀ c, E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * (V (h ++ [(y, c)]) - k)
        = (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) +
          (-(δ * ((∑ y, E.survSig (σS h) c y) * k))) := fun c => by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]; ring
    simp_rw [hsplit]
    have hkb : ∀ c, |-(δ * ((∑ y, E.survSig (σS h) c y) * k))| ≤ δ * (q * k) := fun c => by
      rw [abs_neg, abs_mul, abs_of_nonneg hb.hδ, abs_mul, abs_of_nonneg hk,
        abs_of_nonneg (Finset.sum_nonneg fun y _ => hb.hss _ _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb.hsum _ _) hk) hb.hδ
    rw [w_add (τ h) _ _ (B + δ * (q * K)) (δ * (q * k))
      (bell_abs E hb (σS h) V h K hK hV) hkb]
    have h2 := const_le_w (τ h) _ (δ * (q * k)) (-(δ * (q * k))) hkb
      (fun c => by have := hkb c; rw [abs_le] at this; exact this.1)
    have h3 := hbell h
    have : δ * (q * k) = K * (δ * q) ^ (T + 1) := by simp only [k]; ring
    linarith

lemma depth_summable {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    Summable (fun t => E.depthValue δ τ σS t h) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg hb.hδ hb.hq) hdq).mul_left B)
    (fun t => by rw [Real.norm_eq_abs]; exact depth_abs_le E hb τ σS t h)

lemma psum_tendsto {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    Tendsto (fun T => psum E δ τ σS T h) atTop (𝓝 (E.contValue δ τ σS h)) :=
  (depth_summable E hb hdq τ σS h).hasSum.tendsto_sum_nat

/-- Verification theorem (upper bound): a bounded supersolution of the Bellman equation bounds
the continuation value. -/
theorem cont_le_V {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) ≤ V h) (h : E.History) :
    E.contValue δ τ σS h ≤ V h := by
  have hlim : Tendsto (fun T : ℕ => V h + K * (δ * q) ^ T) atTop (𝓝 (V h + K * 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hb.hδ hb.hq) hdq).const_mul K)
  rw [mul_zero, add_zero] at hlim
  exact le_of_tendsto_of_tendsto' (psum_tendsto E hb hdq τ σS h) hlim
    (fun T => psum_le_V E hb τ σS V K hK hV hbell T h)

/-- Verification theorem (lower bound). -/
theorem V_le_cont {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, V h ≤ ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)]))) (h : E.History) :
    V h ≤ E.contValue δ τ σS h := by
  have hlim : Tendsto (fun T : ℕ => V h - K * (δ * q) ^ T) atTop (𝓝 (V h - K * 0)) :=
    tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hb.hδ hb.hq) hdq).const_mul K)
  rw [mul_zero, sub_zero] at hlim
  exact le_of_tendsto_of_tendsto' hlim (psum_tendsto E hb hdq τ σS h)
    (fun T => V_le_psum E hb τ σS V K hK hV hbell T h)

lemma psum_abs_le' {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (T : ℕ) (h : E.History) :
    |psum E δ τ σS T h| ≤ ∑' t : ℕ, B * (δ * q) ^ t := by
  refine (psum_abs_le E hb τ σS T h).trans ?_
  exact Summable.sum_le_tsum _ (fun t _ => mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _))
    ((summable_geometric_of_lt_one (mul_nonneg hb.hδ hb.hq) hdq).mul_left B)

lemma cont_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    |E.contValue δ τ σS h| ≤ ∑' t : ℕ, B * (δ * q) ^ t := by
  have hlim := psum_tendsto E hb hdq τ σS h
  have := (continuous_abs.tendsto _).comp hlim
  exact le_of_tendsto' this (fun T => psum_abs_le' E hb hdq τ σS T h)

/-- Bellman decomposition of the continuation value. -/
theorem cont_eq {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    E.contValue δ τ σS h = ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * E.contValue δ τ σS (h ++ [(y, c)])) := by
  set M := ∑' t : ℕ, B * (δ * q) ^ t
  have hM : 0 ≤ M := tsum_nonneg fun t => mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
  have h1 : Tendsto (fun T => psum E δ τ σS (T + 1) h) atTop (𝓝 (E.contValue δ τ σS h)) :=
    (psum_tendsto E hb hdq τ σS h).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun T => psum E δ τ σS (T + 1) h) atTop (𝓝 (∑' c, (τ h c).toReal *
      (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * E.contValue δ τ σS (h ++ [(y, c)])))) := by
    simp_rw [psum_succ E hb]
    apply tendsto_tsum_of_dominated_convergence (bound := fun c => (τ h c).toReal * (B + δ * (q * M)))
      ((pmf_summable (τ h)).mul_right _)
    · intro c
      apply Tendsto.const_mul
      apply Tendsto.const_add
      apply Tendsto.const_mul
      apply tendsto_finsetSum
      intro y _
      exact (psum_tendsto E hb hdq τ σS _).const_mul _
    · apply Eventually.of_forall
      intro T c
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM
        (fun h' => psum_abs_le' E hb hdq τ σS T h') c) ENNReal.toReal_nonneg
  exact tendsto_nhds_unique h1 h2



lemma depth_congr_ext (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS : E.History → R) (h : E.History)
    (hτ : ∀ g, τ (h ++ g) = τ' (h ++ g)) :
    ∀ t g, E.depthValue δ τ σS t (h ++ g) = E.depthValue δ τ' σS t (h ++ g) := by
  intro t
  induction t with
  | zero => intro g; simp only [Env.depthValue, Env.stageValue, hτ g]
  | succ t ih =>
    intro g
    simp only [Env.depthValue, hτ g]
    congr 1; congr 1; funext c; congr 1; funext y
    rw [List.append_assoc, ih]

lemma cont_congr_ext (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS : E.History → R) (h : E.History)
    (hτ : ∀ g, τ (h ++ g) = τ' (h ++ g)) :
    E.contValue δ τ σS h = E.contValue δ τ' σS h := by
  unfold Env.contValue
  have := depth_congr_ext E δ τ τ' σS h hτ
  congr 1; funext t; simpa using this t []

/-- Lemma 1: consistency forces the belief `1` after any action other than `cstar`. -/
lemma belief_one (cstar : E.C) (p : ℝ) (hp : 0 < p) (σ : E.Strategy) (μ : E.History → ℝ)
    (hc : E.IsConsistent cstar p σ μ) (h : E.History) (hh : ∃ yc ∈ h, yc.2 ≠ cstar) :
    μ h = 1 := by
  obtain ⟨yc, hyc, hne⟩ := hh
  obtain ⟨τn, hpos, -, hlim⟩ := hc
  have hcom : E.actionLik (Env.committed cstar) h = 0 := by
    obtain ⟨s, hs⟩ := List.mem_iff_get.mp hyc
    unfold Env.actionLik
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp only [Env.committed, hs]
    rw [PMF.pure_apply, if_neg hne]
    simp
  have hL : ∀ k, 0 < E.actionLik (τn k) h := by
    intro k
    unfold Env.actionLik
    apply Finset.prod_pos
    intro s _
    exact ENNReal.toReal_pos (hpos k _ _).ne' (PMF.apply_ne_top _ _)
  have hconst : ∀ k, E.actionPosterior p (τn k) cstar h = 1 := by
    intro k
    unfold Env.actionPosterior
    rw [hcom, mul_zero, add_zero]
    exact div_self (mul_pos hp (hL k)).ne'
  have := hlim h
  simp only [hconst] at this
  exact (tendsto_nhds_unique this tendsto_const_nhds)

lemma cont_nonneg {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (hpay : ∀ r c, 0 ≤ E.pay r c) (τ : E.History → PMF E.C) (σS : E.History → R)
    (h : E.History) : 0 ≤ E.contValue δ τ σS h := by
  have := V_le_cont E hb hdq τ σS (fun _ => 0) 0 le_rfl (fun _ => by simp)
    (fun h => by
      simp only [mul_zero, Finset.sum_const_zero, add_zero]
      exact const_le_w (τ h) _ B 0 (fun c => hb.hpay _ c) (fun c => hpay _ c)) h
  simpa using this


lemma depth_shift (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS σS' : E.History → R)
    (h h' : E.History) (hτ : ∀ g, τ (h ++ g) = τ' (h' ++ g))
    (hs : ∀ g, σS (h ++ g) = σS' (h' ++ g)) :
    ∀ t g, E.depthValue δ τ σS t (h ++ g) = E.depthValue δ τ' σS' t (h' ++ g) := by
  intro t
  induction t with
  | zero => intro g; simp only [Env.depthValue, Env.stageValue, hτ g, hs g]
  | succ t ih =>
    intro g
    simp only [Env.depthValue, hτ g, hs g]
    congr 1; congr 1; funext c; congr 1; funext y
    rw [List.append_assoc, List.append_assoc, ih]

lemma cont_shift (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS σS' : E.History → R)
    (h h' : E.History) (hτ : ∀ g, τ (h ++ g) = τ' (h' ++ g))
    (hs : ∀ g, σS (h ++ g) = σS' (h' ++ g)) :
    E.contValue δ τ σS h = E.contValue δ τ' σS' h' := by
  unfold Env.contValue
  have := depth_shift E δ τ τ' σS σS' h h' hτ hs
  congr 1; funext t; simpa using this t []


end ReputationExit.ValueAux



namespace ReputationExit.RV

open Filter Topology ReputationExit.ValueAux

noncomputable section

variable {R : Type*} (E : Env R Unit) (cs : E.C)

/-! ## Small helpers -/

def eps (n : ℕ) : ℝ := 1 / 2 * (1 / ((n : ℝ) + 1))

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
lemma eps_le (n : ℕ) : eps n ≤ 1 / 2 := by
  unfold eps
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  linarith
lemma eps_tendsto : Tendsto eps atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at this; exact this

lemma clip_eq (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : clip01 β = β := by
  unfold clip01; rw [min_eq_right h1, max_eq_right h0]

lemma coin_true' (β : ℝ) : (coin β true) = ENNReal.ofReal (clip01 β) := rfl
lemma coin_false' (β : ℝ) : (coin β false) = ENNReal.ofReal (1 - clip01 β) := rfl

lemma mixTwo_left' {C : Set ℝ} (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (c d : C) (hcd : c ≠ d) :
    mixTwo β c d c = ENNReal.ofReal β := by
  unfold mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hcd, coin_true', coin_false', clip_eq β h0 h1]

lemma mixTwo_right' {C : Set ℝ} (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (c d : C) (hcd : c ≠ d) :
    mixTwo β c d d = ENNReal.ofReal (1 - β) := by
  unfold mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hcd.symm, coin_true', coin_false', clip_eq β h0 h1]

/-! ## Revealed histories -/

/-- A history is revealed if it contains an action other than `cs`. -/
def Rev (h : E.History) : Prop := ∃ x ∈ h, x.2 ≠ cs

variable {E cs}

lemma rev_append (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (h : E.History)
    (c : E.C) : Rev E cs (h ++ [((), c)]) ↔ Rev E cs h ∨ c = E.zero := by
  unfold Rev
  constructor
  · rintro ⟨x, hx, hne⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact Or.inl ⟨x, hx, hne⟩
    · rw [List.mem_singleton] at hx; subst hx
      right; rcases hC c with h' | h'
      · exact h'
      · exact absurd h' hne
  · rintro (⟨x, hx, hne⟩ | rfl)
    · exact ⟨x, List.mem_append_left _ hx, hne⟩
    · exact ⟨((), E.zero), by simp, hz⟩

lemma not_rev_nil : ¬ Rev E cs [] := by simp [Rev]

lemma get_cs {h : E.History} (hh : ¬ Rev E cs h) (s : Fin h.length) : (h.get s).2 = cs := by
  by_contra hne; exact hh ⟨h.get s, List.get_mem _ _, hne⟩

/-! ## Trembles -/

variable (E cs)

/-- The tremble: `0` with probability `1 - ε_n`, `cs` with probability `ε_n`. -/
def tr (n : ℕ) : E.History → PMF E.C := fun _ => mixTwo (1 - eps n) E.zero cs

variable {E cs}

lemma b0 (n : ℕ) : 0 ≤ 1 - eps n := by linarith [eps_le n]
lemma b1 (n : ℕ) : 1 - eps n ≤ 1 := by linarith [eps_pos n]

lemma tr_val (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ) (h : E.History)
    (c : E.C) : (tr E cs n h c).toReal = if c = E.zero then 1 - eps n else eps n := by
  unfold tr
  rcases hC c with rfl | rfl
  · rw [mixTwo_left' _ (b0 n) (b1 n) _ _ hz, ENNReal.toReal_ofReal (b0 n), if_pos rfl]
  · rw [mixTwo_right' _ (b0 n) (b1 n) _ _ hz, ENNReal.toReal_ofReal (by linarith [b1 n]),
      if_neg (Ne.symm hz)]
    ring

lemma tr_pos (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ) (h : E.History)
    (c : E.C) : 0 < tr E cs n h c := by
  have : 0 < (tr E cs n h c).toReal := by
    rw [tr_val hz hC]; split_ifs <;> linarith [eps_pos n, eps_le n]
  exact (ENNReal.toReal_pos_iff.mp this).1

lemma tr_le_one (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ)
    (h : E.History) (c : E.C) : (tr E cs n h c).toReal ≤ 1 := by
  rw [tr_val hz hC]; split_ifs <;> linarith [eps_pos n, eps_le n]

lemma lik_pos (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ)
    (h : E.History) : 0 < E.actionLik (tr E cs n) h := by
  unfold Env.actionLik
  exact Finset.prod_pos fun s _ =>
    ENNReal.toReal_pos (tr_pos hz hC n _ _).ne' (PMF.apply_ne_top _ _)

lemma lik_committed_rev {h : E.History} (hr : Rev E cs h) :
    E.actionLik (Env.committed cs) h = 0 := by
  obtain ⟨x, hx, hne⟩ := hr
  obtain ⟨s, hs⟩ := List.mem_iff_get.mp hx
  unfold Env.actionLik
  apply Finset.prod_eq_zero (Finset.mem_univ s)
  simp only [Env.committed, hs]
  rw [PMF.pure_apply, if_neg hne]; simp

lemma lik_committed_clean {h : E.History} (hr : ¬ Rev E cs h) :
    E.actionLik (Env.committed cs) h = 1 := by
  unfold Env.actionLik
  apply Finset.prod_eq_one
  intro s _
  have := get_cs hr s
  simp only [List.get_eq_getElem] at this
  simp [Env.committed, this]

lemma lik_tr_small (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ)
    {h : E.History} (hr : ¬ Rev E cs h) (hne : h ≠ []) :
    E.actionLik (tr E cs n) h ≤ eps n := by
  have hpos : 0 < h.length := List.length_pos_iff.mpr hne
  unfold Env.actionLik
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hpos⟩ : Fin h.length))]
  have hf : (tr E cs n (h.take (⟨0, hpos⟩ : Fin h.length)) (h.get ⟨0, hpos⟩).2).toReal
      = eps n := by
    rw [tr_val hz hC, get_cs hr, if_neg (Ne.symm hz)]
  rw [hf]
  have hrest : ∏ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin h.length),
      (tr E cs n (h.take s) (h.get s).2).toReal ≤ 1 :=
    Finset.prod_le_one (fun s _ => ENNReal.toReal_nonneg) (fun s _ => tr_le_one hz hC n _ _)
  nlinarith [eps_pos n]

lemma lik_pure_zero_clean (hz : E.zero ≠ cs) {h : E.History} (hr : ¬ Rev E cs h)
    (hne : h ≠ []) : E.actionLik (fun _ => PMF.pure E.zero) h = 0 := by
  have hpos : 0 < h.length := List.length_pos_iff.mpr hne
  unfold Env.actionLik
  apply Finset.prod_eq_zero (Finset.mem_univ ⟨0, hpos⟩)
  simp only [get_cs hr]
  rw [PMF.pure_apply, if_neg (Ne.symm hz)]; simp

/-! ## Beliefs -/

variable (E cs)

open Classical in
/-- Beliefs of the revealing profile: `1` after a revealing action, `p` at the root, `0` after
a nonempty record of `cs`. -/
def mu (p : ℝ) (h : E.History) : ℝ := if Rev E cs h then 1 else if h = [] then p else 0

variable {E cs}

lemma histProb_eq (hsig : ∀ r c y, E.sig r c y = 1) (τ : E.History → PMF E.C)
    (σS : E.History → R) (h : E.History) : E.histProb τ σS h = E.actionLik τ h := by
  unfold Env.histProb Env.stepProb Env.actionLik; simp [hsig]

lemma consistent (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (σ : E.Strategy) (hσ : ∀ g, σ.long g = PMF.pure E.zero) :
    E.IsConsistent cs p σ (mu E cs p) := by
  refine ⟨tr E cs, fun n g c => tr_pos hz hC n g c, fun g c => ?_, fun g => ?_⟩
  · rw [hσ]
    simp_rw [tr_val hz hC]
    by_cases hc : c = E.zero
    · simp only [hc, if_true, PMF.pure_apply, ENNReal.toReal_one]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub eps_tendsto
    · simp only [hc, if_false, PMF.pure_apply, ENNReal.toReal_zero]
      exact eps_tendsto
  · by_cases hr : Rev E cs g
    · have : ∀ n, E.actionPosterior p (tr E cs n) cs g = 1 := fun n => by
        unfold Env.actionPosterior
        rw [lik_committed_rev hr, mul_zero, add_zero]
        exact div_self (mul_pos hp.1 (lik_pos hz hC n g)).ne'
      simp only [this, mu, hr, if_true]; exact tendsto_const_nhds
    · have hpost : ∀ n, E.actionPosterior p (tr E cs n) cs g =
          p * E.actionLik (tr E cs n) g / (p * E.actionLik (tr E cs n) g + (1 - p)) := fun n => by
        unfold Env.actionPosterior; rw [lik_committed_clean hr, mul_one]
      simp only [hpost]
      by_cases hne : g = []
      · subst hne
        simp only [mu, hr, if_false, if_true]
        simp [Env.actionLik]
      · simp only [mu, hr, hne, if_false]
        have h1p : 0 < 1 - p := by linarith [hp.2]
        apply squeeze_zero (fun n => ?_) (fun n => ?_)
          ((eps_tendsto.const_mul (p / (1 - p))).trans (by simp))
        · have := lik_pos hz hC n g; have := hp.1; positivity
        · have h1 := lik_pos hz hC n g
          have h2 := lik_tr_small hz hC n hr hne
          rw [div_le_iff₀ (by have := hp.1; positivity)]
          have : p * E.actionLik (tr E cs n) g ≤ p * eps n :=
            mul_le_mul_of_nonneg_left h2 hp.1.le
          have h3 : 0 ≤ p / (1 - p) * eps n * (p * E.actionLik (tr E cs n) g) := by
            have := hp.1; have := eps_pos n; positivity
          have h4 : p / (1 - p) * eps n * (1 - p) = p * eps n := by field_simp
          nlinarith

lemma bayes_ok (hz : E.zero ≠ cs) (hsig : ∀ r c y, E.sig r c y = 1) {p : ℝ}
    (σ : E.Strategy) (hσ : ∀ g, σ.long g = PMF.pure E.zero) (g : E.History)
    (hpos : 0 < E.uncondProb p σ cs g) : mu E cs p g = E.bayes p σ cs g := by
  unfold Env.bayes
  unfold Env.uncondProb at hpos ⊢
  simp only [histProb_eq hsig] at hpos ⊢
  have hl : σ.long = fun _ => PMF.pure E.zero := funext hσ
  by_cases hr : Rev E cs g
  · rw [lik_committed_rev hr] at hpos ⊢
    simp only [mul_zero, add_zero] at hpos ⊢
    rw [div_self hpos.ne']; simp [mu, hr]
  · rw [lik_committed_clean hr]
    by_cases hne : g = []
    · subst hne; simp [mu, hr, Env.actionLik]
    · rw [hl, lik_pure_zero_clean hz hr hne]; simp [mu, hr, hne]

/-! ## Verification of the long-run player's optimality -/

lemma verify (hss : ∀ r c y, E.survSig r c y = E.surv r c) {q B : ℝ} (hb : Bounds E 1 q B)
    (hdq : (1 : ℝ) * q < 1) (σ : E.Strategy) (V : E.History → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hV : ∀ g, |V g| ≤ M)
    (hle : ∀ g c, E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) ≤ V g)
    (hch : ∀ g, ∃ c, σ.long g = PMF.pure c ∧
      V g ≤ E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)])) :
    (∀ g τ, E.contValue 1 τ σ.short g ≤ E.contValue 1 σ.long σ.short g) ∧
      (∀ g, E.contValue 1 σ.long σ.short g = V g) := by
  have hX : ∀ g c, E.pay (σ.short g) c + 1 * ∑ y, E.survSig (σ.short g) c y * V (g ++ [(y, c)]) =
      E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) := fun g c => by
    simp [hss]
  have hup : ∀ τ g, E.contValue 1 τ σ.short g ≤ V g := fun τ g =>
    cont_le_V E hb hdq τ σ.short V M hM hV
      (fun g => w_le_const (τ g) _ _ (V g) (bell_abs E hb _ V g _ hM hV)
        (fun c => by rw [hX]; exact hle g c)) g
  have hlo : ∀ g, V g ≤ E.contValue 1 σ.long σ.short g := fun g =>
    V_le_cont E hb hdq σ.long σ.short V M hM hV
      (fun g => by
        obtain ⟨c, hc, hv⟩ := hch g
        rw [hc, w_pure, hX]; exact hv) g
  exact ⟨fun g τ => (hup τ g).trans (hlo g), fun g => le_antisymm (hup _ g) (hlo g)⟩

/-! ## The revealing Markov perfect equilibrium -/

variable (E cs)

open Classical in
/-- The revealing profile: the rational type always plays `0`; short-run play depends only on
the belief. -/
def revStrat (p : ℝ) (r1 rp r0 : R) : E.Strategy where
  long _ := PMF.pure E.zero
  short h := if mu E cs p h = 1 then r1 else if mu E cs p h = p then rp else r0

variable {E cs}

theorem reveal_mpe (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs)
    (hsig : ∀ r c y, E.sig r c y = 1) (hss : ∀ r c y, E.survSig r c y = E.surv r c)
    {q B : ℝ} (hb : Bounds E 1 q B) (hdq : (1 : ℝ) * q < 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (r1 rp r0 : R)
    (h1 : r1 ∈ E.resp (mixBelief 1 (PMF.pure E.zero) cs))
    (hpr : rp ∈ E.resp (mixBelief p (PMF.pure E.zero) cs))
    (h0 : r0 ∈ E.resp (mixBelief 0 (PMF.pure E.zero) cs))
    (V1 Vr V0 : ℝ)
    (hV1 : V1 = E.pay r1 E.zero + E.surv r1 E.zero * V1)
    (hV1c : E.pay r1 cs + E.surv r1 cs * V1 ≤ V1)
    (hVr : Vr = E.pay rp E.zero + E.surv rp E.zero * V1)
    (hVrc : E.pay rp cs + E.surv rp cs * V0 ≤ Vr)
    (hV0 : V0 = E.pay r0 E.zero + E.surv r0 E.zero * V1)
    (hV0c : E.pay r0 cs + E.surv r0 cs * V0 ≤ V0) :
    E.IsMarkovPerfect cs 1 p (revStrat E cs p r1 rp r0) (mu E cs p) ∧
      E.eqPayoff 1 (revStrat E cs p r1 rp r0) = Vr := by
  classical
  set σ := revStrat E cs p r1 rp r0 with hσdef
  have hp1 : p ≠ 1 := ne_of_lt hp.2
  have hp0 : (0 : ℝ) ≠ p := ne_of_lt hp.1
  -- the three classes of histories
  have hshort : ∀ g, σ.short g = if Rev E cs g then r1 else if g = [] then rp else r0 := by
    intro g
    show (if mu E cs p g = 1 then r1 else if mu E cs p g = p then rp else r0) = _
    by_cases hr : Rev E cs g
    · have : mu E cs p g = 1 := by simp [mu, hr]
      rw [this, if_pos rfl, if_pos hr]
    · by_cases hne : g = []
      · have : mu E cs p g = p := by subst hne; simp [mu, not_rev_nil]
        rw [this, if_neg hp1, if_pos rfl, if_neg hr, if_pos hne]
      · have : mu E cs p g = 0 := by simp [mu, hr, hne]
        rw [this, if_neg zero_ne_one, if_neg hp0, if_neg hr, if_neg hne]
  let V : E.History → ℝ := fun g => if Rev E cs g then V1 else if g = [] then Vr else V0
  have hVz : ∀ g, V (g ++ [((), E.zero)]) = V1 := fun g => by
    simp only [V, (rev_append hz hC g E.zero).2 (Or.inr rfl), if_true]
  have hVc : ∀ g, V (g ++ [((), cs)]) = if Rev E cs g then V1 else V0 := fun g => by
    have hiff := rev_append hz hC g cs
    by_cases hr : Rev E cs g
    · simp only [V, hiff.2 (Or.inl hr), hr, if_true]
    · have : ¬ Rev E cs (g ++ [((), cs)]) := fun h => by
        rcases hiff.1 h with h | h
        · exact hr h
        · exact hz h.symm
      simp only [V, this, hr, if_false, List.append_eq_nil_iff, List.cons_ne_nil, and_false]
  have hM : 0 ≤ |V1| + |Vr| + |V0| := by positivity
  have hVb : ∀ g, |V g| ≤ |V1| + |Vr| + |V0| := fun g => by
    simp only [V]; split_ifs <;> linarith [abs_nonneg V1, abs_nonneg Vr, abs_nonneg V0]
  have hle : ∀ g c, E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) ≤ V g := by
    intro g c
    rw [hshort g]
    rcases hC c with hc | hc <;> rw [hc]
    · rw [hVz]
      by_cases hr : Rev E cs g
      · simp only [V, hr, if_true]; linarith
      · by_cases hne : g = []
        · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
        · simp only [V, hr, hne, if_false]; linarith
    · rw [hVc]
      by_cases hr : Rev E cs g
      · simp only [V, hr, if_true]; linarith
      · by_cases hne : g = []
        · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
        · simp only [V, hr, hne, if_false]; linarith
  have hch : ∀ g, ∃ c, σ.long g = PMF.pure c ∧
      V g ≤ E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) := by
    intro g
    refine ⟨E.zero, rfl, ?_⟩
    rw [hshort g, hVz]
    by_cases hr : Rev E cs g
    · simp only [V, hr, if_true]; linarith
    · by_cases hne : g = []
      · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
      · simp only [V, hr, hne, if_false]; linarith
  obtain ⟨hopt, hval⟩ := verify hss hb hdq σ V _ hM hVb hle hch
  have hmu : ∀ g, mu E cs p g ∈ Set.Icc (0 : ℝ) 1 := fun g => by
    unfold mu; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨hp.1.le, hp.2.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hresp : ∀ g, σ.short g ∈ E.resp (mixBelief (mu E cs p g) (σ.long g) cs) := by
    intro g
    have hl : σ.long g = PMF.pure E.zero := rfl
    rw [hl, hshort g]
    by_cases hr : Rev E cs g
    · simp only [mu, hr, if_true]; exact h1
    · by_cases hne : g = []
      · subst hne; simp only [mu, not_rev_nil, if_false, if_true]; exact hpr
      · simp only [mu, hr, hne, if_false]; exact h0
  refine ⟨⟨⟨hmu, hopt, hresp, fun g hg => bayes_ok hz hsig σ (fun _ => rfl) g hg,
    consistent hz hC hp σ (fun _ => rfl)⟩, fun g g' hgg => ⟨rfl, ?_⟩⟩, ?_⟩
  · simp only [σ, revStrat, hgg]
  · unfold Env.eqPayoff; rw [hval]; simp [V, not_rev_nil]

end

end ReputationExit.RV



namespace ReputationExit.TX

open MeasureTheory Filter Topology ChainStore

noncomputable section

abbrev EA := EntrantAction
abbrev A : Fin 1 → Type := fun _ => EA

instance : MeasurableSingletonClass EA := ⟨fun _ => trivial⟩

lemma univ_EA : (Finset.univ : Finset EA) = {.in_, .out} := rfl

lemma compl_in : ({.in_}ᶜ : Set EA) = {.out} := by
  ext x; cases x <;> simp

instance probPM (r : MixedProfile A) : IsProbabilityMeasure (profileMeasure r) := by
  unfold profileMeasure; infer_instance

/-- Probability of entry. -/
def xIn (r : MixedProfile A) : ℝ := ((r 0 : Measure EA) {.in_}).toReal

lemma xIn_nonneg (r : MixedProfile A) : 0 ≤ xIn r := ENNReal.toReal_nonneg
lemma xIn_le_one (r : MixedProfile A) : xIn r ≤ 1 := by
  unfold xIn; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma out_toReal (r : MixedProfile A) : ((r 0 : Measure EA) {.out}).toReal = 1 - xIn r := by
  unfold xIn
  rw [← compl_in, prob_compl_eq_one_sub (measurableSet_singleton _),
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp

lemma pm_singleton (r : MixedProfile A) (x : ∀ i, A i) :
    (profileMeasure r) {x} = (r 0 : Measure EA) {x 0} := by
  unfold profileMeasure
  rw [← Set.univ_pi_singleton, Measure.pi_pi, Fin.prod_univ_one]

lemma expect_eq (r : MixedProfile A) (g : (∀ i, A i) → ℝ) :
    StageGame.expect r g = xIn r * g (fun _ => .in_) + (1 - xIn r) * g (fun _ => .out) := by
  unfold StageGame.expect
  rw [integral_fintype _]
  swap; · exact Integrable.of_finite
  rw [← (Equiv.funUnique (Fin 1) EA).symm.sum_comp]
  rw [univ_EA, Finset.sum_pair (by decide)]
  simp only [Measure.real, Equiv.funUnique_symm_apply, smul_eq_mul]
  rw [pm_singleton, pm_singleton]
  simp only [uniqueElim_const]
  rw [out_toReal]; rfl

variable {δ ε η : ℝ}

abbrev G (δ ε η : ℝ) := game δ ε η
abbrev E (δ ε η : ℝ) := (game δ ε η).toEnv

def acc (δ ε η : ℝ) : (E δ ε η).C := (E δ ε η).zero

lemma mem_C (c : ℝ) : c ∈ (G δ ε η).C ↔ c = 0 ∨ c = 1 := by
  show c ∈ ({0, 1} : Set ℝ) ↔ _; simp

lemma C_cases (c : (E δ ε η).C) : c = acc δ ε η ∨ c = fight δ ε η := by
  obtain ⟨x, hx⟩ := c
  rcases (mem_C (δ := δ) (ε := ε) (η := η) x).1 hx with rfl | rfl
  · left; rfl
  · right; rfl

lemma acc_ne_fight : acc δ ε η ≠ fight δ ε η := by
  intro h; have := congrArg Subtype.val h; simp [acc, fight, Env.zero] at this

lemma inc_fight : incumbentOf ((fight δ ε η : (E δ ε η).C) : ℝ) = .fight := by
  simp [fight, incumbentOf]
lemma inc_acc : incumbentOf ((acc δ ε η : (E δ ε η).C) : ℝ) = .accommodate := by
  simp [acc, Env.zero, incumbentOf]

/-- Survival rate after no entry. -/
def sOut (η : ℝ) (c : IncumbentAction) : ℝ := survival ε η .out c

lemma surv_eq (r : MixedProfile A) (c : (E δ ε η).C) :
    (E δ ε η).surv r c = xIn r * ε + (1 - xIn r) * survival ε η .out (incumbentOf c) := by
  show StageGame.expect r (fun a => (G δ ε η).f a c) = _
  rw [expect_eq]; rfl

lemma survSig_eq (r : MixedProfile A) (c : (E δ ε η).C) (y : Unit) :
    (E δ ε η).survSig r c y = (E δ ε η).surv r c := by
  show StageGame.expect r (fun a => (G δ ε η).f a c * (G δ ε η).ρ a c y) =
    StageGame.expect r (fun a => (G δ ε η).f a c)
  simp [G, game]

lemma sig_eq (r : MixedProfile A) (c : (E δ ε η).C) (y : Unit) : (E δ ε η).sig r c y = 1 := by
  show StageGame.expect r (fun a => (G δ ε η).ρ a c y) = _
  rw [expect_eq]; simp [G, game]

lemma pay_eq (r : MixedProfile A) (c : (E δ ε η).C) :
    (E δ ε η).pay r c = xIn r * (ε * incumbentPayoff δ .in_ (incumbentOf c)) +
      (1 - xIn r) * (survival ε η .out (incumbentOf c) * incumbentPayoff δ .out (incumbentOf c)) := by
  show StageGame.expect r (fun a => (G δ ε η).f a c * (G δ ε η).v a c) = _
  rw [expect_eq]; rfl

lemma pay_fight (r : MixedProfile A) :
    (E δ ε η).pay r (fight δ ε η) = (1 - xIn r) * ((1 - η) * (2 - δ)) := by
  rw [pay_eq, inc_fight]; simp [incumbentPayoff, survival]

lemma pay_acc (r : MixedProfile A) :
    (E δ ε η).pay r (acc δ ε η) = xIn r * (2 * ε) + (1 - xIn r) * (2 * (1 - η / 2)) := by
  rw [pay_eq, inc_acc]; simp [incumbentPayoff, survival]; ring

lemma surv_fight (r : MixedProfile A) :
    (E δ ε η).surv r (fight δ ε η) = xIn r * ε + (1 - xIn r) * (1 - η) := by
  rw [surv_eq, inc_fight]; rfl

lemma surv_acc (r : MixedProfile A) :
    (E δ ε η).surv r (acc δ ε η) = xIn r * ε + (1 - xIn r) * (1 - η / 2) := by
  rw [surv_eq, inc_acc]; rfl

/-! ## The entrant's best replies -/

lemma tsum_C (g : (E δ ε η).C → ℝ) :
    ∑' c, g c = g (acc δ ε η) + g (fight δ ε η) := by
  rw [tsum_eq_sum (s := {acc δ ε η, fight δ ε η})]
  · rw [Finset.sum_pair acc_ne_fight]
  · intro c hc
    rcases C_cases c with rfl | rfl <;> simp at hc

/-- Probability the unconditional long-run action is Fight. -/
def gF (γ : PMF (E δ ε η).C) : ℝ := (γ (fight δ ε η)).toReal

lemma gacc (γ : PMF (E δ ε η).C) : (γ (acc δ ε η)).toReal = 1 - gF γ := by
  have h1 : ∑' c, (γ c).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top γ c), PMF.tsum_coe]; simp
  rw [tsum_C] at h1
  unfold gF; linarith

lemma dev_eq (α : MixedProfile A) (γ : PMF (E δ ε η).C) (b : EA) :
    (G δ ε η).devPayoff 0 α γ b = (match b with | .in_ => 1 - 2 * gF γ | .out => 0) := by
  unfold StageGame.devPayoff
  show ∑' c : (E δ ε η).C, (γ c).toReal *
    ∫ a, (G δ ε η).u 0 (Function.update a 0 b) c ∂(profileMeasure α) = _
  rw [tsum_C]
  have hconst : ∀ c : (E δ ε η).C, ∫ a, (G δ ε η).u 0 (Function.update a 0 b) c ∂(profileMeasure α)
      = entrantPayoff b (incumbentOf c) := by
    intro c; simp [G, game]
  rw [hconst, hconst, gacc, inc_acc, inc_fight]
  unfold gF
  cases b <;> simp [entrantPayoff] <;> ring

lemma mem_support_iff (μ : Measure EA) (b : EA) : b ∈ μ.support ↔ 0 < μ {b} := by
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro h; exact h {b} ((isOpen_discrete _).mem_nhds rfl)
  · intro h U hU
    exact lt_of_lt_of_le h (measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hU)))

lemma in_pos (α : MixedProfile A) : 0 < (α 0 : Measure EA) {.in_} ↔ 0 < xIn α := by
  unfold xIn
  constructor
  · intro h; exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  · intro h; exact (ENNReal.toReal_pos_iff.1 h).1

lemma out_pos (α : MixedProfile A) : 0 < (α 0 : Measure EA) {.out} ↔ xIn α < 1 := by
  have := out_toReal α
  constructor
  · intro h
    have : 0 < ((α 0 : Measure EA) {.out}).toReal := ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
    linarith
  · intro h
    have h2 : 0 < ((α 0 : Measure EA) {.out}).toReal := by linarith
    exact (ENNReal.toReal_pos_iff.1 h2).1

lemma mem_nash (α : MixedProfile A) (γ : PMF (E δ ε η).C) :
    α ∈ (E δ ε η).resp γ ↔ (gF γ < 1 / 2 → xIn α = 1) ∧ (1 / 2 < gF γ → xIn α = 0) := by
  have hx0 := xIn_nonneg α
  have hx1 := xIn_le_one α
  constructor
  · intro h
    have h0 := h 0
    constructor
    · intro hg
      by_contra hne
      have hlt : xIn α < 1 := lt_of_le_of_ne hx1 hne
      have hmem : EntrantAction.out ∈ (α 0 : Measure EA).support :=
        (mem_support_iff _ _).2 ((out_pos α).2 hlt)
      have := h0 hmem .in_
      rw [dev_eq, dev_eq] at this; simp at this; linarith
    · intro hg
      by_contra hne
      have hlt : 0 < xIn α := lt_of_le_of_ne hx0 (Ne.symm hne)
      have hmem : EntrantAction.in_ ∈ (α 0 : Measure EA).support :=
        (mem_support_iff _ _).2 ((in_pos α).2 hlt)
      have := h0 hmem .out
      rw [dev_eq, dev_eq] at this; simp at this; linarith
  · rintro ⟨h1, h2⟩ i b hb b'
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [mem_support_iff] at hb
    cases b
    · have hx : 0 < xIn α := (in_pos α).1 hb
      have : gF γ ≤ 1 / 2 := by
        by_contra hc; push_neg at hc; have := h2 hc; linarith
      cases b' <;> simp [dev_eq] <;> linarith
    · have hx : xIn α < 1 := (out_pos α).1 hb
      have : 1 / 2 ≤ gF γ := by
        by_contra hc; push_neg at hc; have := h1 hc; linarith
      cases b' <;> simp [dev_eq] <;> linarith

/-! ## Pure profiles and static computations -/

def prof (b : EA) : MixedProfile A := fun _ => ⟨Measure.dirac b, inferInstance⟩

lemma xIn_prof_in : xIn (prof .in_) = 1 := by simp [xIn, prof]
lemma xIn_prof_out : xIn (prof .out) = 0 := by simp [xIn, prof]

lemma gF_pure_fight : @gF δ ε η (PMF.pure (fight δ ε η)) = 1 := by
  unfold gF; simp

lemma gF_pure_acc : @gF δ ε η (PMF.pure (acc δ ε η)) = 0 := by
  unfold gF
  rw [PMF.pure_apply, if_neg]
  · simp
  · intro h; exact acc_ne_fight h.symm

lemma nash_fight_iff (α : MixedProfile A) :
    α ∈ (E δ ε η).resp (PMF.pure (fight δ ε η)) ↔ xIn α = 0 := by
  rw [mem_nash, gF_pure_fight]; constructor
  · rintro ⟨-, h⟩; exact h (by norm_num)
  · intro h; exact ⟨fun h' => by norm_num at h', fun _ => h⟩

lemma nash_acc_iff (α : MixedProfile A) :
    α ∈ (E δ ε η).resp (PMF.pure (acc δ ε η)) ↔ xIn α = 1 := by
  rw [mem_nash, gF_pure_acc]; constructor
  · rintro ⟨h, -⟩; exact h (by norm_num)
  · intro h; exact ⟨fun _ => h, fun h' => by norm_num at h'⟩

lemma sInf_image_const {α : Type*} (S : Set α) (f : α → ℝ) (v : ℝ) (hS : S.Nonempty)
    (hf : ∀ r ∈ S, f r = v) : sInf (f '' S) = v := by
  have : f '' S = {v} := by
    ext x; constructor
    · rintro ⟨r, hr, rfl⟩; exact hf r hr
    · rintro rfl; obtain ⟨r, hr⟩ := hS; exact ⟨r, hr, hf r hr⟩
  rw [this, csInf_singleton]

lemma sSup_image_const {α : Type*} (S : Set α) (f : α → ℝ) (v : ℝ) (hS : S.Nonempty)
    (hf : ∀ r ∈ S, f r = v) : sSup (f '' S) = v := by
  have : f '' S = {v} := by
    ext x; constructor
    · rintro ⟨r, hr, rfl⟩; exact hf r hr
    · rintro rfl; obtain ⟨r, hr⟩ := hS; exact ⟨r, hr, hf r hr⟩
  rw [this, csSup_singleton]

/-- `V̄₀ = 2ε/(1-ε)`. -/
def V0 (ε : ℝ) : ℝ := 2 * ε / (1 - ε)

lemma rv_fight (r : MixedProfile A) (hr : xIn r = 0) (hη : 0 < η) :
    (E δ ε η).repeatedValue 1 r (fight δ ε η) = K δ η := by
  unfold Env.repeatedValue
  rw [pay_fight, surv_fight, hr, K]
  have : (1 : ℝ) - 1 * ((0 : ℝ) * ε + (1 - 0) * (1 - η)) = η := by ring
  rw [this]; ring

lemma rv_acc (r : MixedProfile A) (hr : xIn r = 1) :
    (E δ ε η).repeatedValue 1 r (acc δ ε η) = V0 ε := by
  unfold Env.repeatedValue
  rw [pay_acc, surv_acc, hr, V0]; ring_nf

lemma lowerResp_fight (hη : 0 < η) : (E δ ε η).lowerResp 1 (fight δ ε η) = K δ η :=
  sInf_image_const _ _ _ ⟨prof .out, (nash_fight_iff _).2 xIn_prof_out⟩
    (fun r hr => rv_fight r ((nash_fight_iff r).1 hr) hη)

lemma upperResp_fight (hη : 0 < η) : (E δ ε η).upperResp 1 (fight δ ε η) = K δ η :=
  sSup_image_const _ _ _ ⟨prof .out, (nash_fight_iff _).2 xIn_prof_out⟩
    (fun r hr => rv_fight r ((nash_fight_iff r).1 hr) hη)

lemma lowerResp_acc : (E δ ε η).lowerResp 1 (acc δ ε η) = V0 ε :=
  sInf_image_const _ _ _ ⟨prof .in_, (nash_acc_iff _).2 xIn_prof_in⟩
    (fun r hr => rv_acc r ((nash_acc_iff r).1 hr))

lemma upperResp_acc : (E δ ε η).upperResp 1 (acc δ ε η) = V0 ε :=
  sSup_image_const _ _ _ ⟨prof .in_, (nash_acc_iff _).2 xIn_prof_in⟩
    (fun r hr => rv_acc r ((nash_acc_iff r).1 hr))

/-! ## Part (b): monotonicity -/

lemma xIn_inj : Function.Injective (xIn : MixedProfile A → ℝ) := by
  intro α β h
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  apply Subtype.ext
  apply Measure.ext_of_singleton
  intro b
  cases b
  · have := h; unfold xIn at this
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (α 0 : Measure EA) _)
      (measure_ne_top (β 0 : Measure EA) _)).1 this
  · have h2 : ((α 0 : Measure EA) {.out}).toReal = ((β 0 : Measure EA) {.out}).toReal := by
      rw [out_toReal, out_toReal, h]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (α 0 : Measure EA) _)
      (measure_ne_top (β 0 : Measure EA) _)).1 h2

def profOrder : LinearOrder (MixedProfile A) := LinearOrder.lift' xIn xIn_inj

lemma clip_mono {a b : ℝ} (h : a ≤ b) : clip01 a ≤ clip01 b := by
  unfold clip01; exact max_le_max (le_refl _) (min_le_min (le_refl _) h)

lemma coin_true (β : ℝ) : (coin β true) = ENNReal.ofReal (clip01 β) := by
  unfold coin; simp [PMF.ofFintype_apply]

lemma coin_false (β : ℝ) : (coin β false) = ENNReal.ofReal (1 - clip01 β) := by
  unfold coin; simp [PMF.ofFintype_apply]

lemma clip_nonneg (β : ℝ) : 0 ≤ clip01 β := le_max_left _ _
lemma clip_le_one (β : ℝ) : clip01 β ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma gF_binary_fight (β : ℝ) :
    gF ((E δ ε η).binary β (fight δ ε η)) = clip01 β := by
  unfold gF Env.binary mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  have hne : (fight δ ε η) ≠ (E δ ε η).zero := fun h => acc_ne_fight h.symm
  rw [if_neg hne, coin_true, add_zero, ENNReal.toReal_ofReal (clip_nonneg β)]

lemma gF_binary_acc (β : ℝ) :
    gF ((E δ ε η).binary β (acc δ ε η)) = 0 := by
  unfold gF Env.binary mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  have hne : (fight δ ε η) ≠ (E δ ε η).zero := fun h => acc_ne_fight h.symm
  have hne' : (fight δ ε η) ≠ acc δ ε η := fun h => acc_ne_fight h.symm
  rw [if_neg hne', if_neg hne]; simp

lemma gF_binary_mono (c : (E δ ε η).C) {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) :
    gF ((E δ ε η).binary β₁ c) ≤ gF ((E δ ε η).binary β₂ c) := by
  rcases C_cases c with rfl | rfl
  · rw [gF_binary_acc, gF_binary_acc]
  · rw [gF_binary_fight, gF_binary_fight]; exact clip_mono h

theorem monotone (hη : 0 < η) (hδ1 : δ < 1) (heps : ε < 1 - η) : (G δ ε η).Monotone := by
  refine ⟨profOrder.toLattice, ?_⟩
  let _ := profOrder
  intro c
  have hle : ∀ α β : MixedProfile A, α ≤ β ↔ xIn α ≤ xIn β := fun _ _ => Iff.rfl
  have hlt : ∀ α β : MixedProfile A, α < β ↔ xIn α < xIn β := fun _ _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · intro α β hab
    rw [hlt] at hab
    show (E δ ε η).surv β c < (E δ ε η).surv α c
    rcases C_cases (δ := δ) (ε := ε) (η := η) c with rfl | rfl
    · have : ε < 1 - η / 2 := by linarith
      rw [surv_acc, surv_acc]; nlinarith
    · rw [surv_fight, surv_fight]; nlinarith
  · intro α β hab
    rw [hle] at hab
    show StageGame.expect β _ ≤ StageGame.expect α _
    rw [expect_eq, expect_eq]
    rcases C_cases (δ := δ) (ε := ε) (η := η) c with rfl | rfl
    · simp [G, game, inc_acc, incumbentPayoff]; linarith
    · simp [G, game, inc_fight, incumbentPayoff]
      all_goals nlinarith
  · intro β₁ _ β₂ _ hβ s hs t ht
    have hg := gF_binary_mono (δ := δ) (ε := ε) (η := η) c hβ
    rcases le_total s t with hst | hts
    · rw [inf_eq_left.2 hst, sup_eq_right.2 hst]; exact ⟨hs, ht⟩
    · rcases eq_or_lt_of_le hts with heq | hlt'
      · rw [heq, inf_idem, sup_idem]; exact ⟨hs, heq ▸ ht⟩
      · rw [inf_eq_right.2 hts, sup_eq_left.2 hts]
        rw [hlt] at hlt'
        have hs' := (mem_nash (δ := δ) (ε := ε) (η := η) s _).1 hs
        have ht' := (mem_nash (δ := δ) (ε := ε) (η := η) t _).1 ht
        have g2 : gF ((E δ ε η).binary β₂ c) ≤ 1 / 2 := by
          by_contra hc; push Not at hc; have := hs'.2 hc; linarith [xIn_nonneg t]
        have g1 : 1 / 2 ≤ gF ((E δ ε η).binary β₁ c) := by
          by_contra hc; push Not at hc; have := ht'.1 hc; linarith [xIn_le_one s]
        constructor
        · rw [mem_nash]; constructor
          · intro h'; linarith
          · intro h'; linarith
        · rw [mem_nash]; constructor
          · intro h'; linarith
          · intro h'; linarith


lemma mixBelief_apply {C : Set ℝ} (μ : ℝ) (τ : PMF C) (c x : C) :
    (mixBelief μ τ c x) = ENNReal.ofReal (clip01 μ) * τ x +
      ENNReal.ofReal (1 - clip01 μ) * (PMF.pure c x) := by
  unfold mixBelief
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [coin_true, coin_false]

lemma clip_eq (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : clip01 β = β := by
  unfold clip01; rw [min_eq_right h1, max_eq_right h0]

lemma gF_mix (μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (τ : PMF (E δ ε η).C) :
    gF (mixBelief μ τ (fight δ ε η)) = μ * gF τ + (1 - μ) := by
  unfold gF
  rw [mixBelief_apply, clip_eq μ h0 h1]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
  simp

lemma pay_in_acc : (E δ ε η).pay (prof .in_) (acc δ ε η) = 2 * ε := by
  rw [pay_acc, xIn_prof_in]; ring
lemma pay_in_fight : (E δ ε η).pay (prof .in_) (fight δ ε η) = 0 := by
  rw [pay_fight, xIn_prof_in]; ring
lemma pay_out_acc : (E δ ε η).pay (prof .out) (acc δ ε η) = 2 * (1 - η / 2) := by
  rw [pay_acc, xIn_prof_out]; ring
lemma pay_out_fight : (E δ ε η).pay (prof .out) (fight δ ε η) = (1 - η) * (2 - δ) := by
  rw [pay_fight, xIn_prof_out]; ring
lemma surv_in (c : (E δ ε η).C) : (E δ ε η).surv (prof .in_) c = ε := by
  rcases C_cases c with rfl | rfl
  · rw [surv_acc, xIn_prof_in]; ring
  · rw [surv_fight, xIn_prof_in]; ring
lemma surv_out_acc : (E δ ε η).surv (prof .out) (acc δ ε η) = 1 - η / 2 := by
  rw [surv_acc, xIn_prof_out]; ring
lemma surv_out_fight : (E δ ε η).surv (prof .out) (fight δ ε η) = 1 - η := by
  rw [surv_fight, xIn_prof_out]; ring

lemma nash_in (γ : PMF (E δ ε η).C) (hg : gF γ < 1 / 2) : prof .in_ ∈ (E δ ε η).resp γ := by
  rw [mem_nash]; refine ⟨fun _ => xIn_prof_in, fun h' => by linarith⟩

lemma nash_out (γ : PMF (E δ ε η).C) (hg : 1 / 2 < gF γ) : prof .out ∈ (E δ ε η).resp γ := by
  rw [mem_nash]; refine ⟨fun h' => by linarith, fun _ => xIn_prof_out⟩

/-! ## Clause (1): a Markov equilibrium with payoff `K` -/

end

end ReputationExit.TX



namespace ReputationExit.CPEAux

open MeasureTheory Filter Topology ReputationExit ReputationExit.ChainStore ReputationExit.TX

variable {δ ε η : ℝ}

lemma coe_acc : ((acc δ ε η : (E δ ε η).C) : ℝ) = 0 := rfl
lemma coe_fight : ((fight δ ε η : (E δ ε η).C) : ℝ) = 1 := rfl

/-- The entrant's equilibrium reply: stay out against `F`, enter against `A`. -/
noncomputable def reply (δ ε η : ℝ) : ℝ → (E δ ε η).C → MixedProfile A :=
  fun _ c => if (c : ℝ) = 1 then prof .out else prof .in_

lemma reply_fight (d : ℝ) : reply δ ε η d (fight δ ε η) = prof .out := by
  simp [reply, coe_fight]

lemma reply_acc (d : ℝ) : reply δ ε η d (acc δ ε η) = prof .in_ := by
  simp [reply, coe_acc]

lemma epsS_lt (δ η : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η) :
    epsilonS δ η < 1 - η := by
  have hKη : η * K δ η = (1 - η) * (2 - δ) := by
    unfold K; field_simp
  have hKpos : 0 < K δ η := by
    unfold K; apply div_pos _ hη; nlinarith
  unfold epsilonS
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

theorem main (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (epsilonS δ η)) :
    ∀ d₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ d₂ ∈ Set.Ioo (0 : ℝ) 1, d₁ ≤ d₂ →
      StrongSetLE ((game δ ε η).toEnv.stackelbergSet d₁)
        ((game δ ε η).toEnv.stackelbergSet d₂) := by
  have hεη : ε < 1 - η := hε.2.trans (epsS_lt δ η hδ.1 hδ.2 hη hη3)
  have hε0 : 0 < ε := hε.1
  have hsurv_le : ∀ (r : MixedProfile A) (c : (E δ ε η).C),
      0 ≤ (E δ ε η).surv r c ∧ (E δ ε η).surv r c ≤ 1 - η / 2 := by
    intro r c
    have h0 := xIn_nonneg r
    have h1 := xIn_le_one r
    rcases C_cases c with rfl | rfl
    · rw [surv_acc]; constructor <;> nlinarith [hε0]
    · rw [surv_fight]; constructor <;> nlinarith [hε0]
  have H : PatienceAux.Hyp (E δ ε η) (η / 2) (reply δ ε η) := by
    refine ⟨by linarith, fun r c => (hsurv_le r c).1, fun r c => (hsurv_le r c).2, ?_, ?_, ?_⟩
    · intro r c
      have h0 := xIn_nonneg r
      have h1 := xIn_le_one r
      rcases C_cases c with rfl | rfl
      · rw [pay_acc]; nlinarith [hδ.1, hδ.2]
      · rw [pay_fight]
        exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith [hδ.2]))
    · intro d _ c
      rcases C_cases c with rfl | rfl
      · rw [reply_acc, nash_acc_iff]; exact xIn_prof_in
      · rw [reply_fight, nash_fight_iff]; exact xIn_prof_out
    · intro d _ c r hr
      apply le_of_eq
      unfold Env.repeatedValue
      rcases C_cases c with rfl | rfl
      · rw [reply_acc, pay_acc, surv_acc, pay_acc, surv_acc, xIn_prof_in, (nash_acc_iff r).1 hr]
      · rw [reply_fight, pay_fight, surv_fight, pay_fight, surv_fight, xIn_prof_out,
          (nash_fight_iff r).1 hr]
  have hmono : ∀ d ∈ Set.Ioo (0 : ℝ) 1, StrictMono
      (fun c : (E δ ε η).C => (E δ ε η).surv (reply δ ε η d c) c) := by
    intro d _ c c' hcc'
    have hlt : (c : ℝ) < c' := hcc'
    rcases C_cases c with rfl | rfl <;> rcases C_cases c' with rfl | rfl
    · exact absurd hlt (lt_irrefl _)
    · show (E δ ε η).surv (reply δ ε η d (acc δ ε η)) (acc δ ε η) <
        (E δ ε η).surv (reply δ ε η d (fight δ ε η)) (fight δ ε η)
      rw [reply_acc, reply_fight, surv_acc, surv_fight, xIn_prof_in, xIn_prof_out]
      linarith
    · rw [coe_acc, coe_fight] at hlt; norm_num at hlt
    · exact absurd hlt (lt_irrefl _)
  exact PatienceAux.env_patience H hmono

end ReputationExit.CPEAux


open ReputationExit ReputationExit.ChainStore in
theorem solution (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (epsilonS δ η)) :
    ∀ d₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ d₂ ∈ Set.Ioo (0 : ℝ) 1, d₁ ≤ d₂ →
      StrongSetLE ((game δ ε η).toEnv.stackelbergSet d₁)
        ((game δ ε η).toEnv.stackelbergSet d₂) :=
  ReputationExit.CPEAux.main δ ε η hδ hη hη3 hε
