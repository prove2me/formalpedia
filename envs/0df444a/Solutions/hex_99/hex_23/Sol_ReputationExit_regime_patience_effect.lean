-- Prove2me | solution 1 for ReputationExit.regime_patience_effect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:44:46.310408+00:00
-- url     : https://prove2.me/submissions/8fd22b04-2133-4269-9a39-65226de39a8d

import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
import Theorems.hex_54.hex_c4.Thm_ReputationExit_proposition_5_v2_regular
import Theorems.hex_e3.hex_43.Thm_ReputationExit_static_zero_cost
import Theorems.hex_08.hex_e9.Thm_ReputationExit_nash_survival_eq_cutoff
import Theorems.hex_23.hex_ea.Thm_ReputationExit_cutoff_survival_threshold
import Theorems.hex_70.hex_3a.Thm_ReputationExit_regime_nash_nonempty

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



namespace ReputationExit.RPEAux

open ReputationExit ReputationExit.PatienceAux MeasureTheory Set Filter Topology

theorem tail_eq' (p : ℝ → ℝ) (hpi : Integrable p) (hp1 : ∫ x, p x = 1) (t : ℝ) :
    1 - ∫ θ in Iic t, p θ = ∫ θ in Ici t, p θ := by
  have h := intervalIntegral.integral_Iic_add_Ioi (μ := volume) (f := p) (b := t)
    hpi.integrableOn hpi.integrableOn
  rw [integral_Ici_eq_integral_Ioi]
  linarith

theorem tail_strict (p : ℝ → ℝ) (hpc : Continuous p) (hppos : ∀ x, 0 < p x)
    (hpi : Integrable p) {s t : ℝ} (hst : s < t) :
    ∫ θ in Ici t, p θ < ∫ θ in Ici s, p θ := by
  have h := intervalIntegral.integral_Ici_sub_Ici' (μ := volume) (f := p) (a := s) (b := t)
    hpi.integrableOn hpi.integrableOn
  have hpos : 0 < ∫ x in s..t, p x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hpc.intervalIntegrable _ _)
      (fun x _ => hppos x) hst
  linarith

theorem tail_pos (p : ℝ → ℝ) (hpc : Continuous p) (hppos : ∀ x, 0 < p x)
    (hpi : Integrable p) (t : ℝ) : 0 < ∫ θ in Ici t, p θ := by
  have h1 := tail_strict p hpc hppos hpi (lt_add_one t)
  have h2 : 0 ≤ ∫ θ in Ici (t + 1), p θ := integral_nonneg fun θ => (hppos θ).le
  linarith

/-- The aggregate attack generated by a cutoff profile is strictly below one. -/
theorem mass_lt_one (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqc : Continuous G.q)
    (hqpos : ∀ x, 0 < G.q x) (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (xs θ : ℝ) :
    G.attackMass ς (RegimeGame.cutoff xs).1 θ < 1 := by
  set b := (xs - θ) / ς with hb
  have e : G.attackMass ς (RegimeGame.cutoff xs).1 θ = ∫ e in Iio b, G.q e := by
    unfold RegimeGame.attackMass
    rw [← integral_indicator measurableSet_Iio]
    congr 1
    funext e
    have hiff : θ + ς * e < xs ↔ e < b := by
      rw [hb, lt_div_iff₀ hς]
      constructor <;> intro h <;> linarith
    by_cases h : e < b
    · have h' : θ + ς * e < xs := hiff.2 h
      simp [RegimeGame.cutoff, Set.indicator, h, h']
    · have h' : ¬ θ + ς * e < xs := fun h'' => h (hiff.1 h'')
      simp [RegimeGame.cutoff, Set.indicator, h, h']
  rw [e, ← integral_Iic_eq_integral_Iio]
  have h1 := tail_eq' G.q hqi hq1 b
  have h2 := tail_pos G.q hqc hqpos hqi b
  linarith

theorem main (G : RegimeGame)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi)
    (hκ : ∀ c ∈ ({0} ∪ Set.Icc clo chi : Set ℝ), G.kappa c ≤ 1) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∀ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Set.Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ →
        StrongSetLE ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁)
          ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) := by
  obtain ⟨ςt, hςt, hP⟩ := proposition_5_v2_regular G hLip hdiff clo chi hclo hchi
  refine ⟨ςt, hςt, fun ς hς hA3 => ?_⟩
  obtain ⟨xstar, θstar, huniq, hanti, hiff⟩ := hP ς hς hA3
  have hA := hA3
  obtain ⟨hqc, hpc, hqpos, hppos, -, -, hqi, hq1, hpi, hp1, -, -, hmu, -⟩ := hA
  have hς0 : 0 < ς := hς.1
  have h0 : (0 : ℝ) ∈ ({0} ∪ Set.Icc clo chi : Set ℝ) := Or.inl rfl
  have hCsub : ({0} ∪ Set.Icc clo chi : Set ℝ) ⊆ Set.Icc 0 chi := by
    rintro x (hx | ⟨h1, h2⟩)
    · rw [Set.mem_singleton_iff.1 hx]; exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, h2⟩
  -- the common survival probability of all Nash replies
  let S : ℝ → ℝ := fun c =>
    if c = 0 then ∫ θ in Ici 1, G.p θ else ∫ θ in Ici (θstar c), G.p θ
  have hsurv : ∀ c : ({0} ∪ Set.Icc clo chi : Set ℝ), ∀ π ∈ G.nash ς (PMF.pure c),
      G.survivalProb ς π.1 = S c := by
    intro c π hπ
    rcases c.2 with hc | hc
    · have hc0 : (c : ℝ) = 0 := Set.mem_singleton_iff.1 hc
      have hceq : c = ⟨0, h0⟩ := Subtype.ext hc0
      rw [hceq] at hπ
      have := (static_zero_cost G hς0 hA3 h0 π hπ hvar (η := (1 - G.mu) / 2)
        (by linarith [hmu.2]) (by linarith [hmu.2])).2.2.1
      rw [this]
      simp [S, hc0]
    · have hc0 : (c : ℝ) ≠ 0 := by linarith [hc.1]
      have h1 := (nash_survival_eq_cutoff G hς0 hA3 c (xstar c) (huniq c hc).2 π hπ).2
      have h2 := (cutoff_survival_threshold G hς0 hA3 hvar (xstar c) (θstar c) (hiff c hc)
        one_pos).1
      rw [h1, h2, tail_eq' G.p hpi hp1]
      simp [S, hc0]
  have hne : ∀ c : ({0} ∪ Set.Icc clo chi : Set ℝ), (G.nash ς (PMF.pure c)).Nonempty :=
    fun c => regime_nash_nonempty G hς0 hA3 hCsub (PMF.pure c)
  let a : ℝ → ({0} ∪ Set.Icc clo chi : Set ℝ) → AttackProfile := fun _ c => (hne c).some
  have hsnn : ∀ (r : AttackProfile), 0 ≤ G.survivalProb ς r.1 := fun r =>
    integral_nonneg fun θ => (hppos θ).le
  have H : Hyp (G.toEnv ς ({0} ∪ Set.Icc clo chi) h0) (1 - ∫ θ in Ici 0, G.p θ) a := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : ∫ θ in Ici 0, G.p θ < 1 := by
        have h1 := tail_strict G.p hpc hppos hpi (show (-1 : ℝ) < 0 by norm_num)
        have h2 : ∫ θ in Ici (-1 : ℝ), G.p θ ≤ ∫ θ, G.p θ :=
          setIntegral_le_integral hpi (Eventually.of_forall fun x => (hppos x).le)
        linarith
      linarith
    · intro r c
      exact hsnn r
    · intro r c
      show G.survivalProb ς r.1 ≤ 1 - (1 - ∫ θ in Ici 0, G.p θ)
      rw [sub_sub_cancel]
      unfold RegimeGame.survivalProb
      refine setIntegral_mono_set hpi.integrableOn
        (Eventually.of_forall fun θ => (hppos θ).le) (LE.le.eventuallyLE ?_)
      intro θ hθ
      have hA0 : 0 ≤ G.attackMass ς r.1 θ :=
        integral_nonneg fun e => mul_nonneg (r.2.2 _).1 (hqpos e).le
      exact le_trans hA0 hθ
    · intro r c
      show 0 ≤ G.survivalProb ς r.1 * (1 - G.kappa c)
      exact mul_nonneg (hsnn r) (by linarith [hκ c c.2])
    · intro δ _ c
      exact (hne c).some_mem
    · intro δ _ c r hr
      show G.survivalProb ς (a δ c).1 * (1 - G.kappa c) /
          (1 - δ * G.survivalProb ς (a δ c).1) ≤
        G.survivalProb ς r.1 * (1 - G.kappa c) / (1 - δ * G.survivalProb ς r.1)
      rw [hsurv c _ (hne c).some_mem, hsurv c r hr]
  have hmono : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, StrictMono
      (fun c : (G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).C =>
        (G.toEnv ς ({0} ∪ Set.Icc clo chi) h0).surv (a δ c) c) := by
    intro δ _ c c' hcc'
    show G.survivalProb ς (a δ c).1 < G.survivalProb ς (a δ c').1
    rw [hsurv c _ (hne c).some_mem, hsurv c' _ (hne c').some_mem]
    have hlt : (c : ℝ) < c' := hcc'
    rcases c'.2 with hc' | hc'
    · have := hCsub c.2
      rw [Set.mem_singleton_iff.1 hc'] at hlt
      linarith [this.1]
    · have hc'0 : (c' : ℝ) ≠ 0 := by linarith [hc'.1]
      have hS' : S c' = ∫ θ in Ici (θstar c'), G.p θ := by simp [S, hc'0]
      rw [hS']
      rcases c.2 with hc | hc
      · have hc0 : (c : ℝ) = 0 := Set.mem_singleton_iff.1 hc
        have hS : S c = ∫ θ in Ici 1, G.p θ := by simp [S, hc0]
        rw [hS]
        have hle : θstar c' ≤ G.attackMass ς (RegimeGame.cutoff (xstar c')).1 (θstar c') :=
          (hiff c' hc' (θstar c')).2 le_rfl
        have hlt1 := mass_lt_one G hς0 hqc hqpos hqi hq1 (xstar c') (θstar c')
        exact tail_strict G.p hpc hppos hpi (by linarith)
      · have hc0 : (c : ℝ) ≠ 0 := by linarith [hc.1]
        have hS : S c = ∫ θ in Ici (θstar c), G.p θ := by simp [S, hc0]
        rw [hS]
        exact tail_strict G.p hpc hppos hpi (hanti hc hc' hlt)
  exact env_patience H hmono

end ReputationExit.RPEAux


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (G : RegimeGame)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi)
    (hκ : ∀ c ∈ ({0} ∪ Set.Icc clo chi : Set ℝ), G.kappa c ≤ 1) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∀ δ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Set.Ioo (0 : ℝ) 1, δ₁ ≤ δ₂ →
        StrongSetLE ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₁)
          ((G.toEnv ς ({0} ∪ Set.Icc clo chi) (Or.inl rfl)).stackelbergSet δ₂) :=
  ReputationExit.RPEAux.main G hLip hdiff hvar clo chi hclo hchi hκ
