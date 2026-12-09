-- Prove2me | solution 1 for DynApproxIdx.Main.replay_arena_address_capacity
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:35:25.408016+00:00
-- url     : https://prove2.me/submissions/952f8684-f5e9-4226-acb6-403705bd3ffa

import Definitions.hex_ad.hex_26.Def_DynApproxIdx_Main_ReplayWork

open DynApproxIdx.Main

/-- The probability-free exponential series bounds the term uniformly in k. -/
private theorem polynomial_work (c : ℝ) (e : ℕ) (hc : 1 < c) :
    ∃ d : ℕ, ∀ k s : ℕ, 2 ≤ s → scaleWork c e k s ≤ (s:ℝ)^d := by
  let d : ℕ := ⌈(c+(e:ℝ))/Real.log 2⌉₊
  refine ⟨d,?_⟩
  intro k s hs
  let L := Real.logb 2 s
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs₀ : (0:ℝ) < s := lt_of_lt_of_le zero_lt_one hs₁
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) hs₁
  have hseries : (c^k * L^k)/(k.factorial:ℝ) ≤ Real.exp (c*L) := by
    simpa only [mul_pow] using Real.pow_div_factorial_le_exp (c*L)
      (mul_nonneg (by linarith : 0 ≤ c) hL) k
  have hextra : L^e ≤ Real.exp ((e:ℝ)*L) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hL (by linarith only [Real.add_one_le_exp L]) _
  have hx : (c+(e:ℝ))*L ≤ (d:ℝ)*Real.log s := by
    calc
      _ = ((c+(e:ℝ))/Real.log 2)*Real.log s := by dsimp [L,Real.logb]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.log_nonneg hs₁)
  calc
    scaleWork c e k s ≤ Real.exp (c*L)*Real.exp ((e:ℝ)*L) :=
      mul_le_mul hseries hextra (pow_nonneg hL _) (Real.exp_pos _).le
    _ = Real.exp ((c+(e:ℝ))*L) := by rw [←Real.exp_add,add_mul]
    _ ≤ Real.exp ((d:ℝ)*Real.log s) := Real.exp_le_exp.mpr hx
    _ = _ := by rw [Real.exp_nat_mul,Real.exp_log hs₀]

theorem solution (c : ℝ) (e : ℕ) (hc : 1 < c)
    (K H : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H) (base stride : ℕ) :
    ∃ a : ℕ, ∀ k s m : ℕ, 2 ≤ s →
      (m : ℝ) ≤ H*(1+s+K*s*scaleWork c e k s) →
      let A := base+(stride+1)*(m+1)
      A+1 ≤ s^a ∧ Nat.clog 2 (A+1) ≤ a*Nat.clog 2 s ∧
        ∀ (σ : List Op) (w : ℕ), s ≤ maxLen k σ →
          (a+1)*widthReq k σ ≤ w → A < 2^(w-1) := by
  obtain ⟨d,hw⟩ := polynomial_work c e hc
  let F : ℝ := (base+1:ℕ) + ((stride+1:ℕ):ℝ)*(1+H*(2+K))
  let u := Nat.clog 2 ⌈F⌉₊
  let a := u+(d+1)
  refine ⟨a,?_⟩
  intro k s m hs hm
  let A := base+(stride+1)*(m+1)
  change A+1 ≤ s^a ∧ _
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hsU : (s:ℝ) ≤ (s:ℝ)^(d+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hs₁)
  have hU : (1:ℝ) ≤ (s:ℝ)^(d+1) := one_le_pow₀ hs₁
  have hmult : (s:ℝ)*scaleWork c e k s ≤ (s:ℝ)^(d+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (hw k s hs) (by positivity)
  have hmem : (m:ℝ) ≤ H*(2+K)*(s:ℝ)^(d+1) := by
    apply hm.trans
    rw [mul_assoc H (2+K)]
    apply mul_le_mul_of_nonneg_left _ hH
    nlinarith only [hsU,hU,mul_le_mul_of_nonneg_left hmult hK]
  have haddr : ((A+1:ℕ):ℝ) ≤ F*(s:ℝ)^(d+1) := by
    have hbase := mul_le_mul_of_nonneg_left hU (show (0:ℝ) ≤ (base+1:ℕ) by positivity)
    have hstride := mul_le_mul_of_nonneg_left (add_le_add hmem hU)
      (show (0:ℝ) ≤ (stride+1:ℕ) by positivity)
    dsimp [A,F]
    push_cast at hbase hstride ⊢
    nlinarith only [hbase,hstride]
  have hF : F ≤ (s:ℝ)^u := by
    refine (Nat.le_ceil F).trans ?_
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) ⌈F⌉₊).trans (Nat.pow_le_pow_left hs u)
  have hpol : A+1 ≤ s^a := by
    have hr : ((A+1:ℕ):ℝ) ≤ (s:ℝ)^a := by
      exact haddr.trans (by
        rw [show (s:ℝ)^a = (s:ℝ)^u * (s:ℝ)^(d+1) from pow_add ..]
        exact mul_le_mul_of_nonneg_right hF (by positivity))
    exact_mod_cast hr
  have hexp : A+1 ≤ 2^(a*Nat.clog 2 s) := by
    refine hpol.trans ?_
    rw [Nat.mul_comm a, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) s) a
  refine ⟨hpol,Nat.clog_le_of_le_pow hexp,?_⟩
  intro σ w hscale hwidth
  have hsize : Nat.clog 2 s ≤ widthReq k σ :=
    Nat.clog_mono_right 2 (show s ≤ maxLen k σ + maxWord σ + 3 by omega)
  have hbit := Nat.clog_pos (b:=2) (by decide) (show 1 < s by omega)
  have hmore := Nat.mul_le_mul_left a hsize
  rw [Nat.succ_mul] at hwidth
  apply lt_of_lt_of_le (Nat.lt_of_succ_le hexp)
  exact Nat.pow_le_pow_right (by decide) (by omega)
