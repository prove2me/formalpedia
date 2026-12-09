-- Prove2me | solution 1 for DynApproxIdx.Main.replay_cost_transfer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T12:28:35.980075+00:00
-- url     : https://prove2.me/submissions/afd16188-5ab2-4b09-90f6-1d5b9625cf4f

import Definitions.hex_ad.hex_26.Def_DynApproxIdx_Main_ReplayWork

open DynApproxIdx.Main

private noncomputable def extra (k : ℕ) (σ : List Op) : ℕ → ℝ
  | 0 => 0
  | i+1 => queryCharge k σ i

private theorem extra_nonneg (k : ℕ) (σ : List Op) (j : ℕ) : 0 ≤ extra k σ j := by
  cases j with
  | zero => rfl
  | succ i =>
    simp only [extra, queryCharge]
    cases he : σ[i]? with
    | none => exact le_rfl
    | some op => cases op with
      | ins a x | del a => exact le_rfl
      | qry κ pat => cases κ <;> dsimp <;> positivity

private theorem time_formula (c C : ℝ) (e k : ℕ) (σ : List Op) (j : ℕ) :
    timeBound c e C k σ j = C * (termF c k σ j + extra k σ j) * logN k σ j ^ e := by
  cases j with
  | zero => simp [timeBound, extra]
  | succ i =>
    simp only [timeBound, extra, queryCharge]
    cases he : σ[i]? with
    | none => simp
    | some op => cases op with
      | ins a x | del a => simp
      | qry κ pat => cases κ <;> dsimp <;> ring

private theorem log_budget {k : ℕ} {n : ℝ} (hn : (2 : ℝ)^k ≤ n) :
    (k : ℝ) ≤ Real.logb 2 n := by
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hn
  simpa [Real.logb_pow] using h

private theorem scaled_work (c : ℝ) (hc : 1 < c) (e k : ℕ) (σ : List Op) (j u : ℕ)
    (hu : 2^k ≤ u ∧ u ≤ 2 * nAt k σ j) (hL : 1 ≤ logN k σ j) :
    (2:ℝ)^k * scaleWork c e k u ≤
      (2:ℝ)^e * (termF (4*c) k σ j * logN k σ j ^ e) ∧
    Real.logb 2 u ^ e ≤ (2:ℝ)^e * logN k σ j ^ e := by
  have hpos : 0 < (u : ℝ) := by
    exact_mod_cast (show 0 < u from lt_of_lt_of_le (by positivity : 0 < 2 ^ k) hu.1)
  have hn : (0 : ℝ) < nAt k σ j := by
    have := hu.2
    exact_mod_cast (show 0 < nAt k σ j by
      have : 0 < u := by exact_mod_cast hpos
      omega)
  have hulog : 0 ≤ Real.logb 2 u :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ u by exact_mod_cast hpos))
  have hlog : Real.logb 2 u ≤ 2 * logN k σ j := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos (show (u:ℝ) ≤ 2*(nAt k σ j : ℝ) by exact_mod_cast hu.2)
    rw [Real.logb_mul (by norm_num) hn.ne'] at h
    change 1 ≤ Real.logb 2 (nAt k σ j) at hL
    change _ ≤ 2 * Real.logb 2 (nAt k σ j)
    norm_num at h
    linarith
  have hkpow := pow_le_pow_left₀ hulog hlog k
  have hepow := pow_le_pow_left₀ hulog hlog e
  constructor
  · calc
      _ ≤ (2:ℝ)^k * ((c^k * (2*logN k σ j)^k / (Nat.factorial k:ℝ)) * (2*logN k σ j)^e) := by
        unfold scaleWork
        have hcn : 0 ≤ c := by linarith
        gcongr
      _ = _ := by
        unfold termF
        rw [show 4*c = 2*(c*2) by ring]
        simp only [mul_pow]
        ring
  · simpa only [mul_pow] using hepow

theorem solution (c₀ : ℝ) (hc₀ : 1 < c₀) (e₀ p : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (k : ℕ) (hk : 1 ≤ k) (σ : List Op) (j s t : ℕ)
    (hs : 2 ^ k ≤ s ∧ s ≤ 2 * nAt k σ j) (ht : 2 ^ k ≤ t ∧ t ≤ 2 * nAt k σ j) :
    let C := 8 * D * (2 : ℝ) ^ e₀
    replayTime c₀ e₀ p D k σ j s t ≤ timeBound (4*c₀) (e₀+p) C k σ j ∧
    replaySpace c₀ e₀ p D k σ j s t ≤ spaceBound (4*c₀) (e₀+p) C k σ j := by
  let L := logN k σ j
  let F := termF (4*c₀) k σ j
  let A := (2:ℝ)^e₀
  let n : ℝ := nAt k σ j
  let Q := extra k σ j
  let M : ℝ := if j = 0 then 2^k else 1
  have hkn : 2^k ≤ nAt k σ j := by cases j <;> simp [nAt]
  have hkn' : (2:ℝ)^k ≤ n := by dsimp [n]; exact_mod_cast hkn
  have hpow : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hn : 1 ≤ n := hpow.trans hkn'
  have hkL : (k:ℝ) ≤ L := log_budget hkn'
  have hL : 1 ≤ L := (show (1:ℝ) ≤ k by exact_mod_cast hk).trans hkL
  have hLe : 1 ≤ L^e₀ := one_le_pow₀ hL
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hfac : (0:ℝ) < k.factorial := by positivity
  have hF : 1 ≤ F := by
    change 1 ≤ (4*c₀)^k * L^k / (k.factorial:ℝ)
    apply (le_div_iff₀ hfac).mpr
    rw [one_mul]
    calc
      (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
      _ ≤ L^k := pow_le_pow_left₀ (by positivity) hkL k
      _ ≤ (4*c₀)^k * L^k := le_mul_of_one_le_left (pow_nonneg (by linarith) _) (one_le_pow₀ (by linarith))
  have hdom : 1 ≤ A*(F*L^e₀) := one_le_mul_of_one_le_of_one_le hA (one_le_mul_of_one_le_of_one_le hF hLe)
  have hM : M ≤ (2:ℝ)^k := by dsimp [M]; split <;> first | exact le_rfl | exact hpow
  have hQ : 0 ≤ Q := extra_nonneg k σ j
  have hW (u : ℕ) (hu : 2^k ≤ u) : 0 ≤ scaleWork c₀ e₀ k u := by
    have := Real.logb_nonneg (b := 2) (by norm_num)
      (show (1:ℝ) ≤ u by exact_mod_cast (le_trans (Nat.one_le_two_pow) hu))
    unfold scaleWork
    positivity
  have ⟨hxs, hlog⟩ := scaled_work c₀ hc₀ e₀ k σ j s hs hL
  have hys := (scaled_work c₀ hc₀ e₀ k σ j t ht hL).1
  have h₁ : M * scaleWork c₀ e₀ k s ≤ A*(F*L^e₀) :=
    (mul_le_mul_of_nonneg_right hM (hW s hs.1)).trans hxs
  have h₂ : M * scaleWork c₀ e₀ k t ≤ A*(F*L^e₀) :=
    (mul_le_mul_of_nonneg_right hM (hW t ht.1)).trans hys
  have hw₁ : scaleWork c₀ e₀ k s ≤ A*(F*L^e₀) :=
    (le_mul_of_one_le_left (hW s hs.1) hpow).trans hxs
  have hw₂ : scaleWork c₀ e₀ k t ≤ A*(F*L^e₀) :=
    (le_mul_of_one_le_left (hW t ht.1) hpow).trans hys
  have h₃ : Q * Real.logb 2 s ^ e₀ ≤ Q * (A*L^e₀) := mul_le_mul_of_nonneg_left hlog hQ
  have h₄ : 0 ≤ Q * (A*L^e₀) := by have := hdom; positivity
  have htinner : 1 + M * (scaleWork c₀ e₀ k s + scaleWork c₀ e₀ k t) + Q * Real.logb 2 s ^ e₀
      ≤ 8*A*((F+Q)*L^e₀) := by linarith only [h₁, h₂, h₃, h₄, hdom]
  have hns : (s:ℝ) ≤ 2*n := by dsimp [n]; exact_mod_cast hs.2
  have hnt : (t:ℝ) ≤ 2*n := by dsimp [n]; exact_mod_cast ht.2
  have hs₁ := mul_le_mul hns hw₁ (hW s hs.1) (show (0:ℝ) ≤ 2*n by linarith)
  have hs₂ := mul_le_mul hnt hw₂ (hW t ht.1) (show (0:ℝ) ≤ 2*n by linarith)
  have hs₃ := le_mul_of_one_le_right (show 0 ≤ n by linarith) hdom
  have hsinner : 1+n+s*scaleWork c₀ e₀ k s+t*scaleWork c₀ e₀ k t ≤ 8*A*(n*F*L^e₀) := by
    linarith only [hs₁,hs₂,hs₃,hn]
  have hfactor : 0 ≤ D * L^p := by have hL' := hL; positivity
  constructor
  · calc
      _ ≤ D * L^p * (8*A*((F+Q)*L^e₀)) := mul_le_mul_of_nonneg_left htinner hfactor
      _ = _ := by rw [time_formula, pow_add]; dsimp [A,L,F,Q]; ring
  · calc
      _ ≤ D * L^p * (8*A*(n*F*L^e₀)) := mul_le_mul_of_nonneg_left hsinner hfactor
      _ = _ := by unfold spaceBound; rw [pow_add]; dsimp [A,n,L,F]; ring
