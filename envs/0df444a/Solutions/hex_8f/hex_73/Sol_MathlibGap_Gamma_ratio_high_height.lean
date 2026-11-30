-- Prove2me | solution 1 for MathlibGap.Gamma_ratio_high_height
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T18:37:47.004472+00:00
-- url     : https://prove2.me/submissions/c4db6446-402c-4132-8423-b3badc0fb608

import Mathlib
import Theorems.hex_55.hex_2f.Thm_TaoFivePrimes_rh_high_height_complex_stirling

-- vendored from Solutions.Lib.FourthMoment
section Solutions_Lib_FourthMoment

/-!
Shared definitions for the fourth moment of ζ (Lindelöf milestone 17).

Approximate functional equation (AFE) for `|ζ(1/2+it)|⁴`, with `G(s) = e^{s²}`:

* `gRatio t s = (Γ_ℝ(1/2+s+it) Γ_ℝ(1/2+s−it) / (Γ_ℝ(1/2+it) Γ_ℝ(1/2−it)))²`;
* `Vafe t x = (1/2πi) ∫_{(1)} e^{s²} gRatio t s x^{-s} ds/s`, parametrised by `s = 1 + iy`;
* `afeTerm t (a, b) = d(a) d(b) (ab)^{-1/2} (b/a)^{it} Vafe t (ab)` for `a, b ≥ 1`, else `0`.

The AFE (`Theorems/Local_M17_afe.lean`) says `|ζ(1/2+it)|⁴ = 2 Σ_{a,b} afeTerm t (a,b) + O(e^{-t})`.
-/

open Complex

namespace P2mLib.FourthMoment

/-- The squared ratio of archimedean factors in the AFE for `|ζ(1/2+it)|⁴`. -/
noncomputable def gRatio (t : ℝ) (s : ℂ) : ℂ :=
  (Gammaℝ (1 / 2 + s + t * I) * Gammaℝ (1 / 2 + s - t * I) /
    (Gammaℝ (1 / 2 + t * I) * Gammaℝ (1 / 2 - t * I))) ^ 2

/-- The AFE weight `V_t(x) = (1/2πi) ∫_{(1)} e^{s²} gRatio t s x^{-s} ds/s`, with `s = 1 + iy`. -/
noncomputable def Vafe (t x : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ y : ℝ, cexp ((1 + y * I) ^ 2) * gRatio t (1 + y * I) *
    (x : ℂ) ^ (-(1 + y * I)) / (1 + y * I)

/-- The AFE term `d(a) d(b) (ab)^{-1/2} (b/a)^{it} V_t(ab)` (zero if `a = 0` or `b = 0`). -/
noncomputable def afeTerm (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else
    ((ArithmeticFunction.sigma 0 p.1 : ℕ) : ℂ) * ((ArithmeticFunction.sigma 0 p.2 : ℕ) : ℂ) /
      (Real.sqrt ((p.1 : ℝ) * p.2) : ℂ) * ((p.2 : ℂ) / p.1) ^ ((t : ℂ) * I) *
      Vafe t ((p.1 : ℝ) * p.2)

/-- The smooth plateau weight: `0` outside `[α, β]`, `1` on `[α + Δ, β − Δ]`. -/
noncomputable def plateau (α β Δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - α) / Δ) * Real.smoothTransition ((β - t) / Δ)


/-! ### Milestone 17 blueprint definitions (`docs/missions/lindelof-m17.md`, Section 2)

`d = σ₀`, `γ` is Euler's constant, `e(x) = e^{2πix}`. Junk values outside the intended domain
are documented on each definition. -/

open scoped ContDiff

/-- `W̄(u) = (1/2√π) ∫_u^∞ e^{-v²/4} dv`, so `W̄(u) = W(e^u)`. -/
noncomputable def Wbar (u : ℝ) : ℝ :=
  1 / (2 * Real.sqrt Real.pi) * ∫ v in Set.Ioi u, Real.exp (-v ^ 2 / 4)

/-- The `t`-free cutoff `W(y) = (1/2√π) ∫_{log y}^∞ e^{-v²/4} dv = (1/2πi) ∫_{(1)} e^{s²} y^{-s} ds/s`
for `y > 0`. Junk for `y ≤ 0`: `W(y) = W(|y|)` since `Real.log` is even, and `W(0) = 1/2`. -/
noncomputable def Wcut (y : ℝ) : ℝ := Wbar (Real.log y)

/-- Smooth hyperbola weight `ρ(u) = sT(1/2 − log u / (2 log 2))`: `ρ(u) + ρ(1/u) = 1`,
`ρ = 1` on `(0, 1/2]`, `ρ = 0` on `[2, ∞)`. Junk for `u ≤ 0` (`ρ(0) = 1/2`). -/
noncomputable def rho (u : ℝ) : ℝ :=
  Real.smoothTransition (1 / 2 - Real.log u / (2 * Real.log 2))

/-- Ramanujan sum `c_l(h) = Σ_{d ∣ (l,h)} d μ(l/d)`. At `l = 0` it is `0` (`μ 0 = 0`). -/
def ramanujanSum (l h : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd l h).divisors, (d : ℤ) * ArithmeticFunction.moebius (l / d)

/-- Shifted divisor main term
`Λ_h(x,y) = Σ_{l≥1} c_l(h) l^{-2} (log x + 2γ − 2 log l)(log y + 2γ − 2 log l)`, for `h ≥ 1`,
`x, y > 0`. The `l = 0` summand is `0` (division by `0`). -/
noncomputable def LambdaH (h : ℕ) (x y : ℝ) : ℝ :=
  ∑' l : ℕ, (ramanujanSum l h : ℝ) / (l : ℝ) ^ 2 *
    (Real.log x + 2 * Real.eulerMascheroniConstant - 2 * Real.log l) *
    (Real.log y + 2 * Real.eulerMascheroniConstant - 2 * Real.log l)

/-- Kloosterman sum `S(m,n;c) = Σ_{x ∈ (ℤ/c)ˣ} e((mx + n x̄)/c)` for `c ≥ 1`, written exactly as in
the platform lemmas `ZMod.norm_kloosterman_sum_pow_four_le` and `ZMod.kloosterman_sum_crt`. -/
noncomputable def kloosterman (m n : ℤ) (c : ℕ) [NeZero c] : ℂ :=
  ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m : ZMod c) * (x : ZMod c) + (n : ZMod c) * (x : ZMod c)⁻¹)

/-- Squarefull part `sq(c) = Π_{p² ∣ c} p^{v_p(c)}` (`sq 0 = 1`). -/
def sqPart (c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors.filter (fun p => 2 ≤ c.factorization p), p ^ c.factorization p

/-- `κ(c) = 3^{ω(c)/4} sq(c)^{1/4}`, the loss factor in the Kloosterman bound. -/
noncomputable def kappa (c : ℕ) : ℝ :=
  (3 : ℝ) ^ ((c.primeFactors.card : ℝ) / 4) * (sqPart c : ℝ) ^ (1 / 4 : ℝ)

/-- `w` is a weight on `[T, 4T]` at derivative scale `U`: `C^∞`, `supp w ⊆ [T, 4T]`, and
`|w^{(j)}(t)| ≤ K_j U^{-j}` for all `j, t`. -/
def IsWeight (T U : ℝ) (K : ℕ → ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ Function.support w ⊆ Set.Icc T (4 * T) ∧
    ∀ (j : ℕ) (t : ℝ), |iteratedDeriv j w t| ≤ K j / U ^ j

/-- Term of `𝒜_W`: `d(a) d(b) (ab)^{-1/2} (b/a)^{it} W(4π²ab/t²)` (zero if `a = 0` or `b = 0`);
`afeTerm` with `V_t(ab)` replaced by `W(ab/τ²)`, `τ = t/2π`. -/
noncomputable def awTerm (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else
    ((ArithmeticFunction.sigma 0 p.1 : ℕ) : ℂ) * ((ArithmeticFunction.sigma 0 p.2 : ℕ) : ℂ) /
      (Real.sqrt ((p.1 : ℝ) * p.2) : ℂ) * ((p.2 : ℂ) / p.1) ^ ((t : ℂ) * I) *
      (Wcut (4 * Real.pi ^ 2 * ((p.1 : ℝ) * p.2) / t ^ 2) : ℂ)

/-- `𝒜_W(t) = Σ_{a,b≥1} d(a) d(b) (ab)^{-1/2} (b/a)^{it} W(4π²ab/t²)`. -/
noncomputable def AW (t : ℝ) : ℂ := ∑' p, awTerm t p

/-- Diagonal `𝒟(t) = Σ_{n≥1} d(n)² n^{-1} W(4π²n²/t²)` (the `n = 0` summand is `0`). -/
noncomputable def Ddiag (t : ℝ) : ℝ :=
  ∑' n : ℕ, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n *
    Wcut (4 * Real.pi ^ 2 * (n : ℝ) ^ 2 / t ^ 2)

/-- Off-diagonal kernel `(x(x+h))^{-1/2} (1 + h/x)^{iεt} W(4π²x(x+h)/t²)`, for `h ≥ 1`, `ε = ±1`,
`x > 0`. -/
noncomputable def offKernel (h : ℕ) (ε x t : ℝ) : ℂ :=
  1 / (Real.sqrt (x * (x + h)) : ℂ) * ((1 + h / x : ℝ) : ℂ) ^ ((ε * t : ℝ) * I) *
    (Wcut (4 * Real.pi ^ 2 * (x * (x + h)) / t ^ 2) : ℂ)

/-- `F^ε_{w,h}(x) = (x(x+h))^{-1/2} ∫ w(t) (1 + h/x)^{iεt} W(4π²x(x+h)/t²) dt`. -/
noncomputable def Foff (w : ℝ → ℝ) (h : ℕ) (ε x : ℝ) : ℂ :=
  ∫ t : ℝ, (w t : ℂ) * offKernel h ε x t

/-- Term `(h, n)` of `Off(w)`: `d(n) d(n+h) (F^+_{w,h}(n) + F^-_{w,h}(n))`, zero if `h = 0` or
`n = 0`. -/
noncomputable def offTerm (w : ℝ → ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else
    ((ArithmeticFunction.sigma 0 p.2 : ℕ) : ℂ) * ((ArithmeticFunction.sigma 0 (p.2 + p.1) : ℕ) : ℂ) *
      (Foff w p.1 1 p.2 + Foff w p.1 (-1) p.2)

/-- `Off(w) = Σ_{h≥1} Σ_{ε=±} Σ_{n≥1} d(n) d(n+h) F^ε_{w,h}(n)`, summed over pairs `(h, n)`. -/
noncomputable def Off (w : ℝ → ℝ) : ℂ := ∑' p, offTerm w p

/-- Term `h` of `MT_off(w)`: `Σ_{ε=±} ∫_0^∞ F^ε_{w,h}(x) Λ_h(x, x+h) dx`, zero if `h = 0`. -/
noncomputable def mtOffTerm (w : ℝ → ℝ) (h : ℕ) : ℂ :=
  if h = 0 then 0 else
    ∫ x in Set.Ioi (0 : ℝ), (Foff w h 1 x + Foff w h (-1) x) * (LambdaH h x (x + h) : ℂ)

/-- `MT_off(w) = Σ_{h≥1} Σ_{ε=±} ∫_0^∞ F^ε_{w,h}(x) Λ_h(x, x+h) dx`. -/
noncomputable def MToff (w : ℝ → ℝ) : ℂ := ∑' h, mtOffTerm w h

/-- Statement helper for C4, C5: `I^{ε,e}_h(a,t) = ∫_0^∞ x^{e₁a} (x+h)^{e₂a} (x(x+h))^{-1/2}
(1 + h/x)^{iεt} W(4π²x(x+h)/t²) dx`. -/
noncomputable def mbI (h : ℕ) (ε : ℝ) (e₁ e₂ : ℕ) (a : ℂ) (t : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ ((e₁ : ℂ) * a) * ((x + h : ℝ) : ℂ) ^ ((e₂ : ℂ) * a) *
    offKernel h ε x t

/-- Statement helper for C5: `λ^e_h(a) = Σ_{l≥1} c_l(h) l^{-2} (e^{2γ} l^{-2})^{(e₁+e₂)a}`
(the `l = 0` summand is `0`). -/
noncomputable def lamE (h e₁ e₂ : ℕ) (a : ℂ) : ℂ :=
  ∑' l : ℕ, (ramanujanSum l h : ℂ) / (l : ℂ) ^ 2 *
    ((Real.exp (2 * Real.eulerMascheroniConstant) / (l : ℝ) ^ 2 : ℝ) : ℂ) ^
      (((e₁ + e₂ : ℕ) : ℂ) * a)

/-- Statement helper for C6: `Φ_H(t) = Σ_{1≤h≤H} Σ_{ε=±} ∫_0^∞ (x(x+h))^{-1/2} (1+h/x)^{iεt}
W(4π²x(x+h)/t²) Λ_h(x, x+h) dx`. -/
noncomputable def PhiOff (H t : ℝ) : ℂ :=
  ∑ h ∈ Finset.Icc 1 ⌊H⌋₊, ∫ x in Set.Ioi (0 : ℝ),
    (offKernel h 1 x t + offKernel h (-1) x t) * (LambdaH h x (x + h) : ℂ)

/-- Dyadic partition (A8(a)): `ψ_k(t) = η(t/2^{k+1}) − η(t/2^k)` with `η(t) = sT(2 − t)`. -/
noncomputable def dyadicPsi (k : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t / 2 ^ (k + 1)) - Real.smoothTransition (2 - t / 2 ^ k)

end P2mLib.FourthMoment

end Solutions_Lib_FourthMoment

-- vendored from Solutions.Lib.M17.GammaCore
section Solutions_Lib_M17_GammaCore

open Complex P2mLib.FourthMoment
open scoped ContDiff

namespace M17Gamma

/-! Stirling core shared by A6 and A7: `log Γ(w + iT)` expanded for `|w| ≤ 3T/4`, and the ratio
`Γ(w₁+iT)/Γ(w₂+iT)` it gives. -/

/-- `Log (iT(1+u)) = log T + iπ/2 + Log (1+u)` for `T > 0`, `‖u‖ < 1`. -/
lemma log_split {T : ℝ} (hT : 0 < T) {u : ℂ} (hu : ‖u‖ < 1) :
    Complex.log (T * I * (1 + u)) = (Real.log T + Real.pi / 2 * I) + Complex.log (1 + u) := by
  have hre : 0 < (1 + u).re := by
    have := Complex.abs_re_le_norm u
    simp only [add_re, one_re]; linarith [abs_lt.1 (lt_of_le_of_lt this hu)]
  have h1u : (1 + u) ≠ 0 := fun h => by simp [h] at hre
  have hTI : (T : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hT.ne') I_ne_zero
  have hargTI : ((T : ℂ) * I).arg = Real.pi / 2 := by
    rw [arg_real_mul _ hT, arg_I]
  have harg := (abs_arg_lt_pi_div_two_iff (z := 1 + u)).2 (Or.inl hre)
  rw [log_mul hTI h1u (by rw [hargTI]; constructor <;> linarith [abs_lt.1 harg, Real.pi_pos])]
  congr 1
  apply Complex.ext
  · simp [log_re, Complex.norm_real, abs_of_pos hT]
  · simp [log_im, hargTI]

/-- Stirling around height `T`: `Γ(w+iT) = exp((w-½)L + iT L - iT + ½log 2π + r)` with
`L = log T + iπ/2` and `‖r‖ ≤ 6(1+‖w‖)²/T`, for `T ≥ 4`, `Re w > 0`, `‖w‖ ≤ 3T/4`. -/
lemma gamma_expand {T : ℝ} (hT : 4 ≤ T) {w : ℂ} (hw0 : 0 < w.re) (hw : ‖w‖ ≤ 3 * T / 4) :
    ∃ r : ℂ, ‖r‖ ≤ 6 * (1 + ‖w‖) ^ 2 / T ∧
      Complex.Gamma (w + T * I) = cexp ((w - 1 / 2) * (Real.log T + Real.pi / 2 * I) +
        T * I * (Real.log T + Real.pi / 2 * I) - T * I + (Real.log (2 * Real.pi) : ℂ) / 2 + r) := by
  have hT0 : 0 < T := by linarith
  set z : ℂ := w + T * I with hz
  have hzre : 0 < z.re := by simp [hz, hw0]
  have himw := Complex.abs_im_le_norm w
  have hzim : T / 4 ≤ z.im := by
    simp [hz]; linarith [abs_le.1 himw]
  have hzim1 : 1 ≤ z.im := by linarith
  obtain ⟨ρ, hρ, hΓ⟩ := TaoFivePrimes.rh_high_height_complex_stirling.1 z hzre hzim1
  set u : ℂ := w / (T * I) with hu
  have hTI : (T : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hT0.ne') I_ne_zero
  have hnTI : ‖(T : ℂ) * I‖ = T := by simp [Complex.norm_real, abs_of_pos hT0]
  have hnu : ‖u‖ = ‖w‖ / T := by rw [hu, norm_div, hnTI]
  have hu34 : ‖u‖ ≤ 3 / 4 := by rw [hnu, div_le_iff₀ hT0]; linarith
  have hzu : z = T * I * (1 + u) := by rw [hz, hu, mul_add, mul_div_cancel₀ _ hTI]; ring
  set Λ := Complex.log (1 + u) with hΛ
  have hlog : Complex.log z = (Real.log T + Real.pi / 2 * I) + Λ := by
    rw [hzu]; exact log_split hT0 (by linarith)
  refine ⟨T * I * ((1 + u) * Λ - u) - Λ / 2 + 1 / (12 * z) + ρ, ?_, ?_⟩
  · -- the error bound
    have hΛu : ‖Λ - u‖ ≤ 2 * ‖u‖ ^ 2 := by
      have := norm_log_one_add_sub_self_le (z := u) (by linarith)
      have h4 : (1 - ‖u‖)⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      calc ‖Λ - u‖ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := this
        _ ≤ ‖u‖ ^ 2 * 4 / 2 := by gcongr
        _ = 2 * ‖u‖ ^ 2 := by ring
    have hnu0 : 0 ≤ ‖u‖ := norm_nonneg _
    have hA : ‖(1 + u) * Λ - u‖ ≤ 5 * ‖u‖ ^ 2 := by
      have : (1 + u) * Λ - u = (1 + u) * (Λ - u) + u ^ 2 := by ring
      rw [this]
      calc ‖(1 + u) * (Λ - u) + u ^ 2‖ ≤ ‖1 + u‖ * ‖Λ - u‖ + ‖u‖ ^ 2 := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_pow]
        _ ≤ (1 + ‖u‖) * (2 * ‖u‖ ^ 2) + ‖u‖ ^ 2 := by
            gcongr; exact (norm_add_le _ _).trans (by simp)
        _ ≤ 5 * ‖u‖ ^ 2 := by nlinarith
    have hΛn : ‖Λ‖ ≤ 3 * ‖u‖ := by
      calc ‖Λ‖ = ‖(Λ - u) + u‖ := by ring_nf
        _ ≤ ‖Λ - u‖ + ‖u‖ := norm_add_le _ _
        _ ≤ 3 * ‖u‖ := by nlinarith
    have hzn : T / 4 ≤ ‖z‖ := hzim.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))
    have h12 : ‖1 / (12 * z)‖ ≤ 1 / (3 * T) := by
      rw [norm_div, norm_one, norm_mul]
      simp only [Complex.norm_ofNat]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hρ' : ‖ρ‖ ≤ 4 / T := by
      refine hρ.trans ?_
      rw [div_le_div_iff₀ (by positivity) hT0]
      have : (T / 4) ^ 3 ≤ z.im ^ 3 := by gcongr
      nlinarith [mul_nonneg hT0.le (by nlinarith : (0:ℝ) ≤ T ^ 2 - 16)]
    have hw0' : 0 ≤ ‖w‖ := norm_nonneg _
    calc ‖T * I * ((1 + u) * Λ - u) - Λ / 2 + 1 / (12 * z) + ρ‖
        ≤ ‖(T : ℂ) * I‖ * ‖(1 + u) * Λ - u‖ + ‖Λ‖ / 2 + ‖1 / (12 * z)‖ + ‖ρ‖ := by
          have e1 := norm_add_le (T * I * ((1 + u) * Λ - u) - Λ / 2 + 1 / (12 * z)) ρ
          have e2 := norm_add_le (T * I * ((1 + u) * Λ - u) - Λ / 2) (1 / (12 * z))
          have e3 := norm_sub_le (T * I * ((1 + u) * Λ - u)) (Λ / 2)
          rw [norm_mul, norm_div] at e3; simp only [Complex.norm_ofNat] at e3
          linarith
      _ ≤ T * (5 * ‖u‖ ^ 2) + 3 * ‖u‖ / 2 + 1 / (3 * T) + 4 / T := by
          rw [hnTI]; gcongr
      _ = (5 * ‖w‖ ^ 2 + 3 / 2 * ‖w‖ + 1 / 3 + 4) / T := by
          rw [hnu]; field_simp
      _ ≤ 6 * (1 + ‖w‖) ^ 2 / T := by
          rw [div_le_div_iff_of_pos_right hT0]; nlinarith
  · rw [hΓ]; congr 1
    rw [hlog]
    have : z = w + T * I := hz
    rw [this]
    have hwu : w = T * I * u := by rw [hu, mul_div_cancel₀ _ hTI]
    linear_combination (Λ - 1) * hwu

/-- The Gamma ratio at height `T` against `(iT)^{w₂-w₁}`: `‖Γ(w₁+iT)/Γ(w₂+iT)·e^{(w₂-w₁)L} - 1‖ ≤ ε e^ε`. -/
lemma ratio_bound {T : ℝ} (hT : 4 ≤ T) {w₁ w₂ : ℂ} (h1 : 0 < w₁.re) (h2 : 0 < w₂.re)
    (hw1 : ‖w₁‖ ≤ 3 * T / 4) (hw2 : ‖w₂‖ ≤ 3 * T / 4) :
    ‖Complex.Gamma (w₁ + T * I) / Complex.Gamma (w₂ + T * I) *
        cexp ((w₂ - w₁) * (Real.log T + Real.pi / 2 * I)) - 1‖ ≤
      (6 * (1 + ‖w₁‖) ^ 2 / T + 6 * (1 + ‖w₂‖) ^ 2 / T) *
        Real.exp (6 * (1 + ‖w₁‖) ^ 2 / T + 6 * (1 + ‖w₂‖) ^ 2 / T) := by
  obtain ⟨r₁, hr₁, e₁⟩ := gamma_expand hT h1 hw1
  obtain ⟨r₂, hr₂, e₂⟩ := gamma_expand hT h2 hw2
  have key : Complex.Gamma (w₁ + T * I) / Complex.Gamma (w₂ + T * I) *
      cexp ((w₂ - w₁) * (Real.log T + Real.pi / 2 * I)) = cexp (r₁ - r₂) := by
    rw [e₁, e₂, ← Complex.exp_sub, ← Complex.exp_add]; congr 1; ring
  rw [key]
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (r₁ - r₂) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one] at h
  have hn : ‖r₁ - r₂‖ ≤ 6 * (1 + ‖w₁‖) ^ 2 / T + 6 * (1 + ‖w₂‖) ^ 2 / T :=
    (norm_sub_le _ _).trans (add_le_add hr₁ hr₂)
  exact h.trans (mul_le_mul hn (Real.exp_le_exp.2 hn) (Real.exp_pos _).le
    ((norm_nonneg _).trans hn))

/-- `t^{1/3}` cubed. -/
lemma rpow_third_cube {t : ℝ} (ht : 0 ≤ t) : (t ^ (1 / 3 : ℝ)) ^ 3 = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num

end M17Gamma

end Solutions_Lib_M17_GammaCore

/-- Stirling Gamma ratio at height T, from the M17 GammaCore Lib module. -/
theorem solution {T : ℝ} (hT : 4 ≤ T) {w₁ w₂ : ℂ} (h1 : 0 < w₁.re)
    (h2 : 0 < w₂.re) (hw1 : ‖w₁‖ ≤ 3 * T / 4) (hw2 : ‖w₂‖ ≤ 3 * T / 4) :
    ‖Complex.Gamma (w₁ + T * Complex.I) / Complex.Gamma (w₂ + T * Complex.I) *
        Complex.exp ((w₂ - w₁) * (Real.log T + Real.pi / 2 * Complex.I)) - 1‖ ≤
      (6 * (1 + ‖w₁‖) ^ 2 / T + 6 * (1 + ‖w₂‖) ^ 2 / T) *
        Real.exp (6 * (1 + ‖w₁‖) ^ 2 / T + 6 * (1 + ‖w₂‖) ^ 2 / T) :=
  M17Gamma.ratio_bound hT h1 h2 hw1 hw2
