-- Prove2me | solution 1 for MathlibGap.smoothTransition_iteratedDeriv_bounded
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T18:37:53.554111+00:00
-- url     : https://prove2.me/submissions/c8bf3c7c-4f1e-4f6c-a8e2-adcd4e121d7b

import Mathlib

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

-- vendored from Solutions.Lib.M17.Common
section Solutions_Lib_M17_Common

/-! Shared M17 helpers: facts about `rho` and `smoothTransition`, `kappa ≥ 0`, and the B2 sum
`Bsum`. The Stage 1 theorems live in the sibling modules `Solutions.Lib.M17.<id>`, all in
namespace `P2mLib.M17`. -/

open Complex P2mLib.FourthMoment
open scoped ContDiff

namespace P2mLib.M17

/-- `sT(x) + sT(1 - x) = 1`. -/
theorem smoothTransition_add_one_sub (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  unfold Real.smoothTransition
  have h := Real.smoothTransition.pos_denom x
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div,
    div_self h.ne']

theorem rho_nonneg (u : ℝ) : 0 ≤ rho u := Real.smoothTransition.nonneg _

theorem rho_le_one (u : ℝ) : rho u ≤ 1 := Real.smoothTransition.le_one _

/-- `ρ = 1` on `(0, 1/2]`. -/
theorem rho_eq_one {u : ℝ} (hu : 0 < u) (h : u ≤ 1 / 2) : rho u = 1 := by
  unfold rho
  apply Real.smoothTransition.one_of_one_le
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log u ≤ -Real.log 2 := by
    rw [← Real.log_inv]; exact Real.log_le_log hu (by norm_num; linarith)
  have : Real.log u / (2 * Real.log 2) ≤ -1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- `ρ = 0` on `[2, ∞)`. -/
theorem rho_eq_zero {u : ℝ} (h : 2 ≤ u) : rho u = 0 := by
  unfold rho
  apply Real.smoothTransition.zero_of_nonpos
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) h
  have : 1 / 2 ≤ Real.log u / (2 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-- `ρ` is antitone on `(0, ∞)`. -/
theorem rho_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : rho v ≤ rho u := by
  unfold rho
  apply Real.smoothTransition.monotone
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := div_le_div_of_nonneg_right (Real.log_le_log hu huv) (by positivity : 0 ≤ 2 * Real.log 2)
  linarith

/-- `ρ(u) + ρ(1/u) = 1`. -/
theorem rho_add_rho_inv (u : ℝ) : rho u + rho u⁻¹ = 1 := by
  unfold rho
  rw [Real.log_inv]
  convert smoothTransition_add_one_sub (1 / 2 - Real.log u / (2 * Real.log 2)) using 3
  ring

/-- Every derivative of `smoothTransition` is bounded: it is continuous, and locally constant
off `[0, 1]`. -/
lemma smoothTransition_iteratedDeriv_bounded (j : ℕ) :
    ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv j Real.smoothTransition x| ≤ M := by
  have hc : Continuous (iteratedDeriv j Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_iteratedDeriv j (mod_cast le_top)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M₀ 1, fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have hev : Real.smoothTransition =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs <;> simp
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.norm_eq_abs _ ▸ hM₀ x ⟨hx, hx1⟩).trans (le_max_left _ _)
  · have hev : Real.smoothTransition =ᶠ[nhds x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx1] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs <;> simp

lemma kappa_nonneg (c : ℕ) : 0 ≤ kappa c := by
  unfold kappa; positivity

/-- The B2 sum `Σ_{1 ≤ k ≤ 2Z} ρ(k²/Z)/k`. -/
noncomputable def Bsum (Z : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 ⌊2 * Z⌋₊, rho ((k : ℝ) ^ 2 / Z) / k

end P2mLib.M17

end Solutions_Lib_M17_Common

/-- Every derivative of smoothTransition is bounded, from the M17 Common Lib module. -/
theorem solution (j : ℕ) :
    ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv j Real.smoothTransition x| ≤ M :=
  P2mLib.M17.smoothTransition_iteratedDeriv_bounded j
