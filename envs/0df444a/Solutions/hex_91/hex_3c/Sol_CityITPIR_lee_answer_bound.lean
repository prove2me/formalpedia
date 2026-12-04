-- Prove2me | solution 1 for CityITPIR.lee_answer_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T04:04:22.89532+00:00
-- url     : https://prove2.me/submissions/06902e16-38cf-4f77-887b-94e99b7482d3

import Mathlib
import Definitions.hex_3c.hex_3b.Def_CityITPIR
import Theorems.hex_3a.hex_67.Thm_QAlgorithms_DeWolf_nayak_qrac_lower_bound


namespace CityITPIR

open Matrix Finset

/-- `k`-fold Kronecker power, indexed by `Fin k → ι`. -/
def kpow {ι : Type} (k : ℕ) (A : Matrix ι ι ℂ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  fun a b => ∏ r, A (a r) (b r)

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem kpow_mul (k : ℕ) (A B : Matrix ι ι ℂ) : kpow k A * kpow k B = kpow k (A * B) := by
  ext a b
  simp only [kpow, mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

theorem kpow_one (k : ℕ) : kpow k (1 : Matrix ι ι ℂ) = 1 := by
  ext a b
  simp only [kpow, one_apply]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

theorem kpow_conjTranspose (k : ℕ) (A : Matrix ι ι ℂ) : (kpow k A)ᴴ = kpow k Aᴴ := by
  ext a b
  simp [kpow, conjTranspose_apply, star_prod]

theorem kpow_diagonal (k : ℕ) (d : ι → ℂ) :
    kpow k (diagonal d) = diagonal fun a => ∏ r, d (a r) := by
  ext a b
  simp only [kpow, diagonal_apply]
  by_cases h : a = b
  · subst h; simp
  · have : ∃ r, a r ≠ b r := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨r, hr⟩ := this
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

theorem trace_kpow (k : ℕ) (A : Matrix ι ι ℂ) : (kpow k A).trace = A.trace ^ k := by
  simp only [trace, Matrix.diag, kpow]
  have := Fintype.prod_sum (fun (_ : Fin k) (j : ι) => A j j)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [this]

end CityITPIR


namespace CityITPIR

open Finset

variable {J : Type} [Fintype J]

theorem sum_pi_succ (k : ℕ) (F : (Fin (k + 1) → J) → ℝ) :
    ∑ f, F f = ∑ j, ∑ f' : Fin k → J, F (Fin.cons j f') := by
  rw [← (Fin.consEquiv fun _ => J).sum_comp, Fintype.sum_prod_type]
  rfl

theorem iid_moments (p g : J → ℝ) (h1 : ∑ j, p j = 1) (h0 : ∑ j, p j * g j = 0) :
    ∀ k : ℕ, (∑ f : Fin k → J, ∏ r, p (f r)) = 1 ∧
      (∑ f : Fin k → J, (∏ r, p (f r)) * ∑ r, g (f r)) = 0 ∧
      (∑ f : Fin k → J, (∏ r, p (f r)) * (∑ r, g (f r)) ^ 2) = k * ∑ j, p j * g j ^ 2 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨A, B, C⟩ := ih
    simp only [sum_pi_succ, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [← Finset.mul_sum, A, mul_one, h1]
    · have : ∀ j, ∑ f' : Fin k → J, p j * (∏ r, p (f' r)) * (g j + ∑ r, g (f' r)) =
          p j * g j * (∑ f' : Fin k → J, ∏ r, p (f' r)) +
            p j * ∑ f' : Fin k → J, (∏ r, p (f' r)) * ∑ r, g (f' r) := by
        intro j
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f' _ => by ring
      simp_rw [this, A, B, mul_zero, add_zero, mul_one, h0]
    · have : ∀ j, ∑ f' : Fin k → J, p j * (∏ r, p (f' r)) * (g j + ∑ r, g (f' r)) ^ 2 =
          p j * g j ^ 2 * (∑ f' : Fin k → J, ∏ r, p (f' r)) +
            2 * (p j * g j) * (∑ f' : Fin k → J, (∏ r, p (f' r)) * ∑ r, g (f' r)) +
            p j * ∑ f' : Fin k → J, (∏ r, p (f' r)) * (∑ r, g (f' r)) ^ 2 := by
        intro j
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f' _ => by ring
      simp_rw [this, A, B, C, mul_zero, add_zero, mul_one]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1]
      push_cast
      ring

end CityITPIR


namespace CityITPIR

open Matrix QAlgorithms
open scoped ComplexOrder
set_option linter.unusedSectionVars false

/-- Embedding matrix `P : κ × β`, `P a b = [b = e a]`. -/
def embMat {κ β : Type} [DecidableEq β] (e : κ ↪ β) : Matrix κ β ℂ :=
  fun a b => if b = e a then 1 else 0

variable {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β]

theorem embMat_mul_conj (e : κ ↪ β) : embMat e * (embMat e)ᴴ = 1 := by
  ext a a'
  simp only [embMat, mul_apply, conjTranspose_apply, one_apply]
  simp only [apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (e a)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem pad_trace (e : κ ↪ β) (A B : Matrix κ κ ℂ) :
    (((embMat e)ᴴ * A * embMat e) * ((embMat e)ᴴ * B * embMat e)).trace = (A * B).trace := by
  have h := embMat_mul_conj e
  calc (((embMat e)ᴴ * A * embMat e) * ((embMat e)ᴴ * B * embMat e)).trace
      = ((embMat e)ᴴ * (A * embMat e * (embMat e)ᴴ * B * embMat e)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((A * embMat e * (embMat e)ᴴ * B * embMat e) * (embMat e)ᴴ).trace :=
        trace_mul_comm _ _
    _ = (A * (embMat e * (embMat e)ᴴ) * B * (embMat e * (embMat e)ᴴ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (A * B).trace := by rw [h, Matrix.mul_one, Matrix.mul_one]

theorem pad_psd (e : κ ↪ β) {A : Matrix κ κ ℂ} (hA : A.PosSemidef) :
    ((embMat e)ᴴ * A * embMat e).PosSemidef :=
  hA.conjTranspose_mul_mul_same _

theorem pad_density (e : κ ↪ β) {A : Matrix κ κ ℂ} (hA : IsDensityMatrix A) :
    IsDensityMatrix ((embMat e)ᴴ * A * embMat e) := by
  refine ⟨pad_psd e hA.1, ?_⟩
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, embMat_mul_conj, Matrix.mul_one,
    hA.2]

theorem pad_effect (e : κ ↪ β) {M : Matrix κ κ ℂ} (hM : IsEffect M) :
    IsEffect ((embMat e)ᴴ * M * embMat e) := by
  refine ⟨pad_psd e hM.1, ?_⟩
  set P := embMat e
  have hPP : P * Pᴴ = 1 := embMat_mul_conj e
  have key : (1 : Matrix β β ℂ) - Pᴴ * M * P =
      Pᴴ * (1 - M) * P + (1 - Pᴴ * P)ᴴ * (1 - Pᴴ * P) := by
    have h2 : (1 - Pᴴ * P)ᴴ * (1 - Pᴴ * P) = 1 - Pᴴ * P := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul]
      rw [show Pᴴ * P * (Pᴴ * P) = Pᴴ * (P * Pᴴ) * P by simp only [Matrix.mul_assoc], hPP,
        Matrix.mul_one]
      abel
    rw [h2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  rw [key]
  exact (pad_psd e hM.2).add (posSemidef_conjTranspose_mul_self _)

theorem nayak_general {n : ℕ} (ρ : (Fin n → Bool) → Matrix κ κ ℂ) (p : ℝ)
    (hp : 1 / 2 < p) (hp1 : p ≤ 1) (hρ : ∀ x, IsDensityMatrix (ρ x))
    (hM : ∀ i : Fin n, ∃ M : Matrix κ κ ℂ, IsEffect M ∧
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
        (if x i then effectProb M (ρ x) else 1 - effectProb M (ρ x)) ≥ p) :
    (1 - binEntropy2 p) * (n : ℝ) ≤ (Nat.clog 2 (Fintype.card κ) : ℝ) := by
  set m := Nat.clog 2 (Fintype.card κ)
  have hcard : Fintype.card κ ≤ Fintype.card (Qubits m) := by
    simp only [Qubits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_pow_clog (by norm_num) _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  set P := embMat e
  apply DeWolf.nayak_qrac_lower_bound (fun x => Pᴴ * ρ x * P) p hp hp1
  refine ⟨fun x => pad_density e (hρ x), fun i => ?_⟩
  obtain ⟨M, hMe, hMp⟩ := hM i
  refine ⟨Pᴴ * M * P, pad_effect e hMe, ?_⟩
  have : ∀ x, effectProb (Pᴴ * M * P) (Pᴴ * ρ x * P) = effectProb M (ρ x) := by
    intro x; simp only [effectProb]; rw [pad_trace]
  simp_rw [this]
  exact hMp

end CityITPIR


namespace CityITPIR

open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Spectral data of a Hermitian matrix as plain matrices. -/
theorem spectral_data {O : Matrix ι ι ℂ} (hO : O.IsHermitian) :
    ∃ (W : Matrix ι ι ℂ) (lam : ι → ℝ), W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
      O = W * diagonal (fun j => (lam j : ℂ)) * Wᴴ := by
  refine ⟨(hO.eigenvectorUnitary : Matrix ι ι ℂ), hO.eigenvalues, ?_, ?_, ?_⟩
  · have := (hO.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff] at this
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := (hO.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    simpa [Matrix.star_eq_conjTranspose] using this
  · conv_lhs => rw [hO.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]

/-- Trace of `W D Wᴴ ρ` with diagonal `D`. -/
theorem trace_conj_diag (W ρ : Matrix ι ι ℂ) (d : ι → ℂ) :
    (W * diagonal d * Wᴴ * ρ).trace = ∑ j, d j * (Wᴴ * ρ * W) j j := by
  rw [show W * diagonal d * Wᴴ * ρ = W * (diagonal d * Wᴴ * ρ) by
    simp only [Matrix.mul_assoc], trace_mul_comm]
  rw [show diagonal d * Wᴴ * ρ * W = diagonal d * (Wᴴ * ρ * W) by
    simp only [Matrix.mul_assoc]]
  simp [trace, diagonal_mul]

theorem psd_diag_real {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (j : ι) :
    A j j = ((A j j).re : ℂ) ∧ 0 ≤ (A j j).re := by
  have h := hA.diag_nonneg (i := j)
  rw [Complex.nonneg_iff] at h
  refine ⟨Complex.ext (by simp) (by simp [h.2.symm]), h.1⟩

end CityITPIR


namespace CityITPIR

open Matrix QAlgorithms Finset
open scoped ComplexOrder

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_diagonal_mul' {κ : Type} [Fintype κ] [DecidableEq κ] (d : κ → ℂ)
    (X : Matrix κ κ ℂ) : (diagonal d * X).trace = ∑ f, d f * X f f := by
  simp [trace, diagonal_mul]

theorem obs_effect {n : ℕ} (ρ : (Fin n → Bool) → Matrix ι ι ℂ)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (O : Matrix ι ι ℂ) (hO : O.IsHermitian) (V : ℝ)
    (i : Fin n) (hmean : ∀ x, ((O * ρ x).trace).re = if x i then -1 else 1)
    (hvar : ∀ x, ((O * O * ρ x).trace).re ≤ V) (k : ℕ) (hk : 0 < k) :
    ∃ M : Matrix (Fin k → ι) (Fin k → ι) ℂ, IsEffect M ∧
      ∀ x, (if x i then effectProb M (kpow k (ρ x))
        else 1 - effectProb M (kpow k (ρ x))) ≥ 1 - V / k := by
  obtain ⟨W, lam, hWW, hWW', hOeq⟩ := spectral_data hO
  set B := kpow k W with hB
  let good : (Fin k → ι) → Prop := fun f => ∑ r, lam (f r) < 0
  let ind : (Fin k → ι) → ℝ := fun f => if good f then 1 else 0
  set D : Matrix (Fin k → ι) (Fin k → ι) ℂ := diagonal fun f => ((ind f : ℝ) : ℂ) with hD
  have hBB : B * Bᴴ = 1 := by rw [hB, kpow_conjTranspose, kpow_mul, hWW, kpow_one]
  have hBB' : Bᴴ * B = 1 := by rw [hB, kpow_conjTranspose, kpow_mul, hWW', kpow_one]
  have hind01 : ∀ f, 0 ≤ ind f ∧ ind f ≤ 1 := by
    intro f; simp only [ind]; split_ifs <;> norm_num
  have hDpsd : D.PosSemidef := by
    rw [hD, posSemidef_diagonal_iff]
    intro f; exact_mod_cast (hind01 f).1
  have h1Dpsd : (1 - D).PosSemidef := by
    rw [hD, ← diagonal_one, diagonal_sub, posSemidef_diagonal_iff]
    intro f
    have := (hind01 f).2
    change (0 : ℂ) ≤ 1 - ((ind f : ℝ) : ℂ)
    rw [show (1 : ℂ) - ((ind f : ℝ) : ℂ) = (((1 - ind f) : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 - ind f)
  refine ⟨B * D * Bᴴ, ⟨hDpsd.mul_mul_conjTranspose_same B, ?_⟩, fun x => ?_⟩
  · have : (1 : Matrix (Fin k → ι) (Fin k → ι) ℂ) - B * D * Bᴴ = B * (1 - D) * Bᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hBB]
    rw [this]; exact h1Dpsd.mul_mul_conjTranspose_same B
  -- per-database analysis
  set σ := Wᴴ * ρ x * W with hσ
  have hσpsd : σ.PosSemidef := (hρ x).1.conjTranspose_mul_mul_same W
  set p : ι → ℝ := fun j => (σ j j).re with hp
  have hσp : ∀ j, σ j j = ((p j : ℝ) : ℂ) := fun j => (psd_diag_real hσpsd j).1
  have hp0 : ∀ j, 0 ≤ p j := fun j => (psd_diag_real hσpsd j).2
  have hsum1 : ∑ j, p j = 1 := by
    have htr : σ.trace = (ρ x).trace := by
      rw [hσ, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hWW, Matrix.mul_one]
    have : (σ.trace).re = 1 := by rw [htr, (hρ x).2]; simp
    rw [← this, trace, Complex.re_sum]; rfl
  have hmean' : ∑ j, p j * lam j = if x i then -1 else 1 := by
    rw [← hmean x, hOeq, trace_conj_diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hσ, hσp j, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have hvar' : ∑ j, p j * lam j ^ 2 ≤ V := by
    have hOO : O * O = W * diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) * Wᴴ := by
      rw [hOeq]
      rw [show W * diagonal (fun j => (lam j : ℂ)) * Wᴴ * (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ)
          = W * (diagonal (fun j => (lam j : ℂ)) * (Wᴴ * W) * diagonal (fun j => (lam j : ℂ))) * Wᴴ
          by simp only [Matrix.mul_assoc]]
      rw [hWW', Matrix.mul_one, diagonal_mul_diagonal]
      congr 3; funext j; push_cast; ring
    have := hvar x
    rw [hOO, trace_conj_diag, Complex.re_sum] at this
    convert this using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hσ, hσp j, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  -- the effect probability
  have heff : effectProb (B * D * Bᴴ) (kpow k (ρ x)) = ∑ f, ind f * ∏ r, p (f r) := by
    simp only [effectProb]
    rw [show B * D * Bᴴ * kpow k (ρ x) = B * (D * (Bᴴ * kpow k (ρ x))) by
      simp only [Matrix.mul_assoc], trace_mul_comm]
    rw [show D * (Bᴴ * kpow k (ρ x)) * B = D * (Bᴴ * kpow k (ρ x) * B) by
      simp only [Matrix.mul_assoc]]
    rw [hB, kpow_conjTranspose, kpow_mul, kpow_mul, ← hσ]
    rw [trace_diagonal_mul', Complex.re_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [kpow]
    rw [Finset.prod_congr rfl fun r _ => hσp (f r)]
    rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- Chebyshev
  set F : ℝ := if x i then -1 else 1 with hF
  have hF2 : F ^ 2 = 1 := by rw [hF]; split_ifs <;> norm_num
  set g : ι → ℝ := fun j => lam j - F with hg
  have hg0 : ∑ j, p j * g j = 0 := by
    simp only [hg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, hmean', hF]
    ring
  have hg2 : ∑ j, p j * g j ^ 2 ≤ V - 1 := by
    have : ∑ j, p j * g j ^ 2 = ∑ j, p j * lam j ^ 2 - 2 * F * ∑ j, p j * lam j +
        F ^ 2 * ∑ j, p j := by
      simp only [hg, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hsum1, hmean']
    have : F * F = 1 := by rw [← sq, hF2]
    nlinarith
  obtain ⟨hA, -, hC⟩ := iid_moments p g hsum1 hg0 k
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  -- bad indicator bounded by normalized square
  have hbad : ∀ f : Fin k → ι, (if x i then 1 - ind f else ind f) ≤
      (∑ r, g (f r)) ^ 2 / (k : ℝ) ^ 2 := by
    intro f
    have hsg : ∑ r, g (f r) = ∑ r, lam (f r) - k * F := by
      simp [hg, Finset.sum_sub_distrib]
    rw [le_div_iff₀ (by positivity)]
    by_cases hx : x i = true
    · simp only [hx, if_true] at hF ⊢
      simp only [ind, good]
      split_ifs with hgd
      · nlinarith [sq_nonneg (∑ r, g (f r))]
      · push Not at hgd
        rw [hsg, hF]
        nlinarith
    · simp only [hx, if_false, Bool.false_eq_true] at hF ⊢
      simp only [ind, good]
      split_ifs with hgd
      · rw [hsg, hF]
        nlinarith
      · nlinarith [sq_nonneg (∑ r, g (f r))]
  have hfail : (∑ f : Fin k → ι, (∏ r, p (f r)) * (if x i then 1 - ind f else ind f)) ≤ V / k := by
    calc (∑ f : Fin k → ι, (∏ r, p (f r)) * (if x i then 1 - ind f else ind f))
        ≤ ∑ f : Fin k → ι, (∏ r, p (f r)) * ((∑ r, g (f r)) ^ 2 / (k : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun f _ => ?_
          exact mul_le_mul_of_nonneg_left (hbad f) (Finset.prod_nonneg fun r _ => hp0 _)
      _ = (∑ f : Fin k → ι, (∏ r, p (f r)) * (∑ r, g (f r)) ^ 2) / (k : ℝ) ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun f _ => by ring
      _ = k * (∑ j, p j * g j ^ 2) / (k : ℝ) ^ 2 := by rw [hC]
      _ ≤ k * (V - 1) / (k : ℝ) ^ 2 := by gcongr
      _ ≤ V / k := by
          rw [div_le_div_iff₀ (by positivity) hkpos]
          nlinarith
  rw [heff]
  by_cases hx : x i = true
  · simp only [hx, if_true] at hfail ⊢
    have : ∑ f : Fin k → ι, (∏ r, p (f r)) * (1 - ind f) =
        ∑ f : Fin k → ι, ∏ r, p (f r) - ∑ f : Fin k → ι, ind f * ∏ r, p (f r) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun f _ => by ring
    linarith
  · simp only [hx, if_false, Bool.false_eq_true] at hfail ⊢
    have : ∑ f : Fin k → ι, ind f * ∏ r, p (f r) =
        ∑ f : Fin k → ι, (∏ r, p (f r)) * ind f := by
      refine Finset.sum_congr rfl fun f _ => by ring
    rw [this]; linarith

theorem kpow_psd {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (k : ℕ) : (kpow k ρ).PosSemidef := by
  obtain ⟨W, lam, hWW, hWW', hρeq⟩ := spectral_data hρ.isHermitian
  have hdiag : (diagonal fun j => (lam j : ℂ)) = Wᴴ * ρ * W := by
    rw [hρeq]
    simp only [← Matrix.mul_assoc, hWW', Matrix.one_mul]
    rw [Matrix.mul_assoc, hWW', Matrix.mul_one]
  have hpsd : (diagonal fun j => (lam j : ℂ)).PosSemidef := by
    rw [hdiag]; exact hρ.conjTranspose_mul_mul_same W
  rw [hρeq, ← kpow_mul, ← kpow_mul, kpow_diagonal, ← kpow_conjTranspose]
  apply PosSemidef.mul_mul_conjTranspose_same
  rw [posSemidef_diagonal_iff]
  intro a
  exact Finset.prod_nonneg fun r _ => (posSemidef_diagonal_iff.mp hpsd) (a r)

theorem kpow_density {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (k : ℕ) :
    IsDensityMatrix (kpow k ρ) :=
  ⟨kpow_psd hρ.1 k, by rw [trace_kpow, hρ.2, one_pow]⟩

theorem qrac_of_observable {n : ℕ} (ρ : (Fin n → Bool) → Matrix ι ι ℂ)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (V : ℝ) (hV : 0 ≤ V) (k : ℕ) (hVk : 2 * V < k)
    (hobs : ∀ i : Fin n, ∃ O : Matrix ι ι ℂ, O.IsHermitian ∧
      (∀ x, ((O * ρ x).trace).re = if x i then -1 else 1) ∧
      ∀ x, ((O * O * ρ x).trace).re ≤ V) :
    (1 - binEntropy2 (1 - V / k)) * (n : ℝ) ≤ (k : ℝ) * (Nat.clog 2 (Fintype.card ι) : ℝ) := by
  have hk : 0 < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : 1 / 2 < 1 - V / k := by
    have : V / k < 1 / 2 := by rw [div_lt_iff₀ hkr]; linarith
    linarith
  have hp1 : 1 - V / k ≤ 1 := by
    have : 0 ≤ V / k := div_nonneg hV hkr.le
    linarith
  have h := nayak_general (κ := Fin k → ι) (fun x => kpow k (ρ x)) (1 - V / k) hp hp1
    (fun x => kpow_density (hρ x) k) (fun i => by
      obtain ⟨O, hO, hm, hv⟩ := hobs i
      obtain ⟨M, hM, hge⟩ := obs_effect ρ hρ O hO V i hm hv k hk
      refine ⟨M, hM, ?_⟩
      have hsum : ∑ x : Fin n → Bool,
          (if x i then effectProb M (kpow k (ρ x)) else 1 - effectProb M (kpow k (ρ x))) ≥
          ∑ _x : Fin n → Bool, (1 - V / k) := Finset.sum_le_sum fun x _ => hge x
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      calc ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
            (if x i then effectProb M (kpow k (ρ x)) else 1 - effectProb M (kpow k (ρ x)))
          ≥ ((2 : ℝ) ^ n)⁻¹ * (((2 ^ n : ℕ) : ℝ) * (1 - V / k)) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr h2.le)
        _ = 1 - V / k := by push_cast; field_simp)
  refine h.trans ?_
  have hc : Nat.clog 2 (Fintype.card (Fin k → ι)) ≤ k * Nat.clog 2 (Fintype.card ι) := by
    apply Nat.clog_le_of_le_pow
    rw [Fintype.card_fun, Fintype.card_fin, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) _
  exact_mod_cast hc

end CityITPIR


namespace CityITPIR

open Matrix Finset QAlgorithms

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The complexification of a real matrix. -/
noncomputable abbrev cpx (O : Matrix ι ι ℝ) : Matrix ι ι ℂ := O.map (fun t => (t : ℂ))

/-- The (unnormalized-by-`r`) pure state of a real vector. -/
noncomputable def rstate (r : ℝ) (u : ι → ℝ) : Matrix ι ι ℂ :=
  (r : ℂ) • vecMulVec (fun j => (u j : ℂ)) (star fun j => (u j : ℂ))

theorem trace_cpx_rstate (O : Matrix ι ι ℝ) (r : ℝ) (u : ι → ℝ) :
    (cpx O * rstate r u).trace = ((r * ∑ j, ∑ k, O j k * u k * u j : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rstate, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Matrix.map_apply,
    smul_eq_mul]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem cpx_mul (O O' : Matrix ι ι ℝ) : cpx O * cpx O' = cpx (O * O') :=
  (Matrix.map_mul (f := Complex.ofRealHom)).symm

theorem cpx_hermitian {O : Matrix ι ι ℝ} (h : O.IsSymm) : (cpx O).IsHermitian := by
  ext j k
  simp only [conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal]
  rw [h.apply j k]

theorem sq_form {O : Matrix ι ι ℝ} (h : O.IsSymm) (u : ι → ℝ) :
    ∑ j, ∑ k, (O * O) j k * u k * u j = ∑ m, (∑ k, O m k * u k) ^ 2 := by
  calc ∑ j, ∑ k, (O * O) j k * u k * u j
      = ∑ j, ∑ k, ∑ m, (O m j * u j) * (O m k * u k) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [mul_apply, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← h.apply m j]
        ring
    _ = ∑ j, ∑ m, ∑ k, (O m j * u j) * (O m k * u k) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ m, ∑ j, ∑ k, (O m j * u j) * (O m k * u k) := Finset.sum_comm
    _ = ∑ m, (∑ k, O m k * u k) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [sq, Finset.sum_mul_sum]

open scoped ComplexOrder in
theorem rstate_density (r : ℝ) (hr : 0 ≤ r) (u : ι → ℝ) (htr : r * ∑ j, u j ^ 2 = 1) :
    IsDensityMatrix (rstate r u) := by
  refine ⟨?_, ?_⟩
  · unfold rstate
    have h := posSemidef_vecMulVec_self_star (fun j => (u j : ℂ))
    exact h.smul (Complex.zero_le_real.mpr hr)
  · have := trace_cpx_rstate (1 : Matrix ι ι ℝ) r u
    have h1 : cpx (1 : Matrix ι ι ℝ) = 1 := by
      ext j k; simp only [one_apply, Matrix.map_apply]; split_ifs <;> simp
    rw [h1, Matrix.one_mul] at this
    rw [this]
    simp only [one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, ← htr]
    simp [sq]

end CityITPIR


namespace CityITPIR

open Matrix Finset QAlgorithms

set_option linter.unusedSectionVars false

variable {I Ω : Type} [Fintype Ω] {Q A : Fin 2 → Type}
  [∀ s, Fintype (Q s)] [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]

/-- The answer vector `(a, b)` of a 2-server scheme. -/
def pair2 (a : A 0) (b : A 1) : (s : Fin 2) → A s :=
  fun s => Fin.cases a (fun j => Fin.cases b (fun k => k.elim0) j) s

/-- `(-1)^b`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

/-- Number of random strings sending query `q` to server `s` on index `i`. -/
def cnt (P : Scheme (Fin 2) I Ω Q A) (i : I) (s : Fin 2) (q : Q s) : ℕ :=
  (univ.filter fun ω => P.query i ω s = q).card

/-- Basis of the one-copy state: `(server 0, query, answer)` or `(server 1, query, answer)`. -/
abbrev LIdx (Q A : Fin 2 → Type) := (Q 0 × A 0) ⊕ (Q 1 × A 1)

/-- `√(2|Ω|) · |U(x)⟩ = ∑_s ∑_q √(cnt s q) |s, q, a_s(q, x)⟩`. -/
noncomputable def leeVec (P : Scheme (Fin 2) I Ω Q A) (i0 : I) (x : I → Bool) :
    LIdx Q A → ℝ :=
  Sum.elim (fun p => if p.2 = P.answer 0 p.1 x then Real.sqrt (cnt P i0 0 p.1) else 0)
    (fun p => if p.2 = P.answer 1 p.1 x then Real.sqrt (cnt P i0 1 p.1) else 0)

/-- Off-diagonal block of the observable for index `i`. -/
noncomputable def leeG (P : Scheme (Fin 2) I Ω Q A) (i0 i : I) (p : Q 0 × A 0)
    (p' : Q 1 × A 1) : ℝ :=
  (∑ ω, if P.query i ω 0 = p.1 ∧ P.query i ω 1 = p'.1 then
      sgn (P.recon i ω (pair2 p.2 p'.2)) else 0) /
    (Real.sqrt (cnt P i0 0 p.1) * Real.sqrt (cnt P i0 1 p'.1))

/-- The observable `O_i`. -/
noncomputable def leeObs (P : Scheme (Fin 2) I Ω Q A) (i0 i : I) :
    Matrix (LIdx Q A) (LIdx Q A) ℝ :=
  fromBlocks 0 (of fun p p' => leeG P i0 i p p') (of fun p p' => leeG P i0 i p p')ᵀ 0

theorem leeObs_symm (P : Scheme (Fin 2) I Ω Q A) (i0 i : I) : (leeObs P i0 i).IsSymm :=
  IsSymm.fromBlocks (by simp [IsSymm]) rfl (by simp [IsSymm])

theorem cnt_eq (P : Scheme (Fin 2) I Ω Q A) (hp : P.Private) (i i0 : I) (s : Fin 2)
    (q : Q s) : cnt P i s q = cnt P i0 s q := hp s i i0 q

theorem cnt_zero (P : Scheme (Fin 2) I Ω Q A) (hp : P.Private) (i i0 : I) (s : Fin 2)
    (q : Q s) (h : cnt P i0 s q = 0) (ω : Ω) : P.query i ω s ≠ q := by
  intro hq
  rw [← cnt_eq P hp i i0, cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  exact h (Finset.mem_univ ω) hq

theorem sum_cnt (P : Scheme (Fin 2) I Ω Q A) (i0 : I) (s : Fin 2) :
    ∑ q, (cnt P i0 s q : ℝ) = Fintype.card Ω := by
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset Ω)) (t := (univ : Finset (Q s)))
    (f := fun ω => P.query i0 ω s) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at this
  rw [this]; push_cast
  rfl

theorem row0 (P : Scheme (Fin 2) I Ω Q A) (hp : P.Private) (i0 i : I) (x : I → Bool)
    (q : Q 0) (a : A 0) :
    ∑ p' : Q 1 × A 1, leeG P i0 i (q, a) p' * leeVec P i0 x (Sum.inr p') =
      (∑ ω, if P.query i ω 0 = q then
        sgn (P.recon i ω (pair2 a (P.answer 1 (P.query i ω 1) x))) else 0) /
        Real.sqrt (cnt P i0 0 q) := by
  rw [Fintype.sum_prod_type]
  simp only [leeVec, Sum.elim_inr, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  have hterm : ∀ q' : Q 1, leeG P i0 i (q, a) (q', P.answer 1 q' x) *
      Real.sqrt (cnt P i0 1 q') = ∑ ω, if P.query i ω 0 = q ∧ P.query i ω 1 = q' then
        sgn (P.recon i ω (pair2 a (P.answer 1 (P.query i ω 1) x))) /
          Real.sqrt (cnt P i0 0 q) else 0 := by
    intro q'
    by_cases hz : cnt P i0 1 q' = 0
    · rw [hz]; simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]
      symm
      refine Finset.sum_eq_zero fun ω _ => ?_
      rw [if_neg]
      exact fun h => cnt_zero P hp i i0 1 q' hz ω h.2
    · have hb : Real.sqrt (cnt P i0 1 q') ≠ 0 := by
        rw [Real.sqrt_ne_zero']; exact_mod_cast Nat.pos_of_ne_zero hz
      unfold leeG
      rw [← div_div, div_mul_cancel₀ _ hb, Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with h
      · rw [h.2]
      · simp
  rw [Finset.sum_congr rfl fun q' _ => hterm q', Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : P.query i ω 0 = q
  · simp [hA]
  · simp [hA]

theorem row1 (P : Scheme (Fin 2) I Ω Q A) (hp : P.Private) (i0 i : I) (x : I → Bool)
    (q' : Q 1) (a' : A 1) :
    ∑ p : Q 0 × A 0, leeG P i0 i p (q', a') * leeVec P i0 x (Sum.inl p) =
      (∑ ω, if P.query i ω 1 = q' then
        sgn (P.recon i ω (pair2 (P.answer 0 (P.query i ω 0) x) a')) else 0) /
        Real.sqrt (cnt P i0 1 q') := by
  rw [Fintype.sum_prod_type]
  simp only [leeVec, Sum.elim_inl, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  have hterm : ∀ q : Q 0, leeG P i0 i (q, P.answer 0 q x) (q', a') *
      Real.sqrt (cnt P i0 0 q) = ∑ ω, if P.query i ω 1 = q' ∧ P.query i ω 0 = q then
        sgn (P.recon i ω (pair2 (P.answer 0 (P.query i ω 0) x) a')) /
          Real.sqrt (cnt P i0 1 q') else 0 := by
    intro q
    by_cases hz : cnt P i0 0 q = 0
    · rw [hz]; simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]
      symm
      refine Finset.sum_eq_zero fun ω _ => ?_
      rw [if_neg]
      exact fun h => cnt_zero P hp i i0 0 q hz ω h.2
    · have hb : Real.sqrt (cnt P i0 0 q) ≠ 0 := by
        rw [Real.sqrt_ne_zero']; exact_mod_cast Nat.pos_of_ne_zero hz
      unfold leeG
      rw [mul_comm (Real.sqrt _) (Real.sqrt _), ← div_div, div_mul_cancel₀ _ hb, Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : P.query i ω 1 = q' ∧ P.query i ω 0 = q
      · rw [if_pos ⟨h.2, h.1⟩, if_pos h, h.2]
      · rw [if_neg (fun h' => h ⟨h'.2, h'.1⟩), if_neg h]; simp
  rw [Finset.sum_congr rfl fun q _ => hterm q, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : P.query i ω 1 = q'
  · simp [hA]
  · simp [hA]

theorem recon_pair (P : Scheme (Fin 2) I Ω Q A) (hc : P.Correct) (x : I → Bool) (i : I)
    (ω : Ω) : P.recon i ω (pair2 (P.answer 0 (P.query i ω 0) x)
      (P.answer 1 (P.query i ω 1) x)) = x i := by
  have h := hc x i ω
  rw [Scheme.output] at h
  rw [← h]
  congr 1
  funext s
  fin_cases s <;> rfl

theorem rs_inl (P : Scheme (Fin 2) I Ω Q A) (i0 i : I) (u : LIdx Q A → ℝ) (p : Q 0 × A 0) :
    ∑ k, leeObs P i0 i (Sum.inl p) k * u k = ∑ p', leeG P i0 i p p' * u (Sum.inr p') := by
  simp [leeObs, Fintype.sum_sum_type]

theorem rs_inr (P : Scheme (Fin 2) I Ω Q A) (i0 i : I) (u : LIdx Q A → ℝ) (p' : Q 1 × A 1) :
    ∑ k, leeObs P i0 i (Sum.inr p') k * u k = ∑ p, leeG P i0 i p p' * u (Sum.inl p) := by
  simp [leeObs, Fintype.sum_sum_type]

/-- Collapsing `∑_q (∑_ω [q_s(ω) = q] f ω q) / √c_q · √c_q` to `∑_ω f ω (q_s(ω))`. -/
theorem collapse (P : Scheme (Fin 2) I Ω Q A) (hp : P.Private) (i0 i : I) (s : Fin 2)
    (f : Ω → Q s → ℝ) :
    ∑ q, (∑ ω, if P.query i ω s = q then f ω q else 0) / Real.sqrt (cnt P i0 s q) *
      Real.sqrt (cnt P i0 s q) = ∑ ω, f ω (P.query i ω s) := by
  have h : ∀ q, (∑ ω, if P.query i ω s = q then f ω q else 0) / Real.sqrt (cnt P i0 s q) *
      Real.sqrt (cnt P i0 s q) = ∑ ω, if P.query i ω s = q then f ω (P.query i ω s) else 0 := by
    intro q
    by_cases hz : cnt P i0 s q = 0
    · rw [hz]; simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]
      symm
      refine Finset.sum_eq_zero fun ω _ => ?_
      rw [if_neg (cnt_zero P hp i i0 s q hz ω)]
    · have hb : Real.sqrt (cnt P i0 s q) ≠ 0 := by
        rw [Real.sqrt_ne_zero']; exact_mod_cast Nat.pos_of_ne_zero hz
      rw [div_mul_cancel₀ _ hb]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with h' <;> simp [h']
  rw [Finset.sum_congr rfl fun q _ => h q, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp

theorem lee_mean (P : Scheme (Fin 2) I Ω Q A) (hc : P.Correct) (hp : P.Private) (i0 i : I)
    (x : I → Bool) :
    ∑ j, ∑ k, leeObs P i0 i j k * leeVec P i0 x k * leeVec P i0 x j =
      2 * Fintype.card Ω * sgn (x i) := by
  have e1 : ∀ j, ∑ k, leeObs P i0 i j k * leeVec P i0 x k * leeVec P i0 x j =
      (∑ k, leeObs P i0 i j k * leeVec P i0 x k) * leeVec P i0 x j := fun j => by
    rw [Finset.sum_mul]
  simp only [e1]
  rw [Fintype.sum_sum_type]
  simp only [rs_inl, rs_inr, row0 P hp, row1 P hp]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [leeVec, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [collapse P hp i0 i 0 (fun ω q => sgn (P.recon i ω (pair2 (P.answer 0 q x)
      (P.answer 1 (P.query i ω 1) x)))),
    collapse P hp i0 i 1 (fun ω q => sgn (P.recon i ω (pair2 (P.answer 0 (P.query i ω 0) x)
      (P.answer 1 q x))))]
  simp only [recon_pair P hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem row_sq_le (P : Scheme (Fin 2) I Ω Q A) (hp : P.Private) (i0 i : I) (s : Fin 2)
    (q : Q s) (f : Ω → ℝ) (hf : ∀ ω, |f ω| = 1) :
    ((∑ ω, if P.query i ω s = q then f ω else 0) / Real.sqrt (cnt P i0 s q)) ^ 2 ≤
      cnt P i0 s q := by
  have hS : |∑ ω, if P.query i ω s = q then f ω else 0| ≤ cnt P i0 s q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← cnt_eq P hp i i0, cnt, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs <;> simp [hf]
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rcases (Nat.cast_nonneg (α := ℝ) (cnt P i0 s q)).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [div_le_iff₀ h0]
    have := sq_abs (∑ ω, if P.query i ω s = q then f ω else 0)
    rw [← this]
    nlinarith [abs_nonneg (∑ ω, if P.query i ω s = q then f ω else 0)]

theorem lee_var (P : Scheme (Fin 2) I Ω Q A) (hp : P.Private) (i0 i : I) (x : I → Bool) :
    ∑ m, (∑ k, leeObs P i0 i m k * leeVec P i0 x k) ^ 2 ≤
      (Fintype.card (A 0) + Fintype.card (A 1)) * Fintype.card Ω := by
  rw [Fintype.sum_sum_type]
  simp only [rs_inl, rs_inr, row0 P hp, row1 P hp]
  have h0 : ∑ p : Q 0 × A 0, ((∑ ω, if P.query i ω 0 = p.1 then
      sgn (P.recon i ω (pair2 p.2 (P.answer 1 (P.query i ω 1) x))) else 0) /
        Real.sqrt (cnt P i0 0 p.1)) ^ 2 ≤ Fintype.card (A 0) * Fintype.card Ω := by
    refine (Finset.sum_le_sum fun p _ => row_sq_le P hp i0 i 0 p.1 _
      fun ω => abs_sgn _).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_cnt, mul_comm]
  have h1 : ∑ p : Q 1 × A 1, ((∑ ω, if P.query i ω 1 = p.1 then
      sgn (P.recon i ω (pair2 (P.answer 0 (P.query i ω 0) x) p.2)) else 0) /
        Real.sqrt (cnt P i0 1 p.1)) ^ 2 ≤ Fintype.card (A 1) * Fintype.card Ω := by
    refine (Finset.sum_le_sum fun p _ => row_sq_le P hp i0 i 1 p.1 _
      fun ω => abs_sgn _).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_cnt, mul_comm]
  exact (add_le_add h0 h1).trans (le_of_eq (by ring))

theorem lee_norm (P : Scheme (Fin 2) I Ω Q A) (i0 : I) (x : I → Bool) :
    ∑ j, leeVec P i0 x j ^ 2 = 2 * Fintype.card Ω := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, leeVec, Sum.elim_inl, Sum.elim_inr]
  simp only [ite_pow, Real.sq_sqrt (Nat.cast_nonneg _), Finset.sum_ite_eq', Finset.mem_univ,
    if_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [sum_cnt, sum_cnt]; ring

end CityITPIR


namespace CityITPIR

open Matrix Finset QAlgorithms

set_option linter.unusedSectionVars false

theorem binEntropy2_three_quarters : binEntropy2 (3 / 4) ≤ 9 / 11 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : 52 * Real.log 2 ≤ 33 * Real.log 3 := by
    have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 52 ≤ 3 ^ 33 by norm_num)
    rwa [Real.log_pow, Real.log_pow] at h
  have h34 : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]; push_cast; ring
  have h14 : Real.log (1 - 3 / 4) = -(2 * Real.log 2) := by
    rw [show (1 - 3 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [binEntropy2, div_le_iff₀ hl2, Real.binEntropy, Real.log_inv, Real.log_inv, h34, h14]
  linarith

theorem clog_sum_le (a b c d : ℕ) :
    Nat.clog 2 (a * b + c * d) ≤
      Nat.clog 2 a + Nat.clog 2 b + (Nat.clog 2 c + Nat.clog 2 d) + 1 := by
  apply Nat.clog_le_of_le_pow
  have ha := Nat.le_pow_clog (by norm_num : 1 < 2) a
  have hb := Nat.le_pow_clog (by norm_num : 1 < 2) b
  have hc := Nat.le_pow_clog (by norm_num : 1 < 2) c
  have hd := Nat.le_pow_clog (by norm_num : 1 < 2) d
  set x := Nat.clog 2 a + Nat.clog 2 b
  set y := Nat.clog 2 c + Nat.clog 2 d
  have h1 : a * b ≤ 2 ^ x := by rw [pow_add]; exact Nat.mul_le_mul ha hb
  have h2 : c * d ≤ 2 ^ y := by rw [pow_add]; exact Nat.mul_le_mul hc hd
  have h3 : 2 ^ x ≤ 2 ^ (x + y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ y ≤ 2 ^ (x + y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

variable {n : ℕ} {Ω : Type} [Fintype Ω] {Q A : Fin 2 → Type}
  [∀ s, Fintype (Q s)] [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]

theorem answer_bound' [Nonempty Ω] (P : Scheme (Fin 2) (Fin n) Ω Q A) (hc : P.Correct)
    (hp : P.Private) :
    n ≤ 11 * (Fintype.card (A 0) + Fintype.card (A 1)) * (P.commBits + 1) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · omega
  set i0 : Fin n := ⟨0, hn⟩
  obtain ⟨ω0⟩ := ‹Nonempty Ω›
  have hA0 : 0 < Fintype.card (A 0) :=
    Fintype.card_pos_iff.mpr ⟨P.answer 0 (P.query i0 ω0 0) fun _ => false⟩
  set a : ℕ := Fintype.card (A 0) + Fintype.card (A 1) with ha
  have hapos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  set r : ℝ := (2 * Fintype.card Ω)⁻¹ with hr
  set ρ : (Fin n → Bool) → Matrix (LIdx Q A) (LIdx Q A) ℂ := fun x => rstate r (leeVec P i0 x)
  have hρ : ∀ x, IsDensityMatrix (ρ x) := fun x => by
    refine rstate_density r (by positivity) _ ?_
    rw [lee_norm, hr]; field_simp
  have hq := qrac_of_observable ρ hρ ((a : ℝ) / 2) (by positivity) (2 * a)
    (by push_cast; linarith) (fun i => by
      refine ⟨cpx (leeObs P i0 i), cpx_hermitian (leeObs_symm P i0 i), fun x => ?_, fun x => ?_⟩
      · rw [trace_cpx_rstate, Complex.ofReal_re, lee_mean P hc hp, hr]
        field_simp
        unfold sgn; split_ifs <;> ring
      · rw [cpx_mul, trace_cpx_rstate, Complex.ofReal_re, sq_form (leeObs_symm P i0 i)]
        calc r * ∑ m, (∑ k, leeObs P i0 i m k * leeVec P i0 x k) ^ 2
            ≤ r * (a * Fintype.card Ω) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have := lee_var P hp i0 i x
              rw [ha]; push_cast; exact this
          _ = a / 2 := by rw [hr]; field_simp)
  have hp34 : (1 : ℝ) - (a : ℝ) / 2 / ((2 * a : ℕ) : ℝ) = 3 / 4 := by
    push_cast; field_simp; ring
  rw [hp34] at hq
  have hH := binEntropy2_three_quarters
  have hcard : Fintype.card (LIdx Q A) =
      Fintype.card (Q 0) * Fintype.card (A 0) + Fintype.card (Q 1) * Fintype.card (A 1) := by
    simp [LIdx, Fintype.card_sum, Fintype.card_prod]
  have hcl : Nat.clog 2 (Fintype.card (LIdx Q A)) ≤ P.commBits + 1 := by
    rw [hcard, Scheme.commBits, Fin.sum_univ_two]
    exact clog_sum_le _ _ _ _
  have hcl' : (Nat.clog 2 (Fintype.card (LIdx Q A)) : ℝ) ≤ P.commBits + 1 := by
    exact_mod_cast hcl
  have hfin : (n : ℝ) ≤ 11 * a * (P.commBits + 1) := by
    have h1 : (2 / 11 : ℝ) * n ≤ (1 - binEntropy2 (3 / 4)) * n :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h2 : ((2 * a : ℕ) : ℝ) * (Nat.clog 2 (Fintype.card (LIdx Q A)) : ℝ) ≤
        ((2 * a : ℕ) : ℝ) * (P.commBits + 1) :=
      mul_le_mul_of_nonneg_left hcl' (Nat.cast_nonneg _)
    push_cast at h2 hq
    linarith
  exact_mod_cast hfin

end CityITPIR

open CityITPIR

theorem solution {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] {Q A : Fin 2 → Type}
    [∀ s, Fintype (Q s)] [∀ s, DecidableEq (Q s)] [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]
    (P : Scheme (Fin 2) (Fin n) Ω Q A) (hc : P.Correct) (hp : P.Private) :
    n ≤ 11 * (Fintype.card (A 0) + Fintype.card (A 1)) * (P.commBits + 1) :=
  answer_bound' P hc hp
