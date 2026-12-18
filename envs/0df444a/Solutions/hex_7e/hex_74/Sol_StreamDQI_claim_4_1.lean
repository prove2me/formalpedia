-- Prove2me | solution 1 for StreamDQI.claim_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:57:01.523664+00:00
-- url     : https://prove2.me/submissions/9cd6c673-7a22-43a2-93ef-1452b178fe75

import Mathlib
import Definitions.hex_01.hex_ae.Def_StreamDQI_DQIState

set_option autoImplicit false

open StreamDQI

namespace C41Aux

variable {q ℓ : ℕ} [Fact q.Prime]

lemma omega_eq (x : ZMod q) : omegaPow q x = (ZMod.stdAddChar x : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  simp [omegaPow]

lemma char_sum_prod (ψ : AddChar (ZMod q) ℂ) (f : Fin ℓ → ZMod q) (s : Finset (Fin ℓ)) :
    ψ (∑ j ∈ s, f j) = ∏ j ∈ s, ψ (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma prod_sum_univ'' {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] {R : Type*} [CommSemiring R]
    (f : ∀ i, β i → R) :
    ∏ i, ∑ j, f i j = ∑ x : ∀ i, β i, ∏ i, f i (x i) := by
  rw [Finset.prod_univ_sum]
  simp

/-- Orthogonality of the characters of `𝔽_q^ℓ`. -/
lemma char_sum (e : Sym q ℓ) :
    ∑ c : Sym q ℓ, omegaPow q (dotSym e c) = if e = 0 then (q : ℂ) ^ ℓ else 0 := by
  have hprim := ZMod.isPrimitive_stdAddChar q
  have h1 : ∀ c : Sym q ℓ, omegaPow q (dotSym e c) = ∏ j, (ZMod.stdAddChar (c j * e j) : ℂ) := by
    intro c
    rw [omega_eq, dotSym, char_sum_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_comm]
  simp only [h1]
  rw [← prod_sum_univ'' (fun (j : Fin ℓ) (x : ZMod q) => (ZMod.stdAddChar (x * e j) : ℂ))]
  simp only [AddChar.sum_mulShift _ hprim, ZMod.card]
  by_cases he : e = 0
  · subst he; simp
  · rw [if_neg he]
    obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
      by_contra hc; push_neg at hc; exact he (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma normSq_eq' {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) = ∑ x, starRingEnd ℂ (v x) * v x := by
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.conj_mul']

/-- Plancherel for `F_Σ`. -/
lemma fourier_norm (v : Sym q ℓ → ℂ) :
    ∑ e, ‖fourierSym v e‖ ^ 2 = ∑ c, ‖v c‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [normSq_eq', normSq_eq']
  simp only [fourierSym, map_mul, Complex.conj_ofReal, map_sum]
  set K : ℝ := (Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ with hK
  have hK2 : (K : ℂ) * K * (q : ℂ) ^ ℓ = 1 := by
    have hq : (0 : ℝ) < (q : ℝ) ^ ℓ := by
      have := (Fact.out : q.Prime).pos
      positivity
    have : K * K * (q : ℝ) ^ ℓ = 1 := by
      rw [hK, ← mul_inv, Real.mul_self_sqrt hq.le, inv_mul_cancel₀ hq.ne']
    exact_mod_cast this
  have hconj : ∀ e c : Sym q ℓ, starRingEnd ℂ (omegaPow q (-dotSym e c)) = omegaPow q (dotSym e c) := by
    intro e c
    rw [omega_eq, omega_eq, ← AddChar.map_neg_eq_conj, neg_neg]
  have hmul : ∀ e c c' : Sym q ℓ, omegaPow q (dotSym e c) * omegaPow q (-dotSym e c') =
      omegaPow q (dotSym (c - c') e) := by
    intro e c c'
    rw [omega_eq, omega_eq, omega_eq, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [dotSym, Pi.sub_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [hconj]
  have hexp : ∀ e : Sym q ℓ, (K : ℂ) * (∑ c, omegaPow q (dotSym e c) * starRingEnd ℂ (v c)) *
      ((K : ℂ) * ∑ c', omegaPow q (-dotSym e c') * v c') =
      (K : ℂ) * K * ∑ c, ∑ c', starRingEnd ℂ (v c) * v c' * omegaPow q (dotSym (c - c') e) := by
    intro e
    rw [show (K : ℂ) * (∑ c, omegaPow q (dotSym e c) * starRingEnd ℂ (v c)) *
        ((K : ℂ) * ∑ c', omegaPow q (-dotSym e c') * v c') =
        (K : ℂ) * K * ((∑ c, omegaPow q (dotSym e c) * starRingEnd ℂ (v c)) *
          ∑ c', omegaPow q (-dotSym e c') * v c') by ring, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [← hmul e c c']
    ring
  simp only [hexp]
  rw [← Finset.mul_sum]
  have hswap : ∑ e : Sym q ℓ, ∑ c : Sym q ℓ, ∑ c' : Sym q ℓ,
      starRingEnd ℂ (v c) * v c' * omegaPow q (dotSym (c - c') e) =
      ∑ c : Sym q ℓ, ∑ c' : Sym q ℓ, ∑ e : Sym q ℓ,
        starRingEnd ℂ (v c) * v c' * omegaPow q (dotSym (c - c') e) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  rw [hswap]
  have hinner : ∀ c : Sym q ℓ, ∑ c' : Sym q ℓ, ∑ e : Sym q ℓ,
      starRingEnd ℂ (v c) * v c' * omegaPow q (dotSym (c - c') e) =
      starRingEnd ℂ (v c) * v c * (q : ℂ) ^ ℓ := by
    intro c
    simp only [← Finset.mul_sum, char_sum, sub_eq_zero]
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'
      rw [if_neg (Ne.symm hc'), mul_zero]
    · intro h; exact absurd (Finset.mem_univ c) h
  simp only [hinner]
  rw [← Finset.sum_mul, show (K : ℂ) * K * ((∑ c, starRingEnd ℂ (v c) * v c) * (q : ℂ) ^ ℓ) =
    ((K : ℂ) * K * (q : ℂ) ^ ℓ) * ∑ c, starRingEnd ℂ (v c) * v c by ring, hK2, one_mul]

end C41Aux

namespace C41Aux

variable {q ℓ : ℕ} [Fact q.Prime]

lemma card_sym : Fintype.card (Sym q ℓ) = q ^ ℓ := by
  simp [StreamDQI.Sym, Fintype.card_fun, ZMod.card]

lemma card_S_real (hq : 3 ≤ q) (S : Fin (q - 1) → Finset (Sym q ℓ)) (hS : IsInstance S)
    (i : Fin (q - 1)) : ((S i).card : ℝ) = ((q : ℝ) ^ ℓ - 1) / 2 := by
  rw [hS i]
  have hodd : Odd q := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have hoddp : Odd (q ^ ℓ) := hodd.pow
  obtain ⟨k, hk⟩ := hoddp
  have : (q ^ ℓ - 1) / 2 = k := by omega
  rw [this]
  have h2 : ((q ^ ℓ : ℕ) : ℝ) = 2 * k + 1 := by exact_mod_cast hk
  push_cast at h2
  linarith

lemma rho_props (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) : 0 < rhoL q ℓ ∧ rhoL q ℓ < 1 / 2 ∧
    rhoL q ℓ * (q : ℝ) ^ ℓ = ((q : ℝ) ^ ℓ - 1) / 2 := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hql : (1 : ℝ) < (q : ℝ) ^ ℓ := one_lt_pow₀ (by linarith) (by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) ^ ℓ := by positivity
  unfold rhoL
  refine ⟨div_pos (by linarith) (by positivity), ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · field_simp

lemma hHat_zero (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) (S : Fin (q - 1) → Finset (Sym q ℓ)) (hS : IsInstance S)
    (i : Fin (q - 1)) : hHat S i 0 = 0 := by
  obtain ⟨hρ0, hρ1, hρq⟩ := rho_props (q := q) (ℓ := ℓ) hq hℓ
  have hω0 : ∀ c : Sym q ℓ, omegaPow q (-dotSym 0 c) = 1 := by
    intro c
    have : dotSym (0 : Sym q ℓ) c = 0 := by simp [dotSym]
    rw [this, neg_zero, omega_eq, AddChar.map_zero_eq_one]
  unfold hHat fourierSym
  simp only [hω0, one_mul]
  have h1 : ∑ x : Sym q ℓ, (if x ∈ S i then (1 : ℝ) else 0) = ((S i).card : ℝ) := by
    rw [Finset.sum_boole]
    congr
    ext x; simp
  have hg : ∑ z, gFun S i z = 0 := by
    unfold gFun
    rw [← Finset.sum_div, Finset.sum_sub_distrib, h1, card_S_real hq S hS i, Finset.sum_const,
      Finset.card_univ, card_sym, nsmul_eq_mul]
    push_cast
    rw [mul_comm ((q : ℝ) ^ ℓ), hρq, sub_self, zero_div]
  have hsum : ∑ c : Sym q ℓ, hVec S i c = 0 := by
    unfold hVec
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, hg, mul_zero, Complex.ofReal_zero]
  rw [hsum, mul_zero]

lemma hVec_norm (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) (S : Fin (q - 1) → Finset (Sym q ℓ))
    (hS : IsInstance S) (i : Fin (q - 1)) : ∑ c, ‖hVec S i c‖ ^ 2 = 1 := by
  obtain ⟨hρ0, hρ1, hρq⟩ := rho_props (q := q) (ℓ := ℓ) hq hℓ
  set ρ := rhoL q ℓ with hρ
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) ^ ℓ := by positivity
  have hd : 0 < ρ * (1 - ρ) := by nlinarith
  have hterm : ∀ c : Sym q ℓ, ‖hVec S i c‖ ^ 2 =
      ((q : ℝ) ^ ℓ)⁻¹ * ((if c ∈ S i then (1 : ℝ) else 0) * (1 - 2 * ρ) + ρ ^ 2) / (ρ * (1 - ρ)) := by
    intro c
    unfold hVec gFun
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt hqpos.le, div_pow, Real.sq_sqrt hd.le]
    have : ((if c ∈ S i then (1 : ℝ) else 0) - ρ) ^ 2 =
        (if c ∈ S i then (1 : ℝ) else 0) * (1 - 2 * ρ) + ρ ^ 2 := by
      split_ifs <;> ring
    rw [this]
    ring
  simp only [hterm]
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  have h1 : ∑ x : Sym q ℓ, (if x ∈ S i then (1 : ℝ) else 0) = ((S i).card : ℝ) := by
    rw [Finset.sum_boole]
    congr
    ext x; simp
  rw [h1, card_S_real hq S hS i, Finset.sum_const, Finset.card_univ, card_sym, nsmul_eq_mul]
  push_cast
  have hρq' : ((q : ℝ) ^ ℓ - 1) / 2 = ρ * (q : ℝ) ^ ℓ := hρq.symm
  rw [hρq']
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  have hρne : ρ ≠ 0 := by linarith
  field_simp
  ring

lemma hHat_norm (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) (S : Fin (q - 1) → Finset (Sym q ℓ))
    (hS : IsInstance S) (i : Fin (q - 1)) : ∑ z, ‖hHat S i z‖ ^ 2 = 1 := by
  unfold hHat
  rw [fourier_norm]
  exact hVec_norm hq hℓ S hS i

end C41Aux

namespace C41Aux

variable {q ℓ : ℕ} [Fact q.Prime]

/-- Squared amplitudes of one site. -/
lemma site_sq (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) (lam : ℝ) (hθ0 : 0 ≤ thetaOf q ℓ lam)
    (hθ1 : thetaOf q ℓ lam ≤ 1) (S : Fin (q - 1) → Finset (Sym q ℓ)) (hS : IsInstance S)
    (i : Fin (q - 1)) (z : Sym q ℓ) :
    ‖((Real.sqrt (1 - thetaOf q ℓ lam) : ℝ) : ℂ) * (if z = 0 then 1 else 0) +
        ((Real.sqrt (thetaOf q ℓ lam) : ℝ) : ℂ) * hHat S i z‖ ^ 2 =
      if z = 0 then 1 - thetaOf q ℓ lam else thetaOf q ℓ lam * ‖hHat S i z‖ ^ 2 := by
  by_cases hz : z = 0
  · subst hz
    rw [hHat_zero hq hℓ S hS i]
    simp only [if_true, mul_one, mul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by linarith)]
  · simp only [hz, if_false, mul_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    rw [Real.sq_sqrt hθ0]

lemma site_sum (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) (S : Fin (q - 1) → Finset (Sym q ℓ)) (hS : IsInstance S)
    (i : Fin (q - 1)) (θ A : ℝ) :
    ∑ z : Sym q ℓ, (if z = 0 then A else θ * ‖hHat S i z‖ ^ 2) = A + θ := by
  have h : ∀ z : Sym q ℓ, (if z = 0 then A else θ * ‖hHat S i z‖ ^ 2) =
      (if z = 0 then A - θ * ‖hHat S i z‖ ^ 2 else 0) + θ * ‖hHat S i z‖ ^ 2 := by
    intro z; split_ifs <;> ring
  simp only [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum, hHat_norm hq hℓ S hS i,
    hHat_zero hq hℓ S hS i]
  simp

lemma prod_sum_sym (f : Fin (q - 1) → Sym q ℓ → ℝ) :
    ∑ e : Fin (q - 1) → Sym q ℓ, ∏ i, f i (e i) = ∏ i, ∑ z, f i z :=
  (prod_sum_univ'' f).symm

lemma blockWt_pow (s : ℝ) (e : Fin (q - 1) → Sym q ℓ) :
    s ^ blockWt e = ∏ i, (if e i = 0 then 1 else s) := by
  classical
  unfold blockWt
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]

end C41Aux

namespace C41Aux

variable {q ℓ : ℕ} [Fact q.Prime]

lemma theta_bounds (hq : 3 ≤ q) (lam : ℝ) (hlam : 0 < lam) (hlam' : lam < 1 / 4) :
    0 ≤ thetaOf q ℓ lam ∧ thetaOf q ℓ lam ≤ lam := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqℓ : (1 : ℝ) ≤ (q : ℝ) ^ ℓ := one_le_pow₀ (by linarith)
  have h1 : ((q : ℝ) ^ ℓ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hqℓ
  have h0 : 0 ≤ ((q : ℝ) ^ ℓ)⁻¹ := by positivity
  have h2 : ((q : ℝ) ^ ℓ)⁻¹ ^ 2 ≤ 1 := by nlinarith
  unfold thetaOf
  constructor <;> nlinarith [sq_nonneg (((q : ℝ) ^ ℓ)⁻¹)]

lemma psi_sq (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) (lam : ℝ) (hθ0 : 0 ≤ thetaOf q ℓ lam)
    (hθ1 : thetaOf q ℓ lam ≤ 1) (S : Fin (q - 1) → Finset (Sym q ℓ)) (hS : IsInstance S)
    (e : Fin (q - 1) → Sym q ℓ) :
    ‖PsiState lam S e‖ ^ 2 =
      ∏ i, (if e i = 0 then 1 - thetaOf q ℓ lam else thetaOf q ℓ lam * ‖hHat S i (e i)‖ ^ 2) := by
  unfold PsiState
  rw [norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact site_sq hq hℓ lam hθ0 hθ1 S hS i (e i)

lemma psi_norm (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) (lam : ℝ) (hθ0 : 0 ≤ thetaOf q ℓ lam)
    (hθ1 : thetaOf q ℓ lam ≤ 1) (S : Fin (q - 1) → Finset (Sym q ℓ)) (hS : IsInstance S) :
    ∑ e, ‖PsiState lam S e‖ ^ 2 = 1 := by
  simp only [psi_sq hq hℓ lam hθ0 hθ1 S hS]
  rw [prod_sum_sym (fun i z => if z = 0 then 1 - thetaOf q ℓ lam
    else thetaOf q ℓ lam * ‖hHat S i z‖ ^ 2)]
  simp only [site_sum hq hℓ S hS]
  simp

lemma psi_weighted (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) (lam : ℝ) (hθ0 : 0 ≤ thetaOf q ℓ lam)
    (hθ1 : thetaOf q ℓ lam ≤ 1) (S : Fin (q - 1) → Finset (Sym q ℓ)) (hS : IsInstance S)
    (s : ℝ) :
    ∑ e, s ^ blockWt e * ‖PsiState lam S e‖ ^ 2 =
      (1 - thetaOf q ℓ lam + s * thetaOf q ℓ lam) ^ (q - 1) := by
  classical
  simp only [psi_sq hq hℓ lam hθ0 hθ1 S hS, blockWt_pow, ← Finset.prod_mul_distrib]
  rw [prod_sum_sym (fun i z => (if z = 0 then 1 else s) *
    (if z = 0 then 1 - thetaOf q ℓ lam else thetaOf q ℓ lam * ‖hHat S i z‖ ^ 2))]
  have h : ∀ i, ∑ z : Sym q ℓ, (if z = 0 then 1 else s) *
      (if z = 0 then 1 - thetaOf q ℓ lam else thetaOf q ℓ lam * ‖hHat S i z‖ ^ 2) =
      1 - thetaOf q ℓ lam + s * thetaOf q ℓ lam := by
    intro i
    have e : ∀ z : Sym q ℓ, (if z = 0 then 1 else s) *
        (if z = 0 then 1 - thetaOf q ℓ lam else thetaOf q ℓ lam * ‖hHat S i z‖ ^ 2) =
        if z = 0 then 1 - thetaOf q ℓ lam else (s * thetaOf q ℓ lam) * ‖hHat S i z‖ ^ 2 := by
      intro z; split_ifs <;> ring
    simp only [e]
    exact site_sum hq hℓ S hS i (s * thetaOf q ℓ lam) (1 - thetaOf q ℓ lam)
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma diff_sq (lam : ℝ) (S : Fin (q - 1) → Finset (Sym q ℓ)) (e : Fin (q - 1) → Sym q ℓ) :
    ‖(PsiState lam S - PhiState lam S) e‖ ^ 2 =
      if (blockWt e : ℤ) ≤ dUnique q then 0 else ‖PsiState lam S e‖ ^ 2 := by
  classical
  simp only [Pi.sub_apply, PhiState]
  split_ifs <;> simp

lemma phi_sq (lam : ℝ) (S : Fin (q - 1) → Finset (Sym q ℓ)) (e : Fin (q - 1) → Sym q ℓ) :
    ‖PhiState lam S e‖ ^ 2 =
      if (blockWt e : ℤ) ≤ dUnique q then ‖PsiState lam S e‖ ^ 2 else 0 := by
  classical
  simp only [PhiState]
  split_ifs <;> simp

lemma cond_iff (hq : 3 ≤ q) (e : Fin (q - 1) → Sym q ℓ) :
    (blockWt e : ℤ) ≤ dUnique q ↔ blockWt e < (q - 1) / 4 := by
  unfold dUnique
  have h1 : ((q : ℤ) - 1) / 4 = (((q - 1) / 4 : ℕ) : ℤ) := by
    rw [Int.natCast_div]
    push_cast [show 1 ≤ q by omega]
    ring_nf
  rw [h1]
  omega

/-- The identity of Claim 4.1 and the weighted tail estimate. -/
lemma instance_bounds (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) (lam : ℝ) (hlam : 0 < lam) (hlam' : lam < 1 / 4)
    (S : Fin (q - 1) → Finset (Sym q ℓ)) (hS : IsInstance S) :
    l2norm (PsiState lam S - PhiState lam S) = Real.sqrt (1 - l2norm (PhiState lam S) ^ 2) ∧
    ∀ s : ℝ, 1 ≤ s →
      l2norm (PsiState lam S - PhiState lam S) ^ 2 * s ^ ((q - 1) / 4) ≤
        (1 + lam * (s - 1)) ^ (q - 1) := by
  obtain ⟨hθ0, hθlam⟩ := theta_bounds (ℓ := ℓ) hq lam hlam hlam'
  have hθ1 : thetaOf q ℓ lam ≤ 1 := by linarith
  have hnorm1 := psi_norm hq hℓ lam hθ0 hθ1 S hS
  have hsplit : ∑ e, ‖(PsiState lam S - PhiState lam S) e‖ ^ 2 +
      ∑ e, ‖PhiState lam S e‖ ^ 2 = 1 := by
    rw [← hnorm1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [diff_sq, phi_sq]
    split_ifs <;> ring
  have hP0 : 0 ≤ ∑ e, ‖PhiState lam S e‖ ^ 2 := Finset.sum_nonneg fun e _ => sq_nonneg _
  have hT0 : 0 ≤ ∑ e, ‖(PsiState lam S - PhiState lam S) e‖ ^ 2 :=
    Finset.sum_nonneg fun e _ => sq_nonneg _
  refine ⟨?_, fun s hs1 => ?_⟩
  · unfold l2norm
    rw [Real.sq_sqrt hP0]
    congr 1
    linarith
  · unfold l2norm
    rw [Real.sq_sqrt hT0, Finset.sum_mul]
    calc ∑ e, ‖(PsiState lam S - PhiState lam S) e‖ ^ 2 * s ^ ((q - 1) / 4)
        ≤ ∑ e, s ^ blockWt e * ‖PsiState lam S e‖ ^ 2 := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [diff_sq]
          split_ifs with h
          · rw [zero_mul]; positivity
          · have hk : (q - 1) / 4 ≤ blockWt e := by
              have := (cond_iff hq e).not.mp h
              omega
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs1 hk) (sq_nonneg _)
      _ = (1 - thetaOf q ℓ lam + s * thetaOf q ℓ lam) ^ (q - 1) :=
          psi_weighted hq hℓ lam hθ0 hθ1 S hS s
      _ ≤ (1 + lam * (s - 1)) ^ (q - 1) := by
          apply pow_le_pow_left₀ (by nlinarith)
          nlinarith

end C41Aux

open C41Aux in
theorem solution (α lam : ℝ) (hα : 0 < α) (hα' : α < alphaStar) (hlam : 0 < lam)
    (hlam' : lam < 1 / 4) (hβ : α < betaOf lam) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (q ℓ : ℕ) [Fact q.Prime], 3 ≤ q → 1 ≤ ℓ →
      ∀ S : Fin (q - 1) → Finset (Sym q ℓ), IsInstance S →
        l2norm (PsiState lam S - PhiState lam S) = Real.sqrt (1 - l2norm (PhiState lam S) ^ 2) ∧
        l2norm (PsiState lam S - PhiState lam S) ≤ C * (2 : ℝ) ^ (-(c * ((q : ℝ) - 1))) := by
  -- the constants
  set s : ℝ := 1 / (4 * lam) with hs
  have hspos : 0 < s := by positivity
  have hs1 : 1 ≤ s := by
    rw [hs, le_div_iff₀ (by positivity)]; linarith
  set B0 : ℝ := 1 + lam * (s - 1) with hB0
  have hB0eq : B0 = (5 - 4 * lam) / 4 := by
    rw [hB0, hs]; field_simp; ring
  have hB01 : 1 ≤ B0 := by rw [hB0eq]; linarith
  set ρ : ℝ := B0 ^ 4 / s with hρ
  have hρpos : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    rw [hρ, div_lt_one hspos, hB0eq, hs, lt_div_iff₀ (by positivity)]
    have ha0 : 0 < 4 * lam := by linarith
    have ha1 : 4 * lam < 1 := by linarith
    set a := 4 * lam with ha
    have key : 256 - a * (5 - a) ^ 4 = (1 - a) ^ 2 * (256 - 113 * a + 18 * a ^ 2 - a ^ 3) := by ring
    have hpos : 0 < (1 - a) ^ 2 * (256 - 113 * a + 18 * a ^ 2 - a ^ 3) := by
      apply mul_pos (by nlinarith)
      nlinarith [sq_nonneg a, mul_pos ha0 ha0]
    have : ((5 - a) / 4) ^ 4 * a = a * (5 - a) ^ 4 / 256 := by ring
    rw [this]
    linarith
  set c : ℝ := -(Real.logb 2 ρ) / 8 with hc
  set C : ℝ := Real.sqrt (B0 ^ 3 * ρ ^ (-(3 / 4 : ℝ))) with hC
  have hlog : Real.logb 2 ρ < 0 := Real.logb_neg (by norm_num) hρpos hρ1
  have hCpos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have hcpos : 0 < c := by rw [hc]; linarith
  clear_value C c ρ B0 s
  refine ⟨c, C, hcpos, hCpos, ?_⟩
  intro q ℓ _ hq hℓ S hS
  obtain ⟨h1, h2⟩ := instance_bounds hq hℓ lam hlam hlam' S hS
  refine ⟨h1, ?_⟩
  set L := l2norm (PsiState lam S - PhiState lam S) with hL
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  set n := q - 1 with hn
  set K := n / 4 with hK
  have hTs : L ^ 2 * s ^ K ≤ B0 ^ n := by
    have := h2 s hs1
    rw [← hB0] at this
    exact this
  have hTbound : L ^ 2 ≤ B0 ^ 3 * ρ ^ K := by
    have hnK : n = 4 * K + n % 4 := (Nat.div_add_mod n 4).symm
    have hr : n % 4 ≤ 3 := by omega
    have hsK : 0 < s ^ K := by positivity
    have e1 : L ^ 2 ≤ B0 ^ n / s ^ K := by rw [le_div_iff₀ hsK]; exact hTs
    have e2 : B0 ^ n / s ^ K = B0 ^ (n % 4) * ρ ^ K := by
      rw [hρ, div_pow]
      conv_lhs => rw [hnK]
      rw [pow_add, pow_mul]
      ring
    have e3 : B0 ^ (n % 4) ≤ B0 ^ 3 := pow_le_pow_right₀ hB01 hr
    calc L ^ 2 ≤ B0 ^ n / s ^ K := e1
      _ = B0 ^ (n % 4) * ρ ^ K := e2
      _ ≤ B0 ^ 3 * ρ ^ K := mul_le_mul_of_nonneg_right e3 (by positivity)
  have hnreal : ((q : ℝ) - 1) = (n : ℝ) := by
    rw [hn, Nat.cast_sub (by omega : 1 ≤ q)]; simp
  have hKreal : (n : ℝ) / 4 - 3 / 4 ≤ (K : ℝ) := by
    have : n ≤ 4 * K + 3 := by omega
    have : (n : ℝ) ≤ 4 * K + 3 := by exact_mod_cast this
    linarith
  have hρK : ρ ^ K ≤ ρ ^ (-(3 / 4 : ℝ)) * ρ ^ ((n : ℝ) / 4) := by
    rw [← Real.rpow_add hρpos, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hρpos hρ1.le
    linarith
  have hT2 : L ^ 2 ≤ C ^ 2 * ρ ^ ((n : ℝ) / 4) := by
    rw [hC, Real.sq_sqrt (by positivity)]
    calc L ^ 2 ≤ B0 ^ 3 * ρ ^ K := hTbound
      _ ≤ B0 ^ 3 * (ρ ^ (-(3 / 4 : ℝ)) * ρ ^ ((n : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hρK (by positivity)
      _ = B0 ^ 3 * ρ ^ (-(3 / 4 : ℝ)) * ρ ^ ((n : ℝ) / 4) := by ring
  have hexp : (2 : ℝ) ^ (-(c * ((q : ℝ) - 1))) = ρ ^ ((n : ℝ) / 8) := by
    rw [hnreal, hc, show -(-Real.logb 2 ρ / 8 * (n : ℝ)) = Real.logb 2 ρ * ((n : ℝ) / 8) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hρpos]
  have hsq : Real.sqrt (ρ ^ ((n : ℝ) / 4)) = ρ ^ ((n : ℝ) / 8) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hρpos.le]
    congr 1
    ring
  rw [hexp]
  calc L = Real.sqrt (L ^ 2) := (Real.sqrt_sq hL0).symm
    _ ≤ Real.sqrt (C ^ 2 * ρ ^ ((n : ℝ) / 4)) := Real.sqrt_le_sqrt hT2
    _ = C * ρ ^ ((n : ℝ) / 8) := by
        rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hCpos.le, hsq]
