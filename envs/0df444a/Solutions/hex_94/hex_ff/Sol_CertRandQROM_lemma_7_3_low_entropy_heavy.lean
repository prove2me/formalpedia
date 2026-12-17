-- Prove2me | solution 1 for CertRandQROM.lemma_7_3_low_entropy_heavy
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:04:58.108376+00:00
-- url     : https://prove2.me/submissions/dc057a46-2f9c-4191-ac43-60093fda3049

import Mathlib
import Definitions.hex_7d.hex_63.Def_ErasureQTanner_noisyProb
import Definitions.hex_8a.hex_cf.Def_CertRandQROM_Event3

set_option linter.unusedSectionVars false

open scoped Matrix ComplexOrder

open CertRandQROM

section helpers
variable {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

private lemma phase_apply' (h : U → Bool) (ψ : EuclideanSpace ℂ (U × W)) (p : U × W) :
    phaseOracle h ψ p = (if h p.1 then -1 else 1) * ψ p := rfl

private lemma phase_sub' (h : U → Bool) (ψ φ : EuclideanSpace ℂ (U × W)) :
    phaseOracle h ψ - phaseOracle h φ = phaseOracle h (ψ - φ) := by
  ext p
  simp only [PiLp.sub_apply, phase_apply']
  ring

private lemma norm_phase' (h : U → Bool) (ψ : EuclideanSpace ℂ (U × W)) :
    ‖phaseOracle h ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [phase_apply', norm_mul]
  split_ifs <;> simp

private lemma sqrt_sum_le_sum_sqrt' {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  calc Real.sqrt (∑ i ∈ s, f i) = Real.sqrt (∑ i ∈ s, (Real.sqrt (f i)) ^ 2) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [Real.sq_sqrt (hf i hi)]
    _ ≤ Real.sqrt ((∑ i ∈ s, Real.sqrt (f i)) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => Real.sqrt_nonneg _))
    _ = ∑ i ∈ s, Real.sqrt (f i) :=
        Real.sqrt_sq (Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _))

private lemma norm_phase_diff' (h h' : U → Bool) (ψ : EuclideanSpace ℂ (U × W)) :
    ‖phaseOracle h ψ - phaseOracle h' ψ‖ ≤
      2 * ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u),
        Real.sqrt (∑ a : W, ‖ψ (u, a)‖ ^ 2) := by
  set D := Finset.univ.filter (fun u => h u ≠ h' u) with hD
  have hsq : ‖phaseOracle h ψ - phaseOracle h' ψ‖ ^ 2 =
      4 * ∑ u ∈ D, ∑ a : W, ‖ψ (u, a)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => h u ≠ h' u)]
    have h0 : ∑ u ∈ Finset.univ.filter (fun u => ¬ (h u ≠ h' u)),
        ∑ a : W, ‖(phaseOracle h ψ - phaseOracle h' ψ) (u, a)‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
      apply Finset.sum_eq_zero
      intro a _
      simp [phase_apply', hu]
    rw [h0, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have e : (phaseOracle h ψ - phaseOracle h' ψ) (u, a) =
        ((if h u then -1 else 1) - (if h' u then -1 else 1)) * ψ (u, a) := by
      simp only [PiLp.sub_apply, phase_apply']
      ring
    rw [e, norm_mul, mul_pow]
    congr 1
    cases hh : h u <;> cases hh' : h' u <;> simp_all <;> norm_num
  have hS : ∀ u ∈ D, 0 ≤ ∑ a : W, ‖ψ (u, a)‖ ^ 2 :=
    fun u _ => Finset.sum_nonneg (fun a _ => by positivity)
  calc ‖phaseOracle h ψ - phaseOracle h' ψ‖
      = Real.sqrt (‖phaseOracle h ψ - phaseOracle h' ψ‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = 2 * Real.sqrt (∑ u ∈ D, ∑ a : W, ‖ψ (u, a)‖ ^ 2) := by
        rw [hsq, Real.sqrt_mul (by norm_num)]
        congr 1
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ 2 * ∑ u ∈ D, Real.sqrt (∑ a : W, ‖ψ (u, a)‖ ^ 2) := by
        gcongr
        exact sqrt_sum_le_sum_sqrt' D _ hS

end helpers


private theorem swapping_lemma {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W]
    [DecidableEq W] [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h h' : U → Bool) (j : ℕ)
    (hj : j ≤ Q) :
    ‖A.state h j - A.state h' j‖ ≤
      2 * ∑ j' ∈ Finset.range j,
        ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h j' u := by
  induction j with
  | zero => simp [QueryAlg.state]
  | succ k ih =>
    have hk : k < Q := hj
    have ih' := ih (le_of_lt hk)
    have e1 : A.state h (k + 1) = A.unitary ⟨k, hk⟩ (phaseOracle h (A.state h k)) := by
      simp [QueryAlg.state, hk]
    have e2 : A.state h' (k + 1) = A.unitary ⟨k, hk⟩ (phaseOracle h' (A.state h' k)) := by
      simp [QueryAlg.state, hk]
    rw [e1, e2, ← map_sub, LinearIsometryEquiv.norm_map]
    have hstep : ‖phaseOracle h (A.state h k) - phaseOracle h' (A.state h k)‖ ≤
        2 * ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h k u := by
      have := norm_phase_diff' h h' (A.state h k)
      simpa [queryNorm] using this
    have hiso : ‖phaseOracle h' (A.state h k) - phaseOracle h' (A.state h' k)‖ =
        ‖A.state h k - A.state h' k‖ := by
      rw [phase_sub', norm_phase']
    calc ‖phaseOracle h (A.state h k) - phaseOracle h' (A.state h' k)‖
        ≤ ‖phaseOracle h (A.state h k) - phaseOracle h' (A.state h k)‖ +
          ‖phaseOracle h' (A.state h k) - phaseOracle h' (A.state h' k)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h k u +
          2 * ∑ j' ∈ Finset.range k,
            ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h j' u := by
          rw [hiso]
          exact add_le_add hstep ih'
      _ = 2 * ∑ j' ∈ Finset.range (k + 1),
            ∑ u ∈ Finset.univ.filter (fun u => h u ≠ h' u), queryNorm A h j' u := by
          rw [Finset.sum_range_succ]
          ring

section quad
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the sesquilinear form `⟨a | M | b⟩` -/
private def qf (M : Matrix ι ι ℂ) (a b : ι → ℂ) : ℂ := star a ⬝ᵥ (M *ᵥ b)

private lemma qf_add_smul (M : Matrix ι ι ℂ) (u w : ι → ℂ) (t : ℝ) :
    (qf M (u + (t : ℂ) • w) (u + (t : ℂ) • w)).re =
      (qf M w w).re * (t * t) + ((qf M u w).re + (qf M w u).re) * t + (qf M u u).re := by
  simp only [qf, star_add, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_add,
    Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  ring

private lemma qf_nonneg (M : Matrix ι ι ℂ) (hM : M.PosSemidef) (a : ι → ℂ) :
    0 ≤ (qf M a a).re := by
  have := hM.re_dotProduct_nonneg a
  simpa [qf] using this

private lemma qf_cs (M : Matrix ι ι ℂ) (hM : M.PosSemidef) (u w : ι → ℂ) :
    ((qf M u w).re + (qf M w u).re) ^ 2 ≤ 4 * (qf M u u).re * (qf M w w).re := by
  have h : discrim (qf M w w).re ((qf M u w).re + (qf M w u).re) (qf M u u).re ≤ 0 :=
    discrim_le_zero (fun t : ℝ => by
      rw [← qf_add_smul M u w t]
      exact qf_nonneg M hM _)
  unfold discrim at h
  nlinarith [h]

private lemma qf_sub_mat (M N : Matrix ι ι ℂ) (a b : ι → ℂ) :
    qf (M - N) a b = qf M a b - qf N a b := by
  simp [qf, Matrix.sub_mulVec, dotProduct_sub]

private lemma qf_one_re (a : ι → ℂ) : (qf 1 a a).re = ∑ i, ‖a i‖ ^ 2 := by
  simp only [qf, Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

/-- Measurement bound: for `0 ≤ M ≤ 1` and unit vectors, `⟨u|M|u⟩ − ⟨v|M|v⟩ ≤ ‖u − v‖`. -/
private lemma meas_le (M : Matrix ι ι ℂ) (hM : M.PosSemidef) (hN : (1 - M).PosSemidef)
    (u v : ι → ℂ) (hu : (qf 1 u u).re = 1) (hv : (qf 1 v v).re = 1) :
    (qf M u u).re - (qf M v v).re ≤ Real.sqrt ((qf 1 (u - v) (u - v)).re) := by
  have hx : ∀ N : Matrix ι ι ℂ, (qf N (u + v) (u - v)).re + (qf N (u - v) (u + v)).re =
      2 * ((qf N u u).re - (qf N v v).re) := by
    intro N
    simp only [qf, star_add, star_sub, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add,
      add_dotProduct, dotProduct_sub, sub_dotProduct, Complex.add_re, Complex.sub_re]
    ring
  have h1 := qf_cs M hM (u + v) (u - v)
  have h2 := qf_cs (1 - M) hN (u + v) (u - v)
  rw [hx M] at h1
  rw [hx (1 - M)] at h2
  have hNx : (qf (1 - M) u u).re - (qf (1 - M) v v).re = -((qf M u u).re - (qf M v v).re) := by
    rw [qf_sub_mat, qf_sub_mat, Complex.sub_re, Complex.sub_re, hu, hv]
    ring
  rw [hNx] at h2
  have hA' : (qf (1 - M) (u + v) (u + v)).re = (qf 1 (u + v) (u + v)).re - (qf M (u + v) (u + v)).re := by
    rw [qf_sub_mat, Complex.sub_re]
  have hB' : (qf (1 - M) (u - v) (u - v)).re = (qf 1 (u - v) (u - v)).re - (qf M (u - v) (u - v)).re := by
    rw [qf_sub_mat, Complex.sub_re]
  rw [hA', hB'] at h2
  have hA0 := qf_nonneg M hM (u + v)
  have hB0 := qf_nonneg M hM (u - v)
  have hA'0 := qf_nonneg (1 - M) hN (u + v)
  have hB'0 := qf_nonneg (1 - M) hN (u - v)
  rw [hA'] at hA'0
  rw [hB'] at hB'0
  have hTD : (qf 1 (u + v) (u + v)).re + (qf 1 (u - v) (u - v)).re = 4 := by
    have : (qf 1 (u + v) (u + v)).re + (qf 1 (u - v) (u - v)).re =
        2 * (qf 1 u u).re + 2 * (qf 1 v v).re := by
      simp only [qf, star_add, star_sub, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add,
        add_dotProduct, dotProduct_sub, sub_dotProduct, Complex.add_re, Complex.sub_re]
      ring
    rw [hu, hv] at this
    linarith
  set x := (qf M u u).re - (qf M v v).re
  set A := (qf M (u + v) (u + v)).re
  set B := (qf M (u - v) (u - v)).re
  set T := (qf 1 (u + v) (u + v)).re
  set D := (qf 1 (u - v) (u - v)).re
  have hD0 : 0 ≤ D := by linarith
  have hT0 : 0 ≤ T := by linarith
  have e1 : x ^ 2 ≤ A * B := by nlinarith [h1]
  have e2 : x ^ 2 ≤ (T - A) * (D - B) := by nlinarith [h2]
  have e3 : x ^ 2 * x ^ 2 ≤ (A * B) * ((T - A) * (D - B)) :=
    mul_le_mul e1 e2 (sq_nonneg _) (mul_nonneg hA0 hB0)
  have e4 : A * (T - A) ≤ T ^ 2 / 4 := by nlinarith [sq_nonneg (2 * A - T)]
  have e5 : B * (D - B) ≤ D ^ 2 / 4 := by nlinarith [sq_nonneg (2 * B - D)]
  have e6 : (A * B) * ((T - A) * (D - B)) ≤ (T ^ 2 / 4) * (D ^ 2 / 4) := by
    calc (A * B) * ((T - A) * (D - B)) = (A * (T - A)) * (B * (D - B)) := by ring
      _ ≤ (T ^ 2 / 4) * (D ^ 2 / 4) :=
        mul_le_mul e4 e5 (mul_nonneg hB0 hB'0) (by positivity)
  have e7 : (x ^ 2) ^ 2 ≤ (T * D / 4) ^ 2 := by
    calc (x ^ 2) ^ 2 = x ^ 2 * x ^ 2 := by ring
      _ ≤ (A * B) * ((T - A) * (D - B)) := e3
      _ ≤ (T ^ 2 / 4) * (D ^ 2 / 4) := e6
      _ = (T * D / 4) ^ 2 := by ring
  have e8 : x ^ 2 ≤ T * D / 4 :=
    (pow_le_pow_iff_left₀ (sq_nonneg x) (by positivity) two_ne_zero).1 e7
  have e9 : x ^ 2 ≤ D := by nlinarith
  calc x ≤ |x| := le_abs_self x
    _ = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    _ ≤ Real.sqrt D := Real.sqrt_le_sqrt e9

end quad


private lemma state_norm' {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool) (j : ℕ) : ‖A.state h j‖ = 1 := by
  induction j with
  | zero => exact A.init_norm
  | succ k ih =>
    by_cases hk : k < Q
    · have e : A.state h (k + 1) = A.unitary ⟨k, hk⟩ (phaseOracle h (A.state h k)) := by
        simp [QueryAlg.state, hk]
      rw [e, LinearIsometryEquiv.norm_map, norm_phase', ih]
    · have e : A.state h (k + 1) = A.state h k := by
        simp [QueryAlg.state, hk]
      rw [e, ih]

private lemma outProb_eq' {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool) (o : O) :
    outProb A h o = (qf (A.meas o) (A.state h Q) (A.state h Q)).re := by
  unfold outProb qf
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private lemma qf_one_state {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool) :
    (qf 1 (A.state h Q) (A.state h Q)).re = 1 := by
  rw [qf_one_re]
  have := EuclideanSpace.norm_sq_eq (A.state h Q)
  rw [state_norm'] at this
  rw [← this]
  norm_num

private lemma povm_compl {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype O] [DecidableEq O] {Q : ℕ} (A : QueryAlg U W O Q) (o : O) :
    (1 - A.meas o).PosSemidef := by
  have e : 1 - A.meas o = ∑ o' ∈ Finset.univ.erase o, A.meas o' := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ o), A.meas_sum]
  rw [e]
  exact Matrix.posSemidef_sum _ (fun o' _ => A.meas_psd o')

private lemma outProb_nonneg' {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W]
    [DecidableEq W] [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool) (o : O) :
    0 ≤ outProb A h o := by
  rw [outProb_eq']
  exact qf_nonneg _ (A.meas_psd o) _

private lemma outProb_sum' {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W]
    [DecidableEq W] [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool) :
    ∑ o, outProb A h o = 1 := by
  simp only [outProb_eq']
  rw [← Complex.re_sum]
  have : ∑ o, qf (A.meas o) (A.state h Q) (A.state h Q) =
      qf (∑ o, A.meas o) (A.state h Q) (A.state h Q) := by
    simp only [qf, Matrix.sum_mulVec, dotProduct_sum]
  rw [this, A.meas_sum, qf_one_state]

open Classical in
/-- **Lemma 7.3** (Coladangelo et al., arXiv:2608.31112 (sha256 b75095a2…), pp.38–39): let
`α ∈ (0, 1]`, `p ∈ (0, 1)` and `s ∈ [n]`, and let `H` be a `p`-biased oracle on `[n] × Σ`. Over
the randomness of `(H, X)` (`H` from the `p`-biased law, then `X ← A^H`), the probability of a
pair `(h, x)` satisfying the three conditions of `Event3` (some `I ⊆ [n]`, `|I| = s`, with
`w̃_{i,x_i}(h) < α/(4n)` on `I`; `Pr[X = x | H = h] ≥ α`; `x ∈ C` and `h(x) = 0`) is at most
`2 (1 − p)^s`:
`Σ_h Pr[H = h] Σ_{x : Event3(h, x)} Pr[X = x | H = h] ≤ 2 (1 − p)^s`.

**Formalization Note** `ErasureQTanner.noisyExp p f = Σ_h Pr[H = h] f(h)` is the expectation under the
published `p`-biased product law (`true` = value `1` with probability `p`). The statement is for every code `C ⊆ Σ^n` and every algorithm with
outputs `Option (Σ^n)`; `X = x` is the outcome `some x`. -/
theorem solution {n : ℕ} {S W : Type} [Fintype S] [DecidableEq S]
    [Fintype W] [DecidableEq W] {Q : ℕ} (C : Finset (Fin n → S))
    (A : QueryAlg (Fin n × S) W (Option (Fin n → S)) Q) (α p : ℝ) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hp₀ : 0 < p) (hp₁ : p < 1) (s : ℕ) (hs₁ : 1 ≤ s) (hsn : s ≤ n) :
    ErasureQTanner.noisyExp p
        (fun h => ∑ x : Fin n → S, if Event3 C A α s h x then outProb A h (some x) else 0) ≤
      2 * (1 - p) ^ s  := by
  have hn : 1 ≤ n := le_trans hs₁ hsn
  have hp1 : 0 < 1 - p := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw0 : ∀ h : Fin n × S → Bool, 0 ≤ ErasureQTanner.noisyWeight p h := by
    intro h
    apply Finset.prod_nonneg
    intro u _
    split_ifs <;> linarith
  have hw1 : ∑ h : Fin n × S → Bool, ErasureQTanner.noisyWeight p h = 1 := by
    simp only [ErasureQTanner.noisyWeight]
    rw [← Fintype.prod_sum (fun (_ : Fin n × S) (b : Bool) => if b then p else 1 - p)]
    simp
  have hP0 : ∀ (h : Fin n × S → Bool) (x : Fin n → S), 0 ≤ outProb A h (some x) :=
    fun h x => outProb_nonneg' A h (some x)
  have hP1 : ∀ h : Fin n × S → Bool, ∑ x : Fin n → S, outProb A h (some x) ≤ 1 := by
    intro h
    have := outProb_sum' A h
    rw [Fintype.sum_option] at this
    linarith [outProb_nonneg' A h none]
  -- the bound for a fixed answer `x`
  have key : ∀ x : Fin n → S,
      ∑ h : Fin n × S → Bool, ErasureQTanner.noisyWeight p h *
          (if Event3 C A α s h x then outProb A h (some x) else 0) ≤
        2 * (1 - p) ^ s * ∑ h : Fin n × S → Bool,
          ErasureQTanner.noisyWeight p h * outProb A h (some x) := by
    intro x
    set E := Finset.univ.filter (fun h : Fin n × S → Bool => Event3 C A α s h x) with hE
    have hL : ∑ h : Fin n × S → Bool, ErasureQTanner.noisyWeight p h *
        (if Event3 C A α s h x then outProb A h (some x) else 0) =
        ∑ h ∈ E, ErasureQTanner.noisyWeight p h * outProb A h (some x) := by
      rw [hE, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro h _
      split_ifs <;> simp
    rw [hL]
    have hEv : ∀ h ∈ E, Event3 C A α s h x := fun h hh => (Finset.mem_filter.1 hh).2
    have hI : ∀ h ∈ E, ∃ I : Finset (Fin n), I.card = s ∧
        ∀ i ∈ I, totalQueryNorm A h (i, x i) < α / (4 * n) := fun h hh => (hEv h hh).1
    choose! I hIcard hIsmall using hI
    -- reprogramming on the coordinates `(i, x i)`, `i ∈ J`
    set F : Finset (Fin n) → Finset (Fin n × S) := fun J => J.image (fun i => (i, x i)) with hF
    have hinj : Function.Injective (fun i : Fin n => (i, x i)) := by
      intro i j hij
      simpa using congrArg Prod.fst hij
    have hFcard : ∀ J, (F J).card = J.card := fun J => Finset.card_image_of_injective _ hinj
    have hmemF : ∀ J (i : Fin n), (i, x i) ∈ F J ↔ i ∈ J := by
      intro J i
      simp only [hF, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨j, hj, rfl, -⟩
        exact hj
      · intro hi
        exact ⟨i, hi, rfl, rfl⟩
    set fl : (Fin n × S → Bool) → Finset (Fin n) → (Fin n × S → Bool) :=
      fun h J u => if u ∈ F J then !h u else h u with hfl
    have hcor : ∀ h ∈ E, ∀ i, h (i, x i) = false := fun h hh => (hEv h hh).2.2.2
    -- (a) weights
    have ha : ∀ h ∈ E, ∀ J, ErasureQTanner.noisyWeight p (fl h J) =
        ErasureQTanner.noisyWeight p h * (p / (1 - p)) ^ J.card := by
      intro h hh J
      simp only [ErasureQTanner.noisyWeight]
      rw [← Finset.prod_mul_prod_compl (F J), ← Finset.prod_mul_prod_compl (F J)
        (fun u => if h u then p else 1 - p)]
      have h1 : ∏ u ∈ F J, (if fl h J u then p else 1 - p) = p ^ J.card := by
        rw [Finset.prod_congr rfl (g := fun _ => p), Finset.prod_const, hFcard]
        intro u hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hu
        simp [hfl, hu, hcor h hh i]
      have h2 : ∏ u ∈ F J, (if h u then p else 1 - p) = (1 - p) ^ J.card := by
        rw [Finset.prod_congr rfl (g := fun _ => 1 - p), Finset.prod_const, hFcard]
        intro u hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hu
        simp [hcor h hh i]
      have h3 : ∏ u ∈ (F J)ᶜ, (if fl h J u then p else 1 - p) =
          ∏ u ∈ (F J)ᶜ, (if h u then p else 1 - p) := by
        apply Finset.prod_congr rfl
        intro u hu
        rw [Finset.mem_compl] at hu
        simp [hfl, hu]
      rw [h1, h2, h3, div_pow]
      have : (1 - p) ^ J.card ≠ 0 := pow_ne_zero _ hp1.ne'
      field_simp
    -- (b) the output probability at most halves
    have hb : ∀ h ∈ E, ∀ J ⊆ I h, outProb A h (some x) / 2 ≤ outProb A (fl h J) (some x) := by
      intro h hh J hJ
      have hEh := hEv h hh
      have hdiff : ∀ u, h u ≠ fl h J u → u ∈ F J := by
        intro u hu
        by_contra hnot
        apply hu
        simp [hfl, hnot]
      have hsw := swapping_lemma A h (fl h J) Q le_rfl
      have hsum : ∑ j' ∈ Finset.range Q,
          ∑ u ∈ Finset.univ.filter (fun u => h u ≠ fl h J u), queryNorm A h j' u ≤ α / 4 := by
        calc ∑ j' ∈ Finset.range Q,
              ∑ u ∈ Finset.univ.filter (fun u => h u ≠ fl h J u), queryNorm A h j' u
            ≤ ∑ j' ∈ Finset.range Q, ∑ u ∈ F J, queryNorm A h j' u := by
              apply Finset.sum_le_sum
              intro j' _
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro u hu
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                exact hdiff u hu
              · intro i _ _
                exact Real.sqrt_nonneg _
          _ = ∑ u ∈ F J, totalQueryNorm A h u := by
              rw [Finset.sum_comm]
              rfl
          _ = ∑ i ∈ J, totalQueryNorm A h (i, x i) := by
              rw [hF, Finset.sum_image (fun i _ j _ hij => hinj hij)]
          _ ≤ ∑ _i ∈ J, α / (4 * n) := by
              apply Finset.sum_le_sum
              intro i hi
              exact le_of_lt (hIsmall h hh i (hJ hi))
          _ = J.card * (α / (4 * n)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ n * (α / (4 * n)) := by
              have hJc : (J.card : ℝ) ≤ n := by
                have := Finset.card_le_card hJ
                rw [hIcard h hh] at this
                exact_mod_cast le_trans this hsn
              gcongr
          _ = α / 4 := by field_simp
      have hdist : ‖A.state h Q - A.state (fl h J) Q‖ ≤ α / 2 := by
        linarith
      have hmeas := meas_le (A.meas (some x)) (A.meas_psd (some x)) (povm_compl A (some x))
        (A.state h Q) (A.state (fl h J) Q) (qf_one_state A h) (qf_one_state A (fl h J))
      have hnorm : Real.sqrt ((qf 1 (⇑(A.state h Q) - ⇑(A.state (fl h J) Q))
          (⇑(A.state h Q) - ⇑(A.state (fl h J) Q))).re) = ‖A.state h Q - A.state (fl h J) Q‖ := by
        rw [qf_one_re, EuclideanSpace.norm_eq]
        rfl
      rw [hnorm, ← outProb_eq', ← outProb_eq'] at hmeas
      have hα := hEh.2.1
      linarith
    -- (c) the binomial sum
    have hc : ∀ h ∈ E, ∑ J ∈ (I h).powerset, (p / (1 - p)) ^ J.card = ((1 - p) ^ s)⁻¹ := by
      intro h hh
      have := Finset.sum_pow_mul_eq_add_pow (p / (1 - p)) 1 (I h)
      simp only [one_pow, mul_one] at this
      rw [this, hIcard h hh]
      rw [show p / (1 - p) + 1 = (1 - p)⁻¹ by field_simp; ring, inv_pow]
    -- (d) injectivity of `(h, J) ↦ fl h J`
    set Sg := E.sigma (fun h => (I h).powerset) with hSg
    have hreset : ∀ h ∈ E, ∀ J, (fun u => if u ∈ F Finset.univ then false else fl h J u) = h := by
      intro h hh J
      funext u
      by_cases hu : u ∈ F Finset.univ
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hu
        simp [hu, hcor h hh i]
      · have hu' : u ∉ F J := by
          intro hJ
          apply hu
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hJ
          exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
        simp [hu, hfl, hu']
    have hinjOn : Set.InjOn (fun σ : (_ : Fin n × S → Bool) × Finset (Fin n) => fl σ.1 σ.2)
        (Sg : Set ((_ : Fin n × S → Bool) × Finset (Fin n))) := by
      rintro ⟨h1, J1⟩ hσ1 ⟨h2, J2⟩ hσ2 heq
      rw [Finset.mem_coe, hSg, Finset.mem_sigma] at hσ1 hσ2
      simp only at heq
      have e1 : h1 = h2 := by
        rw [← hreset h1 hσ1.1 J1, ← hreset h2 hσ2.1 J2, heq]
      subst e1
      have e2 : J1 = J2 := by
        ext i
        have := congrFun heq (i, x i)
        simp only [hfl, hcor h1 hσ1.1 i, hmemF] at this
        by_cases h1i : i ∈ J1 <;> by_cases h2i : i ∈ J2 <;> simp_all
      subst e2
      rfl
    -- assemble
    have hstep : ∀ h ∈ E, ErasureQTanner.noisyWeight p h * outProb A h (some x) ≤
        2 * (1 - p) ^ s * ∑ J ∈ (I h).powerset,
          ErasureQTanner.noisyWeight p (fl h J) * outProb A (fl h J) (some x) := by
      intro h hh
      have hrw : ErasureQTanner.noisyWeight p h * outProb A h (some x) =
          2 * (1 - p) ^ s * ∑ J ∈ (I h).powerset,
            ErasureQTanner.noisyWeight p h * (p / (1 - p)) ^ J.card * (outProb A h (some x) / 2) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hc h hh]
        have : (1 - p) ^ s ≠ 0 := pow_ne_zero _ hp1.ne'
        field_simp
      rw [hrw]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro J hJ
      rw [Finset.mem_powerset] at hJ
      rw [ha h hh J]
      exact mul_le_mul_of_nonneg_left (hb h hh J hJ)
        (mul_nonneg (hw0 h) (pow_nonneg (div_nonneg hp₀.le hp1.le) _))
    calc ∑ h ∈ E, ErasureQTanner.noisyWeight p h * outProb A h (some x)
        ≤ ∑ h ∈ E, 2 * (1 - p) ^ s * ∑ J ∈ (I h).powerset,
            ErasureQTanner.noisyWeight p (fl h J) * outProb A (fl h J) (some x) :=
          Finset.sum_le_sum hstep
      _ = 2 * (1 - p) ^ s * ∑ σ ∈ Sg,
            ErasureQTanner.noisyWeight p (fl σ.1 σ.2) * outProb A (fl σ.1 σ.2) (some x) := by
          rw [← Finset.mul_sum, hSg, Finset.sum_sigma]
      _ = 2 * (1 - p) ^ s * ∑ h' ∈ Sg.image (fun σ => fl σ.1 σ.2),
            ErasureQTanner.noisyWeight p h' * outProb A h' (some x) := by
          rw [Finset.sum_image hinjOn]
      _ ≤ 2 * (1 - p) ^ s * ∑ h' : Fin n × S → Bool,
            ErasureQTanner.noisyWeight p h' * outProb A h' (some x) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro h' _ _
          exact mul_nonneg (hw0 h') (hP0 h' x)
  -- sum over the answers
  unfold ErasureQTanner.noisyExp
  calc ∑ h : Fin n × S → Bool, ErasureQTanner.noisyWeight p h *
        (∑ x : Fin n → S, if Event3 C A α s h x then outProb A h (some x) else 0)
      = ∑ x : Fin n → S, ∑ h : Fin n × S → Bool, ErasureQTanner.noisyWeight p h *
          (if Event3 C A α s h x then outProb A h (some x) else 0) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ ∑ x : Fin n → S, 2 * (1 - p) ^ s * ∑ h : Fin n × S → Bool,
          ErasureQTanner.noisyWeight p h * outProb A h (some x) :=
        Finset.sum_le_sum (fun x _ => key x)
    _ = 2 * (1 - p) ^ s * ∑ h : Fin n × S → Bool,
          ErasureQTanner.noisyWeight p h * ∑ x : Fin n → S, outProb A h (some x) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ 2 * (1 - p) ^ s * ∑ h : Fin n × S → Bool, ErasureQTanner.noisyWeight p h * 1 := by
        gcongr with h
        · exact hw0 h
        · exact hP1 h
    _ = 2 * (1 - p) ^ s := by
        simp [hw1]
