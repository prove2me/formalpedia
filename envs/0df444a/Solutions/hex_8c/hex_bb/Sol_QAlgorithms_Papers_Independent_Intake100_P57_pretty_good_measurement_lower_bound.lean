-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P57.pretty_good_measurement_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T06:13:35.705459+00:00
-- url     : https://prove2.me/submissions/890609b8-0985-43e3-ada4-9b96cf1efcc6

import Definitions.hex_7b.hex_34.Def_QAlgorithms_Papers_Independent_Intake100_P57

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal

noncomputable section

namespace PGM
variable {n : Type*} [Fintype n] [DecidableEq n]


/-- Trace of a functional calculus, in terms of the eigenvalues. -/
theorem trace_cfc (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [Matrix.trace_diagonal]

theorem trace_cfc_re (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [trace_cfc A hA f, Complex.re_sum]
  simp

/-- The trace is the sum of the eigenvalues. -/
theorem trace_re_eq (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    A.trace.re = ∑ i, hA.eigenvalues i := by
  conv_lhs => rw [← cfc_id ℝ A]
  rw [trace_cfc_re A hA id]
  rfl

/-- The trace of a power is the sum of the powered eigenvalues. -/
theorem trace_pow_re_eq (A : Matrix n n ℂ) (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace.re = ∑ i, hA.eigenvalues i ^ k := by
  conv_lhs => rw [← cfc_pow_id (R := ℝ) A k]
  exact trace_cfc_re A hA (· ^ k)

/-- Square of the sum of eigenvalues is bounded by rank times the sum of their squares. -/
theorem sq_sum_le_rank_mul_sum_sq (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (∑ i, hA.eigenvalues i) ^ 2 ≤ (A.rank : ℝ) * ∑ i, hA.eigenvalues i ^ 2 := by
  classical
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0), hA.eigenvalues i
      = ∑ i, hA.eigenvalues i := Finset.sum_filter_ne_zero _
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0), hA.eigenvalues i ^ 2
      = ∑ i, hA.eigenvalues i ^ 2 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i _ hni
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni
    rw [hni]; ring
  have hcard : (A.rank : ℝ)
      = ((Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0)).card : ℝ) := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [← h1, ← h2, hcard]
  exact sq_sum_le_card_mul_sum_sq

/-- Two applications of Cauchy-Schwarz give `(∑ t²)³ ≤ (∑ t)² (∑ t⁴)`. -/
theorem cube_ineq (t : n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (∑ i, t i ^ 2) ^ 3 ≤ (∑ i, t i) ^ 2 * (∑ i, t i ^ 4) := by
  set S := ∑ i, t i ^ 2 with hSd
  set R := ∑ i, t i with hRd
  set T := ∑ i, t i ^ 3 with hTd
  set Q := ∑ i, t i ^ 4 with hQd
  have hSn : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hRn : 0 ≤ R := Finset.sum_nonneg (fun i _ => ht i)
  have hQn : 0 ≤ Q := Finset.sum_nonneg (fun i _ => pow_nonneg (ht i) 4)
  have cs1 : S ^ 2 ≤ R * T := by
    rw [hSd, hRd, hTd]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _ => ht i) (fun i _ => pow_nonneg (ht i) 3) (fun i _ => le_of_eq (by ring))
  have cs2 : T ^ 2 ≤ S * Q := by
    rw [hSd, hTd, hQd]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _ => sq_nonneg _) (fun i _ => pow_nonneg (ht i) 4) (fun i _ => le_of_eq (by ring))
  rcases eq_or_lt_of_le hSn with hS0 | hS0
  · rw [← hS0]
    have : (0:ℝ) ^ 3 = 0 := by ring
    rw [this]
    positivity
  · have h4 : S ^ 4 ≤ R ^ 2 * T ^ 2 := by
      have hsq : (S ^ 2) ^ 2 ≤ (R * T) ^ 2 := pow_le_pow_left₀ (by positivity) cs1 2
      nlinarith [hsq]
    have h5 : R ^ 2 * T ^ 2 ≤ R ^ 2 * (S * Q) := mul_le_mul_of_nonneg_left cs2 (by positivity)
    refine le_of_mul_le_mul_right ?_ hS0
    calc S ^ 3 * S = S ^ 4 := by ring
      _ ≤ R ^ 2 * (S * Q) := le_trans h4 h5
      _ = R ^ 2 * Q * S := by ring

/-- `√μ` squares back to `μ` for nonnegative `μ`, pointwise. -/
theorem sqrt_sq_eq {A : Matrix n n ℂ} (hA : A.PosSemidef) (i : n) :
    Real.sqrt (hA.1.eigenvalues i) ^ 2 = hA.1.eigenvalues i :=
  Real.sq_sqrt (hA.eigenvalues_nonneg i)

theorem cont_spec (A : Matrix n n ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  Set.Finite.continuousOn Matrix.finite_real_spectrum f

/-- **The support-inverse identity**: `ρ^{-1/2} · ρ = √ρ`, kernel included. -/
theorem invSqrt_mul_self (rho : Matrix n n ℂ) (h : rho.PosSemidef) :
    cfc (fun x : ℝ => (Real.sqrt x)⁻¹) rho * rho = cfc Real.sqrt rho := by
  have hherm : rho.IsHermitian := h.1
  have hid : cfc (id : ℝ → ℝ) rho = rho := cfc_id ℝ rho
  calc cfc (fun x : ℝ => (Real.sqrt x)⁻¹) rho * rho
      = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) rho * cfc (id : ℝ → ℝ) rho := by rw [hid]
    _ = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * id x) rho :=
        (cfc_mul _ _ rho (cont_spec rho _) (cont_spec rho _)).symm
    _ = cfc Real.sqrt rho := by
        refine cfc_congr ?_
        intro x hx
        have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg h.nonneg hx
        rcases eq_or_lt_of_le hx0 with h0 | h0
        · simp [← h0]
        · have hs : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h0)
          simp only [id]
          field_simp
          rw [sq]; exact (Real.mul_self_sqrt hx0).symm

theorem sqrt_psd (rho : Matrix n n ℂ) (h : rho.PosSemidef) :
    (cfc Real.sqrt rho).PosSemidef := by
  have h0 : (0 : Matrix n n ℂ) ≤ cfc Real.sqrt rho :=
    cfc_nonneg (R := ℝ) (a := rho) (f := Real.sqrt) (fun x _ => Real.sqrt_nonneg x)
  exact Matrix.nonneg_iff_posSemidef.mp h0

theorem sqrt_mul_sqrt (rho : Matrix n n ℂ) (h : rho.PosSemidef) :
    cfc Real.sqrt rho * cfc Real.sqrt rho = rho := by
  have hid : cfc (id : ℝ → ℝ) rho = rho := cfc_id ℝ rho
  rw [← cfc_mul _ _ rho (cont_spec rho _) (cont_spec rho _)]
  conv_rhs => rw [← hid]
  refine cfc_congr (R := ℝ) ?_
  intro x hx
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg h.nonneg hx
  simpa [id] using Real.mul_self_sqrt hx0

/-- `rank √ρ ≤ rank ρ`, because `√ρ = ρ^{-1/2}ρ`. -/
theorem rank_sqrt_le (rho : Matrix n n ℂ) (h : rho.PosSemidef) :
    (cfc Real.sqrt rho).rank ≤ rho.rank := by
  rw [← invSqrt_mul_self rho h]
  exact Matrix.rank_mul_le_right _ _

/-- `√η · S · √η` is positive semidefinite when `S` is. -/
theorem M_psd (eta S : Matrix n n ℂ) (hE : eta.PosSemidef) (hS : S.PosSemidef) :
    ((cfc Real.sqrt eta) * S * (cfc Real.sqrt eta)).PosSemidef := by
  have hB : (cfc Real.sqrt eta).IsHermitian := (sqrt_psd eta hE).1
  have := hS.conjTranspose_mul_mul_same (cfc Real.sqrt eta)
  rwa [hB.eq] at this

theorem trace_M (eta S : Matrix n n ℂ) (hE : eta.PosSemidef) :
    ((cfc Real.sqrt eta) * S * (cfc Real.sqrt eta)).trace = (S * eta).trace := by
  have hBB : cfc Real.sqrt eta * cfc Real.sqrt eta = eta := sqrt_mul_sqrt eta hE
  rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, hBB]

theorem trace_M_sq (eta S : Matrix n n ℂ) (hE : eta.PosSemidef) :
    (((cfc Real.sqrt eta) * S * (cfc Real.sqrt eta)) ^ 2).trace = (S * eta * S * eta).trace := by
  set B := cfc Real.sqrt eta with hBd
  have hBB : B * B = eta := sqrt_mul_sqrt eta hE
  have hexp : (B * S * B) ^ 2 = B * ((S * eta * S) * B) := by
    rw [sq, show B * S * B * (B * S * B) = B * (S * (B * B) * S * B) by noncomm_ring, hBB]
  rw [hexp]
  rw [Matrix.trace_mul_comm B ((S * eta * S) * B)]
  rw [mul_assoc (S * eta * S) B B, hBB]

theorem rank_M_le (eta S : Matrix n n ℂ) : ((cfc Real.sqrt eta) * S * (cfc Real.sqrt eta)).rank
    ≤ (cfc Real.sqrt eta).rank :=
  le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_left _ _)

/-- Cauchy-Schwarz in matrix form: `(Tr M)² ≤ rank M · Tr(M²)` for positive semidefinite `M`. -/
theorem trace_sq_le_rank_mul (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    (M.trace.re) ^ 2 ≤ (M.rank : ℝ) * ((M ^ 2).trace.re) := by
  rw [trace_re_eq M hM.1, trace_pow_re_eq M hM.1 2]
  exact sq_sum_le_rank_mul_sum_sq M hM.1

/-- The spectral bound on a positive semidefinite matrix: `(Tr ρ)³ ≤ (Tr √ρ)² · Tr(ρ²)`. -/
theorem trace_cube_le (rho : Matrix n n ℂ) (h : rho.PosSemidef) :
    (rho.trace.re) ^ 3 ≤ ((cfc Real.sqrt rho).trace.re) ^ 2 * ((rho ^ 2).trace.re) := by
  set t : n → ℝ := fun i => Real.sqrt (h.1.eigenvalues i) with htd
  have htn : ∀ i, 0 ≤ t i := fun i => Real.sqrt_nonneg _
  have hts : ∀ i, t i ^ 2 = h.1.eigenvalues i := fun i => Real.sq_sqrt (h.eigenvalues_nonneg i)
  have h1 : rho.trace.re = ∑ i, t i ^ 2 := by
    rw [trace_re_eq rho h.1]; exact Finset.sum_congr rfl (fun i _ => (hts i).symm)
  have h2 : (cfc Real.sqrt rho).trace.re = ∑ i, t i := trace_cfc_re rho h.1 Real.sqrt
  have h3 : (rho ^ 2).trace.re = ∑ i, t i ^ 4 := by
    rw [trace_pow_re_eq rho h.1 2]
    exact Finset.sum_congr rfl (fun i _ => by rw [← hts i]; ring)
  rw [h1, h2, h3]
  exact cube_ineq t htn

theorem psd_smul (A : Matrix n n ℂ) (hA : A.PosSemidef) (c : ℝ) (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef := by
  have h := hA.mul_mul_conjTranspose_same ((Real.sqrt c : ℂ) • (1 : Matrix n n ℂ))
  have heq : ((Real.sqrt c : ℂ) • (1 : Matrix n n ℂ)) * A
      * ((Real.sqrt c : ℂ) • (1 : Matrix n n ℂ))ᴴ = (c : ℂ) • A := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [Real.mul_self_sqrt hc]
  rwa [heq] at h

theorem rank_pos_of_trace_one (A : Matrix n n ℂ) (hA : A.PosSemidef) (hT : A.trace = 1) :
    0 < A.rank := by
  rcases Nat.eq_zero_or_pos A.rank with h0 | hpos
  · exfalso
    rw [hA.1.rank_eq_card_non_zero_eigs, Fintype.card_eq_zero_iff] at h0
    have hall : hA.1.eigenvalues = 0 := by
      funext i
      by_contra hne
      exact h0.false ⟨i, hne⟩
    have hz : A = 0 := hA.1.eigenvalues_eq_zero_iff.mp hall
    rw [hz, Matrix.trace_zero] at hT
    exact zero_ne_one hT
  · exact hpos

theorem invSqrt_psd (rho : Matrix n n ℂ) (h : rho.PosSemidef) :
    (cfc (fun x : ℝ => (Real.sqrt x)⁻¹) rho).PosSemidef := by
  have h0 : (0 : Matrix n n ℂ) ≤ cfc (fun x : ℝ => (Real.sqrt x)⁻¹) rho :=
    cfc_nonneg (R := ℝ) (a := rho) (f := fun x : ℝ => (Real.sqrt x)⁻¹)
      (fun x _ => by positivity)
  exact Matrix.nonneg_iff_posSemidef.mp h0

/-- **The Barnum-Knill style lower bound, in abstract form.** -/
theorem pgm_core (N : ℕ) (hN : 0 < N) (eta : Fin N → Matrix n n ℂ)
    (hP : ∀ j, (eta j).PosSemidef) (hT : ∀ j, (eta j).trace = 1)
    (rho S : Matrix n n ℂ)
    (hrho : rho = ∑ j, ((N : ℝ)⁻¹ : ℂ) • eta j)
    (hS : S = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) rho) :
    1 / ((∑ j, (Matrix.rank (eta j) : ℝ)) * ((rho ^ 2).trace.re))
      ≤ ((N : ℝ)⁻¹) ^ 2 * ∑ j, (S * eta j * S * eta j).trace.re := by
  classical
  have hNR : (0:ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- rho is a density matrix
  have hrhoP : rho.PosSemidef := by
    rw [hrho]
    refine Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg ?_)
    intro j _
    have hj := psd_smul (eta j) (hP j) ((N : ℝ)⁻¹) (by positivity)
    rw [Complex.ofReal_inv] at hj
    exact Matrix.nonneg_iff_posSemidef.mpr hj
  have hrhoT : rho.trace = 1 := by
    rw [hrho, Matrix.trace_sum]
    simp only [Matrix.trace_smul, hT, smul_eq_mul, mul_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hSP : S.PosSemidef := by rw [hS]; exact invSqrt_psd rho hrhoP
  -- the per-state Cauchy-Schwarz step
  have hstep : ∀ j, ((S * eta j).trace.re) ^ 2
      ≤ (Matrix.rank (eta j) : ℝ) * (S * eta j * S * eta j).trace.re := by
    intro j
    have hM := M_psd (eta j) S (hP j) hSP
    have h1 := trace_sq_le_rank_mul _ hM
    rw [trace_M (eta j) S (hP j), trace_M_sq (eta j) S (hP j)] at h1
    refine le_trans h1 (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact_mod_cast le_trans (rank_M_le (eta j) S) (rank_sqrt_le (eta j) (hP j))
    · rw [← trace_M_sq (eta j) S (hP j), trace_pow_re_eq _ hM.1 2]
      exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  -- the mean state rescaled
  have hNC : ((N : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]; exact ne_of_gt hNR
  have hsum_eta : ∑ j, eta j = ((N : ℝ) : ℂ) • rho := by
    rw [hrho, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_smul, mul_inv_cancel₀ hNC, one_smul]
  -- the first moment
  have hE : ∑ j, (S * eta j).trace.re = (N : ℝ) * (cfc Real.sqrt rho).trace.re := by
    rw [← Complex.re_sum]
    have h1 : ∑ j, (S * eta j).trace = (S * (∑ j, eta j)).trace := by
      rw [Finset.mul_sum, Matrix.trace_sum]
    rw [h1, hsum_eta, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hS,
      invSqrt_mul_self rho hrhoP, Complex.re_ofReal_mul]
  -- positivity of the two denominators
  have hRk : 0 < ∑ j, (Matrix.rank (eta j) : ℝ) := by
    have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
    refine Finset.sum_pos (fun j _ => ?_) hne
    exact_mod_cast rank_pos_of_trace_one (eta j) (hP j) (hT j)
  have hQ1 : (1:ℝ) ≤ ((cfc Real.sqrt rho).trace.re) ^ 2 * ((rho ^ 2).trace.re) := by
    have hA := trace_cube_le rho hrhoP
    rw [hrhoT, Complex.one_re] at hA
    simpa using hA
  have hQpos : 0 < (rho ^ 2).trace.re := by
    nlinarith [hQ1, sq_nonneg ((cfc Real.sqrt rho).trace.re)]
  -- Sedrakyan
  have hsed : ((N : ℝ) * (cfc Real.sqrt rho).trace.re) ^ 2
      / (∑ j, (Matrix.rank (eta j) : ℝ)) ≤ ∑ j, (S * eta j * S * eta j).trace.re := by
    rw [← hE]
    refine le_trans (Finset.sq_sum_div_le_sum_sq_div Finset.univ _ (fun j _ => ?_)) ?_
    · exact_mod_cast rank_pos_of_trace_one (eta j) (hP j) (hT j)
    · refine Finset.sum_le_sum (fun j _ => ?_)
      rw [div_le_iff₀ (by exact_mod_cast rank_pos_of_trace_one (eta j) (hP j) (hT j)), mul_comm]
      exact hstep j
  have hTsum : ((N : ℝ)) ^ 2 * ((cfc Real.sqrt rho).trace.re) ^ 2
      / (∑ j, (Matrix.rank (eta j) : ℝ)) ≤ ∑ j, (S * eta j * S * eta j).trace.re := by
    rwa [mul_pow] at hsed
  rw [div_le_iff₀ (mul_pos hRk hQpos)]
  calc (1:ℝ) ≤ ((cfc Real.sqrt rho).trace.re) ^ 2 * ((rho ^ 2).trace.re) := hQ1
    _ = ((N : ℝ)⁻¹) ^ 2 * (((N : ℝ)) ^ 2 * ((cfc Real.sqrt rho).trace.re) ^ 2
          / (∑ j, (Matrix.rank (eta j) : ℝ)))
        * ((∑ j, (Matrix.rank (eta j) : ℝ)) * (rho ^ 2).trace.re) := by
        field_simp
    _ ≤ ((N : ℝ)⁻¹) ^ 2 * (∑ j, (S * eta j * S * eta j).trace.re)
        * ((∑ j, (Matrix.rank (eta j) : ℝ)) * (rho ^ 2).trace.re) := by
        gcongr


/-- Pulling a real scalar out of the two states in a PGM success term. -/
theorem scalar_pull (c : ℝ) (S A : Matrix n n ℂ) :
    (S * ((c : ℂ) • A) * S * ((c : ℂ) • A)).trace.re = c ^ 2 * (S * A * S * A).trace.re := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

end PGM

-- ===== the target theorem, at top level =====

open scoped Matrix ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

open QAlgorithms

open QAlgorithms.Papers.Independent.Dependency50.P07 (ensembleMean)

open QAlgorithms.Papers.Independent.Intake100.P57 (ensembleMeanRank)

theorem solution {I : Type} [Fintype I]
    [DecidableEq I] [Nonempty I] (N : ℕ) (hN : 0 < N)
    (eta : Fin N → Matrix I I ℂ) (heta : ∀ i, IsDensityMatrix (eta i)) :
    1 / ((N : ℝ) * ensembleMeanRank eta
        * ((ensembleMean ⟨(fun _ : Fin N => (N : ℝ)⁻¹), eta⟩) ^ 2).trace.re)
      ≤ mixedPgmSuccess (fun _ : Fin N => (N : ℝ)⁻¹) eta := by
  classical
  have hNR : (0:ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcore := PGM.pgm_core N hN eta (fun j => (heta j).1) (fun j => (heta j).2)
    (∑ j, ((N : ℝ)⁻¹ : ℂ) • eta j)
    (cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (∑ j, ((N : ℝ)⁻¹ : ℂ) • eta j)) rfl rfl
  -- the mean state
  have hmean : ensembleMean (⟨(fun _ : Fin N => (N : ℝ)⁻¹), eta⟩
      : QAlgorithms.Papers.Independent.Dependency50.P07.CQData (Fin N) I)
      = ∑ j, (Complex.ofReal ((N : ℝ)⁻¹)) • eta j := rfl
  -- the mean rank
  have hrank : (N : ℝ) * ensembleMeanRank eta = ∑ j, (Matrix.rank (eta j) : ℝ) := by
    rw [QAlgorithms.Papers.Independent.Intake100.P57.ensembleMeanRank, ← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt hNR), one_mul]
  -- the success probability
  have hsucc : mixedPgmSuccess (fun _ : Fin N => (N : ℝ)⁻¹) eta
      = ((N : ℝ)⁻¹) ^ 2 * ∑ j, ((cfc (fun x : ℝ => (Real.sqrt x)⁻¹)
          (∑ k, (Complex.ofReal ((N : ℝ)⁻¹)) • eta k)) * eta j
          * (cfc (fun x : ℝ => (Real.sqrt x)⁻¹)
              (∑ k, (Complex.ofReal ((N : ℝ)⁻¹)) • eta k)) * eta j).trace.re := by
    rw [QAlgorithms.mixedPgmSuccess, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => PGM.scalar_pull _ _ _)
  rw [hmean, hrank, hsucc]
  simp only [Complex.ofReal_inv]
  exact hcore

end
