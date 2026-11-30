-- Prove2me | solution 1 for SublinearPauli.Fidelity.sublinear_shadow_norm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:07:40.445438+00:00
-- url     : https://prove2.me/submissions/2b918670-b799-4811-a060-e65d81623973

import Mathlib
import Theorems.hex_a7.hex_6f.Thm_SublinearPauli_Fidelity_biased_norm_graph_reduction
import Theorems.hex_3d.hex_7f.Thm_SublinearPauli_Fidelity_edge_weight_hypercontractive
import Theorems.hex_db.hex_45.Thm_SublinearPauli_Fidelity_lab_state_norm
import Theorems.hex_47.hex_48.Thm_SublinearPauli_Fidelity_pauli_parseval
import Theorems.hex_68.hex_35.Thm_SublinearPauli_Fidelity_density_argmax

open ClassicalShadow.Linear
open SublinearPauli.Fidelity
open scoped ComplexOrder

lemma t2Aux_lam_pos : 0 < lam := by
  unfold lam; positivity

lemma t2Aux_lam_lt_one : lam < 1 := by
  unfold lam
  have h : Real.sqrt 33 < 7 := by
    rw [show (7 : ℝ) = Real.sqrt 49 by
      rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma t2Aux_coeff_smul {N : ℕ} (c : ℝ) (O : Op N) (Q : PauliString N) :
    coeff ((c : ℂ) • O) Q = c * coeff O Q := by
  unfold coeff DirectFidelity.State.chi
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_div_assoc]

lemma t2Aux_overlap_smul {N : ℕ} (c : ℝ) (O : Op N) (B : PauliBasis N)
    (x : PSDPolyApprox.Cube N) :
    overlapStat ((c : ℂ) • O) B x = c * overlapStat O B x := by
  unfold overlapStat
  simp_rw [t2Aux_coeff_smul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

lemma t2Aux_biased_smul {N : ℕ} (c : ℝ) (σ O : Op N) :
    biasedNorm σ ((c : ℂ) • O) = c ^ 2 * biasedNorm σ O := by
  unfold biasedNorm
  simp_rw [t2Aux_overlap_smul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma t2Aux_frob_smul {N : ℕ} (c : ℝ) (O : Op N) :
    frobSq ((c : ℂ) • O) = c ^ 2 * frobSq O := by
  unfold frobSq QAlgorithms.Papers.Independent.Advance50.P38.frobSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

lemma t2Aux_frobSq_eq {N : ℕ} (O : Op N) (hO : O.IsHermitian) :
    frobSq O = (O * O).trace.re := by
  unfold frobSq QAlgorithms.Papers.Independent.Advance50.P38.frobSq
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : O j i = (starRingEnd ℂ) (O i j) := by
    have := congrFun (congrFun hO i) j
    simp only [Matrix.conjTranspose_apply] at this
    rw [← this]; simp
  rw [h, Complex.mul_conj]; simp

lemma t2Aux_energyE_nonneg {N : ℕ} (γ : ℝ) (ρ : Op N) : 0 ≤ energyE γ ρ := by
  unfold energyE
  refine Finset.sum_nonneg fun Q _ => Finset.sum_nonneg fun Q' _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

lemma t2Aux_energyW_nonneg {N : ℕ} (γ : ℝ) (σ : Op N) : 0 ≤ energyW γ σ := by
  unfold energyW
  refine Finset.sum_nonneg fun Q _ => Finset.sum_nonneg fun Q' _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

/-- The exponent bookkeeping of the proof of Theorem 2. -/
lemma t2Aux_constant (N : ℕ) :
    ((4 / 3 : ℝ) ^ N * (4 : ℝ) ^ ((N : ℝ) * ((lam - 1) / (1 + lam)))) ^ (1 + lam) *
        (2 : ℝ) ^ ((N : ℝ) * (1 - 2 * lam)) / (2 : ℝ) ^ N =
      (rateA N / (3 : ℝ) ^ N) ^ 2 := by
  have hl0 := t2Aux_lam_pos
  have hl1 := t2Aux_lam_lt_one
  have hpos1 : 0 < ((4 / 3 : ℝ) ^ N * (4 : ℝ) ^ ((N : ℝ) * ((lam - 1) / (1 + lam)))) := by
    positivity
  have hL : 0 < ((4 / 3 : ℝ) ^ N * (4 : ℝ) ^ ((N : ℝ) * ((lam - 1) / (1 + lam)))) ^ (1 + lam) *
        (2 : ℝ) ^ ((N : ℝ) * (1 - 2 * lam)) / (2 : ℝ) ^ N := by positivity
  have hR : 0 < (rateA N / (3 : ℝ) ^ N) ^ 2 := by unfold rateA; positivity
  refine Real.log_injOn_pos (Set.mem_Ioi.2 hL) (Set.mem_Ioi.2 hR) ?_
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), h4]
  have hs3 : Real.log (Real.sqrt 3) = Real.log 3 / 2 := by
    rw [Real.log_sqrt (by norm_num)]
  have hne : (1 + lam) ≠ 0 := by linarith
  have hA : Real.log ((4 / 3 : ℝ) ^ N * (4 : ℝ) ^ ((N : ℝ) * ((lam - 1) / (1 + lam)))) =
      N * (2 * Real.log 2 - Real.log 3) + N * ((lam - 1) / (1 + lam)) * (2 * Real.log 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow (by norm_num),
      h43, h4]
  have hLHS : Real.log (((4 / 3 : ℝ) ^ N * (4 : ℝ) ^ ((N : ℝ) * ((lam - 1) / (1 + lam)))) ^ (1 + lam) *
        (2 : ℝ) ^ ((N : ℝ) * (1 - 2 * lam)) / (2 : ℝ) ^ N) =
      (1 + lam) * (N * (2 * Real.log 2 - Real.log 3) + N * ((lam - 1) / (1 + lam)) * (2 * Real.log 2))
        + N * (1 - 2 * lam) * Real.log 2 - N * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hpos1, hA, Real.log_rpow (by norm_num), Real.log_pow]
  have hRHS : Real.log ((rateA N / (3 : ℝ) ^ N) ^ 2) =
      2 * (lam * N * Real.log 2 + (1 - lam) * N * (Real.log 3 / 2) - N * Real.log 3) := by
    unfold rateA
    rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
      Real.log_rpow (by positivity), Real.log_pow, hs3]
    push_cast; ring
  rw [hLHS, hRHS]
  field_simp
  ring

/-- Theorem 2's bound for a density matrix `ρ` (proof of Theorem 2, §5.5, p.16). -/
lemma t2Aux_density_bound {N : ℕ} (ρ σ : Op N) (hρ : WildeQIT.IsDensityOperator ρ)
    (hσ : WildeQIT.IsDensityOperator σ) :
    biasedNorm σ ρ ≤ rateA N / (3 : ℝ) ^ N * frobSq ρ := by
  have hl0 := t2Aux_lam_pos
  have hl1 := t2Aux_lam_lt_one
  have hL2 := biased_norm_graph_reduction ρ σ hρ hσ lam hl0.le hl1
  -- edge weight at γ = λ keeps the purity factor
  have hE := edge_weight_hypercontractive ρ lam hl0.le
  have hexp : 2 * (1 + lam) / (1 + lam) = 2 := by field_simp
  rw [hexp] at hE
  have hF : ∑ Q : PauliString N, |coeff ρ Q| ^ (2 : ℝ) = frobSq ρ := by
    rw [t2Aux_frobSq_eq ρ hρ.1.1, ← pauli_parseval ρ ρ hρ.1.1 hρ.1.1]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Real.rpow_two, sq_abs, sq]
  rw [hF] at hE
  have hFnn : 0 ≤ frobSq ρ := by
    unfold frobSq QAlgorithms.Papers.Independent.Advance50.P38.frobSq
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  -- lab-state norm at γ = λ
  obtain ⟨m, hm, hmle⟩ := lab_state_norm (N := N) lam hl0.le hl1
  have hW : energyW lam σ ≤ (2 : ℝ) ^ ((N : ℝ) * ((1 - 2 * lam) / (1 - lam))) :=
    (hm.2 ⟨σ, hσ, rfl⟩).trans hmle
  set cE := (4 / 3 : ℝ) ^ N * (4 : ℝ) ^ ((N : ℝ) * ((lam - 1) / (1 + lam))) with hcE
  have hcEpos : 0 < cE := by positivity
  have hE0 := t2Aux_energyE_nonneg lam ρ
  have hW0 := t2Aux_energyW_nonneg lam σ
  have h1 : energyE lam ρ ^ (1 + lam) ≤ cE ^ (1 + lam) * frobSq ρ ^ 2 := by
    calc energyE lam ρ ^ (1 + lam) ≤ (cE * frobSq ρ ^ (2 / (1 + lam))) ^ (1 + lam) :=
          Real.rpow_le_rpow hE0 hE (by linarith)
      _ = cE ^ (1 + lam) * frobSq ρ ^ 2 := by
          rw [Real.mul_rpow hcEpos.le (by positivity), ← Real.rpow_mul hFnn]
          congr 1
          rw [show 2 / (1 + lam) * (1 + lam) = (2 : ℕ) by push_cast; field_simp]
          exact Real.rpow_natCast _ 2
  have h2 : energyW lam σ ^ (1 - lam) ≤ (2 : ℝ) ^ ((N : ℝ) * (1 - 2 * lam)) := by
    calc energyW lam σ ^ (1 - lam) ≤
          ((2 : ℝ) ^ ((N : ℝ) * ((1 - 2 * lam) / (1 - lam)))) ^ (1 - lam) :=
          Real.rpow_le_rpow hW0 hW (by linarith)
      _ = (2 : ℝ) ^ ((N : ℝ) * (1 - 2 * lam)) := by
          rw [← Real.rpow_mul (by norm_num)]
          congr 1
          have : (1 - lam) ≠ 0 := by linarith
          field_simp
  have h3 : energyE lam ρ ^ (1 + lam) * energyW lam σ ^ (1 - lam) / (2 : ℝ) ^ N ≤
      (rateA N / (3 : ℝ) ^ N * frobSq ρ) ^ 2 := by
    have hc := t2Aux_constant N
    rw [← hcE] at hc
    calc energyE lam ρ ^ (1 + lam) * energyW lam σ ^ (1 - lam) / (2 : ℝ) ^ N ≤
          cE ^ (1 + lam) * frobSq ρ ^ 2 * (2 : ℝ) ^ ((N : ℝ) * (1 - 2 * lam)) / (2 : ℝ) ^ N := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (cE ^ (1 + lam) * (2 : ℝ) ^ ((N : ℝ) * (1 - 2 * lam)) / (2 : ℝ) ^ N) * frobSq ρ ^ 2 := by
          ring
      _ = (rateA N / (3 : ℝ) ^ N * frobSq ρ) ^ 2 := by rw [hc]; ring
  have hR : 0 ≤ rateA N / (3 : ℝ) ^ N * frobSq ρ := by
    unfold rateA; positivity
  calc biasedNorm σ ρ ≤ _ := hL2
    _ ≤ Real.sqrt ((rateA N / (3 : ℝ) ^ N * frobSq ρ) ^ 2) := Real.sqrt_le_sqrt h3
    _ = rateA N / (3 : ℝ) ^ N * frobSq ρ := Real.sqrt_sq hR

lemma t2Aux_psd_bound {N : ℕ} (O σ : Op N) (hO : O.PosSemidef)
    (hσ : WildeQIT.IsDensityOperator σ) :
    biasedNorm σ O ≤ rateA N / (3 : ℝ) ^ N * frobSq O := by
  set t : ℝ := O.trace.re with ht
  have htr : O.trace = (t : ℂ) := by
    have hdiag : ∀ i, (O i i).im = 0 := fun i => by
      have := hO.diag_nonneg (i := i)
      exact (Complex.nonneg_iff.1 this).2.symm
    apply Complex.ext
    · simp [ht]
    · simp [Matrix.trace, Complex.im_sum, hdiag]
  have ht0 : 0 ≤ t := by
    rw [ht, Matrix.trace, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => (Complex.nonneg_iff.1 (hO.diag_nonneg (i := i))).1
  rcases ht0.lt_or_eq with htpos | htz
  · set ρ : Op N := ((1 / t : ℝ) : ℂ) • O with hρdef
    have hρ : WildeQIT.IsDensityOperator ρ := by
      refine ⟨hO.smul (by positivity), ?_⟩
      rw [hρdef, Matrix.trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul]
      congr 1
      field_simp
    have hOρ : O = (t : ℂ) • ρ := by
      rw [hρdef, smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel htpos.ne', Complex.ofReal_one,
        one_smul]
    rw [hOρ, t2Aux_biased_smul, t2Aux_frob_smul]
    have := t2Aux_density_bound ρ σ hρ hσ
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    calc t ^ 2 * biasedNorm σ ρ ≤ t ^ 2 * (rateA N / (3 : ℝ) ^ N * frobSq ρ) :=
          mul_le_mul_of_nonneg_left this ht2
      _ = rateA N / (3 : ℝ) ^ N * (t ^ 2 * frobSq ρ) := by ring
  · -- zero trace: O = 0
    have hO0 : O = 0 := by
      apply (hO.trace_eq_zero_iff).1
      rw [htr, ← htz]; simp
    subst hO0
    have h0 : (0 : Op N) = ((0 : ℝ) : ℂ) • (0 : Op N) := by simp
    rw [h0, t2Aux_biased_smul, t2Aux_frob_smul]
    simp

lemma t2Aux_pointwise {N : ℕ} (σ O : Op N) :
    (1 / (3 : ℝ) ^ N) * ∑ B : PauliBasis N, ∑ x : PSDPolyApprox.Cube N,
      bornProb σ B x * (∑ S : Finset (Fin N),
        coeff O (restrict B S) * (3 : ℝ) ^ S.card * PSDPolyApprox.chi S x) ^ 2 =
      (2 : ℝ) ^ N * (3 : ℝ) ^ N * biasedNorm σ O := by
  unfold biasedNorm
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hS : ∑ S : Finset (Fin N), coeff O (restrict B S) * (3 : ℝ) ^ S.card * PSDPolyApprox.chi S x =
      (3 : ℝ) ^ N * ∑ S : Finset (Fin N),
        coeff O (restrict B S) * PSDPolyApprox.chi S x / (3 : ℝ) ^ (N - S.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hc : S.card ≤ N := by
      simpa using Finset.card_le_univ S
    rw [pow_sub₀ (3 : ℝ) (by norm_num) hc]
    field_simp
  unfold overlapStat
  rw [hS]
  have h2 : Real.sqrt ((2 : ℝ) ^ N) ^ 2 = (2 : ℝ) ^ N := Real.sq_sqrt (by positivity)
  have h2p : 0 < Real.sqrt ((2 : ℝ) ^ N) := by positivity
  field_simp
  rw [h2]

lemma t2Aux_continuous {N : ℕ} (O : Op N) : Continuous fun σ : Op N => biasedNorm σ O := by
  unfold biasedNorm bornProb
  fun_prop

theorem solution {N : ℕ} (O : Op N) (hO : O.PosSemidef) :
    IsGreatest {v : ℝ | ∃ σ : Op N, WildeQIT.IsDensityOperator σ ∧ v = biasedNorm σ O}
        (shadowNormSq O / (3 : ℝ) ^ N) ∧
      shadowNormSq O / (3 : ℝ) ^ N ≤ rateA N / (3 : ℝ) ^ N * frobSq O := by
  obtain ⟨σ₀, hσ₀, hmax⟩ := density_argmax (fun σ : Op N => biasedNorm σ O) (t2Aux_continuous O)
  have hval : shadowNormSq O / (3 : ℝ) ^ N = biasedNorm σ₀ O := by
    unfold shadowNormSq
    simp_rw [t2Aux_pointwise]
    have hsup : (⨆ σ : {σ : Op N // WildeQIT.IsDensityOperator σ},
        (2 : ℝ) ^ N * (3 : ℝ) ^ N * biasedNorm σ.1 O) =
        (2 : ℝ) ^ N * (3 : ℝ) ^ N * biasedNorm σ₀ O := by
      have hne : Nonempty {σ : Op N // WildeQIT.IsDensityOperator σ} := ⟨⟨σ₀, hσ₀⟩⟩
      have hle : ∀ τ : {σ : Op N // WildeQIT.IsDensityOperator σ},
          (2 : ℝ) ^ N * (3 : ℝ) ^ N * biasedNorm τ.1 O ≤
            (2 : ℝ) ^ N * (3 : ℝ) ^ N * biasedNorm σ₀ O := fun τ =>
        mul_le_mul_of_nonneg_left (hmax τ.1 τ.2) (by positivity)
      apply le_antisymm (ciSup_le hle)
      exact le_ciSup (f := fun τ : {σ : Op N // WildeQIT.IsDensityOperator σ} =>
        (2 : ℝ) ^ N * (3 : ℝ) ^ N * biasedNorm τ.1 O) ⟨_, Set.forall_mem_range.2 hle⟩ ⟨σ₀, hσ₀⟩
    rw [hsup]
    field_simp
  rw [hval]
  refine ⟨⟨⟨σ₀, hσ₀, rfl⟩, ?_⟩, t2Aux_psd_bound O σ₀ hO hσ₀⟩
  rintro v ⟨τ, hτ, rfl⟩
  exact hmax τ hτ
