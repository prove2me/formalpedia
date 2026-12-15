-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P65.channelFidelity_identity
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:14:25.468611+00:00
-- url     : https://prove2.me/submissions/055b411c-f07e-4b5a-94ac-445c304eae10

import Definitions.hex_df.hex_9b.Def_QAlgorithms_Papers_Independent_Intakenext100_P65

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P65

open MeasureTheory Filter

open QAlgorithms.Papers.Independent.Frontier18.P14 (displacementEntry)

open QAlgorithms.Papers.Independent.Dependency50.P40 (outputFirstChoi)

open scoped ComplexConjugate Matrix Topology

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

lemma wf_sum_diag {d : ℕ} (F : Fin d × Fin d → ℂ) :
    ∑ p : Fin d × Fin d, (if p.1 = p.2 then F p else 0) = ∑ a, F (a, a) := by
  rw [Fintype.sum_prod_type]
  simp

lemma wf_sum_diag2 {d : ℕ} (F : Fin d × Fin d → Fin d × Fin d → ℂ) :
    ∑ i : Fin d × Fin d, ∑ x : Fin d × Fin d,
      (if i.1 = i.2 then (if x.1 = x.2 then F i x else 0) else 0) = ∑ a, ∑ b, F (a, a) (b, b) := by
  have h1 : ∀ i : Fin d × Fin d, (∑ x : Fin d × Fin d,
      (if i.1 = i.2 then (if x.1 = x.2 then F i x else 0) else 0)) =
      if i.1 = i.2 then (∑ b, F i (b, b)) else 0 := by
    intro i
    split_ifs
    · exact wf_sum_diag (fun x => F i x)
    · simp
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  exact wf_sum_diag (fun i => ∑ b, F i (b, b))

lemma wf_P {d : ℕ} (hd : 0 < d) (p q : Fin d × Fin d) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    pureDensity (finiteMaxEntangled (Fin d)) p q =
    if p.1 = p.2 then (if q.1 = q.2 then (1 / d : ℂ) else 0) else 0 := by
  have hdr : (0:ℝ) ≤ d := by positivity
  have h2 : ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹ = 1 / d := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hdr]; simp
  simp only [pureDensity, finiteMaxEntangled, Matrix.of_apply, Fintype.card_fin]
  split_ifs <;> simp
  simpa using h2

lemma wf_ef {d m : ℕ} (hd : 0 < d) (A : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    QuditFidelity.entanglementFidelity d hd (krausApply A) =
      (∑ k, Complex.normSq ((A k).trace)) / (d : ℝ) ^ 2 := by
  have hc : (∑ k, Complex.normSq ((A k).trace)) / (d : ℝ) ^ 2 =
      ((∑ k, (A k).trace * conj ((A k).trace)) / (d : ℂ) ^ 2).re := by
    have : ((d : ℂ) ^ 2) = (((d : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.div_ofReal_re, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.mul_conj]; simp
  rw [hc]
  unfold QuditFidelity.entanglementFidelity effectProb idTensorSuperop
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, wf_P hd, ite_mul, zero_mul]
  rw [wf_sum_diag2]
  simp only [Matrix.of_apply, krausApply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ite_mul, zero_mul, Finset.sum_ite_eq']
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div, map_sum]
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  congr 1
  calc ∑ a : Fin d, ∑ b : Fin d, ∑ k : Fin m, 1 / (d : ℂ) * (A k b b * (1 / (d : ℂ)) * star (A k a a))
      = ∑ a : Fin d, ∑ k : Fin m, ∑ b : Fin d, 1 / (d : ℂ) * (A k b b * (1 / (d : ℂ)) * star (A k a a)) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ k : Fin m, ∑ a : Fin d, ∑ b : Fin d, 1 / (d : ℂ) * (A k b b * (1 / (d : ℂ)) * star (A k a a)) :=
        Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        simp only [Complex.star_def]
        field_simp


lemma cf_B1 : liouvilleBasis 1 = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [liouvilleBasis, pauliX]

lemma cf_B2 : liouvilleBasis 2 = !![0, -Complex.I; Complex.I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [liouvilleBasis, pauliY]

lemma cf_B3 : liouvilleBasis 3 = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [liouvilleBasis, pauliZ]

lemma cf_B0 : liouvilleBasis 0 = !![1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [liouvilleBasis]

lemma cf_pauli (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ σ : Fin 4, (liouvilleBasis σ * (A * liouvilleBasis σ * Aᴴ)).trace =
      2 * (A.trace * conj A.trace) := by
  rw [Fin.sum_univ_four, cf_B0, cf_B1, cf_B2, cf_B3]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.star_def, map_add]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma cf_choi (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    (pureDensity (finiteMaxEntangled (Fin 2)) * ((1 / 2 : ℂ) • outputFirstChoi (krausApply A))).trace =
      (∑ k, (A k).trace * conj ((A k).trace)) / 4 := by
  have hP := wf_P (d := 2) (by decide)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hP, ite_mul, zero_mul]
  rw [wf_sum_diag2]
  simp only [Matrix.smul_apply, outputFirstChoi, QAlgorithms.Papers.Independent.Information100.P34.choi,
    krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
    Fin.sum_univ_two, Fin.sum_univ_four, Complex.star_def, map_add, smul_eq_mul]
  simp
  ring

theorem solution (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (hA : IsKrausFamily A) :
    QuditFidelity.entanglementFidelity 2 (by decide) (krausApply A) =
      (∑ k, Complex.normSq ((A k).trace)) / 4 ∧
    QuditFidelity.entanglementFidelity 2 (by decide) (krausApply A) =
      (liouville (krausApply A)).trace.re / 4 ∧
    QuditFidelity.entanglementFidelity 2 (by decide) (krausApply A) =
      effectProb (pureDensity (finiteMaxEntangled (Fin 2))) ((1 / 2 : ℂ) • outputFirstChoi (krausApply A)) := by
  set c : ℂ := (∑ k, (A k).trace * conj ((A k).trace)) / 4 with hc
  have hcre : c.re = (∑ k, Complex.normSq ((A k).trace)) / 4 := by
    rw [hc, Complex.div_ofNat_re, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.mul_conj]; simp
  have h1 : QuditFidelity.entanglementFidelity 2 (by decide) (krausApply A) = c.re := by
    rw [wf_ef, hcre]
    norm_num
  have h2 : (liouville (krausApply A)).trace = 4 * c := by
    have e : (liouville (krausApply A)).trace =
        ∑ σ : Fin 4, (liouvilleBasis σ * krausApply A (liouvilleBasis σ)).trace / 2 := rfl
    rw [e]
    simp only [krausApply, Finset.mul_sum, Matrix.trace_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_div, cf_pauli]
    rw [hc, ← Finset.mul_sum]
    ring
  have h3 : effectProb (pureDensity (finiteMaxEntangled (Fin 2)))
      ((1 / 2 : ℂ) • outputFirstChoi (krausApply A)) = c.re := by
    unfold effectProb
    rw [cf_choi]
  refine ⟨h1.trans hcre, ?_, h1.trans h3.symm⟩
  rw [h1, h2]
  simp
