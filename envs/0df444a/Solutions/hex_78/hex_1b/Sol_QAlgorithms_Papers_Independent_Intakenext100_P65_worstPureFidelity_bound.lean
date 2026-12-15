-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P65.worstPureFidelity_bound
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:50:09.224953+00:00
-- url     : https://prove2.me/submissions/b6a6b8db-ef05-4708-9d57-6a1677ac3dd8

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

lemma wf_cs {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    Complex.normSq ((Xᴴ * Y).trace) ≤ ((Xᴴ * X).trace).re * ((Yᴴ * Y).trace).re := by
  have ht : ∀ X Y : Matrix (Fin d) (Fin d) ℂ,
      (Xᴴ * Y).trace = ∑ p : Fin d × Fin d, conj (X p.1 p.2) * Y p.1 p.2 := by
    intro X Y
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Complex.star_def]
    exact Finset.sum_comm
  have hx : ∀ X : Matrix (Fin d) (Fin d) ℂ,
      ((Xᴴ * X).trace).re = ∑ p : Fin d × Fin d, ‖X p.1 p.2‖ ^ 2 := by
    intro X
    rw [ht, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  rw [hx, hx, ht, Complex.normSq_eq_norm_sq]
  calc ‖∑ p : Fin d × Fin d, conj (X p.1 p.2) * Y p.1 p.2‖ ^ 2
      ≤ (∑ p : Fin d × Fin d, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl
        intro p _
        rw [norm_mul, RCLike.norm_conj]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma wf_herm {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) : (pureDensity v)ᴴ = pureDensity v := by
  ext i j
  simp [pureDensity, Matrix.conjTranspose_apply, mul_comm]

lemma wf_unit {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) (hv : ‖v‖ = 1) :
    ∑ i, v i * conj (v i) = 1 := by
  have h := EuclideanSpace.norm_eq v
  rw [hv] at h
  have h2 : ∑ i, ‖v i‖ ^ 2 = 1 := (Real.sqrt_eq_one.mp h.symm)
  simp_rw [Complex.mul_conj']
  exact_mod_cast h2

lemma wf_idem {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) (hv : ‖v‖ = 1) :
    pureDensity v * pureDensity v = pureDensity v := by
  ext i j
  have h := wf_unit v hv
  simp only [Matrix.mul_apply, pureDensity, Matrix.of_apply]
  calc ∑ x, v i * conj (v x) * (v x * conj (v j)) = v i * conj (v j) * ∑ x, v x * conj (v x) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    _ = _ := by rw [h, mul_one]

lemma wf_trace {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) (hv : ‖v‖ = 1) :
    (pureDensity v).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply]
  exact wf_unit v hv

lemma wf_rank {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) (A : Matrix (Fin d) (Fin d) ℂ) :
    pureDensity v * A * pureDensity v = (pureDensity v * A).trace • pureDensity v := by
  ext i j
  simp only [Matrix.mul_apply, pureDensity, Matrix.of_apply, Matrix.trace, Matrix.diag,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma wf_f {d m : ℕ} (v : EuclideanSpace ℂ (Fin d)) (A : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    effectProb (pureDensity v) (krausApply A (pureDensity v)) =
      ∑ k, Complex.normSq ((pureDensity v * A k).trace) := by
  unfold effectProb krausApply
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc, ← mul_assoc, wf_rank, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have h : (pureDensity v * (A k)ᴴ).trace = conj ((pureDensity v * A k).trace) := by
    have e : pureDensity v * (A k)ᴴ = (A k * pureDensity v)ᴴ := by
      rw [Matrix.conjTranspose_mul, wf_herm]
    rw [e, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
    rfl
  rw [h, Complex.mul_conj]; simp

lemma wf_ab (t : ℝ) (ht : 0 ≤ t) (a b : ℂ) :
    t * Complex.normSq (a + b) ≤ (1 + t) * t * Complex.normSq a + (1 + t) * Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg (t * a.re - b.re), sq_nonneg (t * a.im - b.im)]

theorem solution (d : ℕ) (hd : 0 < d)
    (T : Superop (Fin d) (Fin d)) (hT : IsChannel T) :
    (∃ v : EuclideanSpace ℂ (Fin d), ‖v‖ = 1 ∧
      effectProb (pureDensity v) (T (pureDensity v)) = worstPureFidelity d T) ∧
    1 - (d : ℝ) * Real.sqrt (1 - (QuditFidelity.entanglementFidelity d hd T) ^ 2) ≤
      worstPureFidelity d T := by
  obtain ⟨m, A, hA, hTA⟩ := hT
  have hTe : T = krausApply A := funext hTA
  subst hTe
  unfold IsKrausFamily at hA
  have hdr : (1:ℝ) ≤ d := by exact_mod_cast hd
  set S : ℝ := ∑ k, Complex.normSq ((A k).trace) with hS
  set F : ℝ := QuditFidelity.entanglementFidelity d hd (krausApply A) with hF
  have hFS : F = S / (d : ℝ) ^ 2 := wf_ef hd A
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _)
  -- S ≤ d^2
  have hS1 : S ≤ (d : ℝ) ^ 2 := by
    have h1 : ∀ k, Complex.normSq ((A k).trace) ≤ (d : ℝ) * (((A k)ᴴ * A k).trace).re := by
      intro k
      have := wf_cs (1 : Matrix (Fin d) (Fin d) ℂ) (A k)
      simpa using this
    calc S ≤ ∑ k, (d : ℝ) * (((A k)ᴴ * A k).trace).re := Finset.sum_le_sum (fun k _ => h1 k)
      _ = (d : ℝ) * ((∑ k, (A k)ᴴ * A k).trace).re := by
          rw [Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
      _ = (d : ℝ) ^ 2 := by rw [hA]; simp; ring
  have hF0 : 0 ≤ F := by rw [hFS]; positivity
  have hF1 : F ≤ 1 := by
    rw [hFS, div_le_one (by positivity)]; exact hS1
  -- pointwise bound
  have hpt : ∀ v : EuclideanSpace ℂ (Fin d), ‖v‖ = 1 →
      1 - (d : ℝ) * (1 - F) ≤ effectProb (pureDensity v) (krausApply A (pureDensity v)) := by
    intro v hv
    rw [wf_f]
    set p := pureDensity v with hp
    set Q : Matrix (Fin d) (Fin d) ℂ := 1 - p with hQ
    have hQh : Qᴴ = Q := by rw [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, wf_herm]
    have hQQ : Q * Q = Q := by
      have hpp : p * p = p := wf_idem v hv
      rw [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hpp]; simp
    have hQt : (Q.trace).re = (d : ℝ) - 1 := by
      rw [hQ, Matrix.trace_sub, wf_trace v hv]; simp
    have hsplit : ∀ k, (A k).trace = (p * A k).trace + (A k * Q).trace := by
      intro k
      rw [hQ, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one, Matrix.trace_mul_comm p (A k)]; ring
    have hb : ∀ k, Complex.normSq ((A k * Q).trace) ≤
        ((d : ℝ) - 1) * (((A k * Q)ᴴ * (A k * Q)).trace).re := by
      intro k
      have h := wf_cs Q (A k * Q)
      have e : (Q * (A k * Q)).trace = (A k * Q).trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hQQ]
      rw [hQh, e, hQQ, hQt] at h
      exact h
    have hbsum : ∑ k, (((A k * Q)ᴴ * (A k * Q)).trace).re = (d : ℝ) - 1 := by
      have : ∀ k, (A k * Q)ᴴ * (A k * Q) = Q * ((A k)ᴴ * A k) * Q := by
        intro k
        rw [Matrix.conjTranspose_mul, hQh]
        simp only [Matrix.mul_assoc]
      simp_rw [this]
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hA,
        Matrix.mul_one, hQQ, hQt]
    set f : ℝ := ∑ k, Complex.normSq ((p * A k).trace) with hf
    have hmain : ((d : ℝ) - 1) * S ≤ (d : ℝ) * ((d : ℝ) - 1) * f + (d : ℝ) * ((d : ℝ) - 1) ^ 2 := by
      have hk : ∀ k, ((d : ℝ) - 1) * Complex.normSq ((A k).trace) ≤
          (d : ℝ) * ((d : ℝ) - 1) * Complex.normSq ((p * A k).trace) +
          (d : ℝ) * (((d : ℝ) - 1) * (((A k * Q)ᴴ * (A k * Q)).trace).re) := by
        intro k
        rw [hsplit k]
        have h1 := wf_ab ((d : ℝ) - 1) (by linarith) ((p * A k).trace) ((A k * Q).trace)
        have h2 := hb k
        have h3 : (0:ℝ) ≤ d := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h2 h3]
      calc ((d : ℝ) - 1) * S = ∑ k, ((d : ℝ) - 1) * Complex.normSq ((A k).trace) := by
            rw [hS, Finset.mul_sum]
        _ ≤ ∑ k, ((d : ℝ) * ((d : ℝ) - 1) * Complex.normSq ((p * A k).trace) +
            (d : ℝ) * (((d : ℝ) - 1) * (((A k * Q)ᴴ * (A k * Q)).trace).re)) :=
            Finset.sum_le_sum (fun k _ => hk k)
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hbsum]
            ring
    have hdS : S = (d : ℝ) ^ 2 * F := by rw [hFS]; field_simp
    rcases eq_or_lt_of_le hdr with h1 | h1
    · -- d = 1
      have hd1 : (d : ℝ) = 1 := h1.symm
      have hbz : ∀ k, (A k * Q).trace = 0 := by
        intro k
        have h := hb k
        rw [hd1] at h
        have h' : Complex.normSq ((A k * Q).trace) ≤ 0 := by linarith
        exact Complex.normSq_eq_zero.mp (le_antisymm h' (Complex.normSq_nonneg _))
      have hSf : S = f := by
        rw [hS, hf]
        apply Finset.sum_congr rfl
        intro k _
        rw [hsplit k, hbz k, add_zero]
      rw [hd1] at hdS ⊢
      linarith
    · have hpos : 0 < (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
      rw [hdS] at hmain
      have : (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) * F) ≤ (d : ℝ) * ((d : ℝ) - 1) * (f + ((d : ℝ) - 1)) := by
        nlinarith
      have h2 := le_of_mul_le_mul_left this hpos
      linarith
  -- attainment
  have hcont : Continuous (fun v : EuclideanSpace ℂ (Fin d) =>
      effectProb (pureDensity v) (krausApply A (pureDensity v))) := by
    unfold effectProb krausApply pureDensity
    fun_prop
  have hset : {r : ℝ | ∃ v : EuclideanSpace ℂ (Fin d), ‖v‖ = 1 ∧
      r = effectProb (pureDensity v) (krausApply A (pureDensity v))} =
      (fun v : EuclideanSpace ℂ (Fin d) => effectProb (pureDensity v) (krausApply A (pureDensity v))) ''
        Metric.sphere 0 1 := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_image, mem_sphere_iff_norm, sub_zero]
    constructor
    · rintro ⟨v, hv, hr⟩; exact ⟨v, hv, hr.symm⟩
    · rintro ⟨v, hv, hr⟩; exact ⟨v, hv, hr.symm⟩
  have hcomp : IsCompact ((fun v : EuclideanSpace ℂ (Fin d) =>
      effectProb (pureDensity v) (krausApply A (pureDensity v))) '' Metric.sphere 0 1) :=
    (isCompact_sphere 0 1).image hcont
  have hne : ((fun v : EuclideanSpace ℂ (Fin d) =>
      effectProb (pureDensity v) (krausApply A (pureDensity v))) '' Metric.sphere 0 1).Nonempty := by
    refine ⟨_, ⟨EuclideanSpace.single ⟨0, hd⟩ 1, ?_, rfl⟩⟩
    simp
  have hmem := hcomp.sInf_mem hne
  obtain ⟨v, hv, hr⟩ := hmem
  have hv1 : ‖v‖ = 1 := by simpa using hv
  have hw : worstPureFidelity d (krausApply A) =
      effectProb (pureDensity v) (krausApply A (pureDensity v)) := by
    unfold worstPureFidelity
    rw [hset]
    exact hr.symm
  refine ⟨⟨v, hv1, hw.symm⟩, ?_⟩
  rw [hw]
  have hsq : 1 - F ≤ Real.sqrt (1 - F ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have := hpt v hv1
  nlinarith
