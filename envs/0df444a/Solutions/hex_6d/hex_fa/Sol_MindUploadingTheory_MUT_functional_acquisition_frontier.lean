-- Prove2me | solution 1 for MindUploadingTheory.MUT_functional_acquisition_frontier
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T10:55:06.174574+00:00
-- url     : https://prove2.me/submissions/e66e60e8-af28-47d0-ba6e-7c42200272f5

import Definitions.hex_c9.hex_f1.Def_MUT_FunctionalAcquisition
open scoped BigOperators Matrix ComplexOrder
namespace MindUploadingTheory

noncomputable def mixCh {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (N1 N2 : WildeQIT.QChannel I (R × I)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    WildeQIT.QChannel I (R × I) where
  ι := N1.ι ⊕ N2.ι
  K := Sum.elim (fun i => (Real.sqrt t) • N1.K i) (fun j => (Real.sqrt (1 - t)) • N2.K j)
  complete := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Real.mul_self_sqrt ht0, Real.mul_self_sqrt (by linarith), ← Finset.smul_sum,
      ← Finset.smul_sum, N1.complete, N2.complete, ← add_smul]
    simp

lemma mixCh_apply {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (N1 N2 : WildeQIT.QChannel I (R × I)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (X : Matrix I I ℂ) :
    (mixCh N1 N2 t ht0 ht1).apply X = t • N1.apply X + (1 - t) • N2.apply X := by
  unfold WildeQIT.QChannel.apply
  show ∑ i : N1.ι ⊕ N2.ι, _ = _
  rw [Fintype.sum_sum_type]
  simp only [mixCh, Sum.elim_inl, Sum.elim_inr, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Real.mul_self_sqrt ht0, Real.mul_self_sqrt (by linarith), Finset.smul_sum, Finset.smul_sum]


lemma exp_comb {I : Type} [Fintype I] (M A B : Matrix I I ℂ) (t s : ℝ) :
    MUT_expectation M (t • A + s • B) = t * MUT_expectation M A + s * MUT_expectation M B := by
  unfold MUT_expectation
  simp [Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul]

lemma branch_mix {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (N1 N2 : WildeQIT.QChannel I (R × I)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (r : R) (X : Matrix I I ℂ) :
    MUT_recordBranch (mixCh N1 N2 t ht0 ht1) r X
      = t • MUT_recordBranch N1 r X + (1 - t) • MUT_recordBranch N2 r X := by
  ext a b
  simp [MUT_recordBranch, mixCh_apply]

lemma output_mix {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (N1 N2 : WildeQIT.QChannel I (R × I)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (X : Matrix I I ℂ) :
    MUT_recordOutput (mixCh N1 N2 t ht0 ht1) X
      = t • MUT_recordOutput N1 X + (1 - t) • MUT_recordOutput N2 X := by
  unfold MUT_recordOutput
  simp [branch_mix, Finset.sum_add_distrib, Finset.smul_sum]

lemma risk_mix {I S R : Type} [Fintype I] [Fintype S] [Fintype R] [DecidableEq I]
    (p : S → ℝ) (rho : S → Matrix I I ℂ) (loss : S → R → ℝ)
    (N1 N2 : WildeQIT.QChannel I (R × I)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    MUT_recordRisk p rho loss (mixCh N1 N2 t ht0 ht1)
      = t * MUT_recordRisk p rho loss N1 + (1 - t) * MUT_recordRisk p rho loss N2 := by
  unfold MUT_recordRisk
  simp only [branch_mix, Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.real_smul,
    Complex.re_ofReal_mul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  ring

lemma adm_mix {I S R Q : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (rho : S → Matrix I I ℂ) (M : Q → Matrix I I ℂ) (d1 d2 : ℝ)
    (N1 N2 : WildeQIT.QChannel I (R × I)) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h1 : MUT_recordAdmissible rho M d1 N1) (h2 : MUT_recordAdmissible rho M d2 N2) :
    MUT_recordAdmissible rho M (t * d1 + (1 - t) * d2) (mixCh N1 N2 t ht0 ht1) := by
  intro s q
  have : MUT_recordOutput (mixCh N1 N2 t ht0 ht1) (rho s) - rho s
      = t • (MUT_recordOutput N1 (rho s) - rho s) + (1 - t) • (MUT_recordOutput N2 (rho s) - rho s) := by
    rw [output_mix]; simp only [smul_sub, sub_smul, one_smul]; abel
  rw [this, exp_comb]
  have a1 := h1 s q
  have a2 := h2 s q
  calc _ ≤ |t * _| + |(1 - t) * _| := abs_add_le _ _
    _ = t * |MUT_expectation (M q) (MUT_recordOutput N1 (rho s) - rho s)|
        + (1 - t) * |MUT_expectation (M q) (MUT_recordOutput N2 (rho s) - rho s)| := by
          have e2 : |1 - t| = 1 - t := abs_of_nonneg (by linarith)
          simp only [abs_mul, abs_of_nonneg ht0, e2]
    _ ≤ _ := by nlinarith

noncomputable def idCh {I R : Type} [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]
    (r0 : R) : WildeQIT.QChannel I (R × I) where
  ι := Unit
  K := fun _ => Matrix.of fun ra b => if ra.1 = r0 then (1 : Matrix I I ℂ) ra.2 b else 0
  complete := by
    ext a b
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type]
    split_ifs <;> simp_all

lemma idCh_adm {I S R Q : Type} [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]
    (rho : S → Matrix I I ℂ) (M : Q → Matrix I I ℂ) (r0 : R) (d : ℝ) (hd : 0 ≤ d) :
    MUT_recordAdmissible rho M d (idCh (I := I) r0) := by
  intro s q
  have : MUT_recordOutput (idCh (I := I) r0) (rho s) = rho s := by
    ext a b
    rw [MUT_recordOutput, Matrix.sum_apply]
    simp [MUT_recordBranch, WildeQIT.QChannel.apply, idCh, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type]
    convert one_mul (rho s a b) using 2
    exact_mod_cast (rfl : Finset.univ.card = 1)
  rw [this]; simp [MUT_expectation, hd]


lemma branch_trace_nonneg {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (N : WildeQIT.QChannel I (R × I)) (r : R) (X : Matrix I I ℂ) (hX : X.PosSemidef) :
    0 ≤ (Matrix.trace (MUT_recordBranch N r X)).re := by
  have h : (N.apply X).PosSemidef := by
    unfold WildeQIT.QChannel.apply
    exact Matrix.posSemidef_sum _ fun i _ => hX.mul_mul_conjTranspose_same (N.K i)
  unfold Matrix.trace
  simp only [Matrix.diag, MUT_recordBranch, Complex.re_sum]
  refine Finset.sum_nonneg fun a _ => ?_
  have := h.diag_nonneg (i := (r, a))
  exact (Complex.nonneg_iff.mp this).1

lemma risk_nonneg {I S R : Type} [Fintype I] [Fintype S] [Fintype R] [DecidableEq I]
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (rho : S → Matrix I I ℂ)
    (hrho : ∀ s, (rho s).PosSemidef) (loss : S → R → ℝ) (hloss : ∀ s r, 0 ≤ loss s r)
    (N : WildeQIT.QChannel I (R × I)) : 0 ≤ MUT_recordRisk p rho loss N := by
  unfold MUT_recordRisk
  exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun r _ =>
    mul_nonneg (mul_nonneg (hp s) (hloss s r)) (branch_trace_nonneg N r _ (hrho s))

end MindUploadingTheory

open scoped BigOperators Matrix ComplexOrder in
theorem solution {I S R Q : Type}
    [Fintype I] [Fintype S] [Fintype R] [Fintype Q]
    [DecidableEq I] [Nonempty I] [Nonempty S] [Nonempty R] [Nonempty Q]
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hn : ∑ s, p s = 1)
    (rho : S → Matrix I I ℂ) (hrho : ∀ s, WildeQIT.IsDensityOperator (rho s))
    (loss : S → R → ℝ) (hloss : ∀ s r, 0 ≤ loss s r)
    (M : Q → Matrix I I ℂ)
    (hM : ∀ q, (M q).PosSemidef ∧ ((1 : Matrix I I ℂ) - M q).PosSemidef) :
    AntitoneOn (MindUploadingTheory.MUT_acquisitionValue p rho loss M) (Set.Ici 0) ∧
    ConvexOn ℝ (Set.Ici 0) (MindUploadingTheory.MUT_acquisitionValue p rho loss M) := by
  classical
  open MindUploadingTheory in
  have hrp : ∀ s, (rho s).PosSemidef := fun s => (hrho s).1
  obtain ⟨r0⟩ := ‹Nonempty R›
  set f := MindUploadingTheory.MUT_acquisitionValue p rho loss M with hf
  have hne : ∀ d : ℝ, 0 ≤ d → {v : ℝ | ∃ N : WildeQIT.QChannel I (R × I),
      MindUploadingTheory.MUT_recordAdmissible rho M d N ∧
        v = MindUploadingTheory.MUT_recordRisk p rho loss N}.Nonempty := fun d hd =>
    ⟨_, MindUploadingTheory.idCh r0, MindUploadingTheory.idCh_adm rho M r0 d hd, rfl⟩
  have hbdd : ∀ d : ℝ, BddBelow {v : ℝ | ∃ N : WildeQIT.QChannel I (R × I),
      MindUploadingTheory.MUT_recordAdmissible rho M d N ∧
        v = MindUploadingTheory.MUT_recordRisk p rho loss N} := fun d =>
    ⟨0, by
      rintro v ⟨N, -, rfl⟩
      exact MindUploadingTheory.risk_nonneg p hp rho hrp loss hloss N⟩
  constructor
  · intro a ha b hb hab
    have ha' : (0:ℝ) ≤ a := ha
    show sInf _ ≤ sInf _
    refine csInf_le_csInf (hbdd b) (hne a ha') ?_
    rintro v ⟨N, hN, rfl⟩
    refine ⟨N, fun s q => (hN s q).trans hab, rfl⟩
  · refine ⟨convex_Ici 0, ?_⟩
    intro a ha b hb t u ht hu htu
    have ha' : (0:ℝ) ≤ a := ha
    have hb' : (0:ℝ) ≤ b := hb
    have hu' : u = 1 - t := by linarith
    subst hu'
    have ht1 : t ≤ 1 := by linarith
    have hd : 0 ≤ t * a + (1 - t) * b := by positivity
    show f (t * a + (1 - t) * b) ≤ t * f a + (1 - t) * f b
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨_, ⟨N1, h1, rfl⟩, hv1⟩ := exists_lt_of_csInf_lt (hne a ha') (lt_add_of_pos_right (f a) hε)
    obtain ⟨_, ⟨N2, h2, rfl⟩, hv2⟩ := exists_lt_of_csInf_lt (hne b hb') (lt_add_of_pos_right (f b) hε)
    have key : f (t * a + (1 - t) * b) ≤
        t * MindUploadingTheory.MUT_recordRisk p rho loss N1
          + (1 - t) * MindUploadingTheory.MUT_recordRisk p rho loss N2 := by
      rw [← MindUploadingTheory.risk_mix p rho loss N1 N2 t ht ht1]
      exact csInf_le (hbdd _) ⟨_, MindUploadingTheory.adm_mix rho M a b N1 N2 t ht ht1 h1 h2, rfl⟩
    have h1t : t * MindUploadingTheory.MUT_recordRisk p rho loss N1 ≤ t * (f a + ε) :=
      mul_le_mul_of_nonneg_left hv1.le ht
    have h2t : (1 - t) * MindUploadingTheory.MUT_recordRisk p rho loss N2 ≤ (1 - t) * (f b + ε) :=
      mul_le_mul_of_nonneg_left hv2.le (by linarith)
    nlinarith
