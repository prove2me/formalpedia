-- Prove2me | solution 1 for LindbladTolerant.Testing.algorithm_protocol_realization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:39:05.563587+00:00
-- url     : https://prove2.me/submissions/7b1f0a92-0091-4c91-8428-8bbcf7ea628e

import Theorems.hex_2b.hex_44.Thm_LindbladTolerant_Testing_PROT_binary_flag_protocol
import Theorems.hex_51.hex_fe.Thm_LindbladTolerant_Testing_PROT_flag_preparation
import Theorems.hex_8d.hex_1c.Thm_LindbladTolerant_Testing_PROT_estimator_effect
import Theorems.hex_0a.hex_73.Thm_LindbladTolerant_Testing_Aux_lindblad_evolution_channel
import Theorems.hex_74.hex_ca.Thm_LindbladTolerant_Testing_copy_count_range_bound
import Theorems.hex_b2.hex_3c.Thm_LindbladTolerant_Testing_upper_parameter_bounds

set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
open scoped BigOperators Matrix
open LindbladTolerant.Testing

lemma prot_lift_one {X Y S : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype S] [DecidableEq S] :
    Matrix.of (fun (i j : X × (Y × S)) =>
      if i.1 = j.1 ∧ i.2.1 = j.2.1 then (1 : Matrix S S ℂ) i.2.2 j.2.2 else 0) = 1 := by
  ext i j
  obtain ⟨a, b, c⟩ := i
  obtain ⟨a', b', c'⟩ := j
  simp only [Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c = c' <;> simp [h1, h2, h3]

lemma prot_lift_zero {X Y S : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype S] [DecidableEq S] :
    Matrix.of (fun (i j : X × (Y × S)) =>
      if i.1 = j.1 ∧ i.2.1 = j.2.1 then (0 : Matrix S S ℂ) i.2.2 j.2.2 else 0) = 0 := by
  ext i j
  simp

theorem solution {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (bound eps1 eps2 : ℝ) (hbound : 0 < bound) (he1 : 0 ≤ eps1)
    (he12 : eps1 < eps2) (he2 : eps2 ≤ bound / Real.sqrt 2) :
    ∃ p : Protocol n ℕ, Admissible p ∧
      p.queries = attemptCount k bound eps1 eps2 ∧
      TimeAtMost p (totalTime k eps1 eps2) ∧
      ∀ g, SourceClass k bound g → ∀ b : Bool,
        outputProbability p g b = ENNReal.ofReal (algorithmProbability k bound eps1 eps2 g b) := by
  have hCC := copy_count_range_bound k hk
  obtain ⟨hTpos, -, -⟩ := (upper_parameter_bounds k hk hCC.1).2 eps1 eps2 he1 he12
  have he2pos : 0 < eps2 := lt_of_le_of_lt he1 he12
  have hδ0 : 0 < testAccuracy eps1 eps2 := by
    unfold testAccuracy; apply div_pos <;> linarith
  have hδ1 : testAccuracy eps1 eps2 ≤ 1/16 := by
    unfold testAccuracy; rw [div_le_iff₀ (by positivity)]; linarith
  have hCR : copyCount k (testAccuracy eps1 eps2) ≤ retainedCount k eps1 eps2 :=
    (hCC.2 n hn _ hδ0 hδ1).1
  have hM1 : 0 < attemptCount k bound eps1 eps2 := by
    unfold attemptCount
    exact Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hMpos : (0 : ℝ) < (attemptCount k bound eps1 eps2 : ℝ) := by exact_mod_cast hM1
  have ht0 : 0 ≤ attemptTime k bound eps1 eps2 := div_nonneg hTpos.le hMpos.le
  have hMt : (attemptCount k bound eps1 eps2 : ℝ) * attemptTime k bound eps1 eps2 =
      totalTime k eps1 eps2 := by
    unfold attemptTime; field_simp
  obtain ⟨init, F, hinit, hFcp, hFtp, hprep⟩ :=
    PROT.flag_preparation (n := n) (copyCount k (testAccuracy eps1 eps2))
  have hest := fun (f : Fin (attemptCount k bound eps1 eps2) → Bool) =>
    PROT.estimator_effect (n := n) (k := k) (testAccuracy eps1 eps2)
      (fun h => decide ((successCount f : ℝ) / totalTime k eps1 eps2 * Real.sqrt (1+h) ≤
        (eps1+eps2)/2) = true)
  choose Eest hE0 hE1 hEb using hest
  let E' : (Fin (attemptCount k bound eps1 eps2) → Bool) →
      Op (Fin (copyCount k (testAccuracy eps1 eps2)) → Qubits n × Qubits n) := fun f =>
    if (successCount f : ℝ) / totalTime k eps1 eps2 ≤ eps2 / (2 * qConstant k) then 1
    else if 2*eps2 ≤ (successCount f : ℝ) / totalTime k eps1 eps2 then 0
    else if retainedCount k eps1 eps2 ≤ successCount f then Eest f else 1
  have hE'0 : ∀ f, (E' f).PosSemidef := by
    intro f; simp only [E']; split_ifs
    exacts [Matrix.PosSemidef.one, Matrix.PosSemidef.zero, hE0 f, Matrix.PosSemidef.one]
  have hE'1 : ∀ f, (1 - E' f).PosSemidef := by
    intro f; simp only [E']; split_ifs
    · simpa using (Matrix.PosSemidef.zero : (0 : Op (Fin (copyCount k (testAccuracy eps1 eps2)) →
        Qubits n × Qubits n)).PosSemidef)
    · simpa using (Matrix.PosSemidef.one : (1 : Op (Fin (copyCount k (testAccuracy eps1 eps2)) →
        Qubits n × Qubits n)).PosSemidef)
    · exact hE1 f
    · simpa using (Matrix.PosSemidef.zero : (0 : Op (Fin (copyCount k (testAccuracy eps1 eps2)) →
        Qubits n × Qubits n)).PosSemidef)
  obtain ⟨p, hadm, hq, htime, hout⟩ := PROT.binary_flag_protocol (Mem := Qubits n)
    (attemptCount k bound eps1 eps2) (attemptTime k bound eps1 eps2) ht0 init hinit F hFcp hFtp
    E' hE'0 hE'1
  refine ⟨p, hadm, hq, htime _ hTpos.le hMt.le, ?_⟩
  intro g hg b
  have hlind : IsLindblad g := by
    obtain ⟨⟨r, hr, -⟩, -⟩ := hg
    exact ⟨r, hr⟩
  obtain ⟨hcp, htp⟩ := Aux.lindblad_evolution_channel g hlind _ ht0
  rw [hout g hcp b]
  congr 1
  obtain ⟨hherm, hst⟩ := hprep g _ hcp htp
  simp only [algorithmProbability]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  obtain ⟨htr, hmid⟩ := hst _ f
  by_cases h1 : (successCount f : ℝ) / totalTime k eps1 eps2 ≤ eps2 / (2 * qConstant k)
  · have hE : E' f = 1 := by simp only [E', if_pos h1]
    rw [hE]
    cases b
    · simp only [flagDecisionProbability, if_pos h1, Bool.false_eq_true, ↓reduceIte, sub_self,
        prot_lift_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero]
    · simp only [flagDecisionProbability, if_pos h1, ↓reduceIte, prot_lift_one, Matrix.one_mul,
        htr, mul_one]
  by_cases h2 : 2*eps2 ≤ (successCount f : ℝ) / totalTime k eps1 eps2
  · have hE : E' f = 0 := by simp only [E', if_neg h1, if_pos h2]
    rw [hE]
    cases b
    · simp only [flagDecisionProbability, if_neg h1, if_pos h2, Bool.false_eq_true, ↓reduceIte,
        sub_zero, prot_lift_one, Matrix.one_mul, htr, mul_one]
    · simp only [flagDecisionProbability, if_neg h1, if_pos h2, ↓reduceIte,
        prot_lift_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero]
  by_cases h3 : retainedCount k eps1 eps2 ≤ successCount f
  · have hE : E' f = Eest f := by simp only [E', if_neg h1, if_neg h2, if_pos h3]
    rw [hE]
    have hCK := hCR.trans h3
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hmid hCK, (hEb f _ hherm).2]
      simp only [flagDecisionProbability, if_neg h1, if_neg h2, if_pos h3, Bool.not_eq_true]
    · simp only [↓reduceIte]
      rw [hmid hCK, (hEb f _ hherm).1]
      simp only [flagDecisionProbability, if_neg h1, if_neg h2, if_pos h3]
  · have hE : E' f = 1 := by simp only [E', if_neg h1, if_neg h2, if_neg h3]
    rw [hE]
    cases b
    · simp only [flagDecisionProbability, if_neg h1, if_neg h2, if_neg h3, Bool.false_eq_true,
        ↓reduceIte, sub_self, prot_lift_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re,
        mul_zero]
    · simp only [flagDecisionProbability, if_neg h1, if_neg h2, if_neg h3, ↓reduceIte,
        prot_lift_one, Matrix.one_mul, htr, mul_one]
