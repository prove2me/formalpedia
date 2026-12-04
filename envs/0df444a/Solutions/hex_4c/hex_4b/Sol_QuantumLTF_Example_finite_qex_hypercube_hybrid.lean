-- Prove2me | solution 1 for QuantumLTF.Example.finite_qex_hypercube_hybrid
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T10:36:09.122962+00:00
-- url     : https://prove2.me/submissions/3caace94-78c9-4c3f-b15b-bb72216cf98b

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_2a.hex_83.Def_QuantumLTF_Example_LowerModel
import Theorems.hex_81.hex_c0.Thm_QuantumLTF_Example_single_oracle_event_hybrid

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership ProbabilityTheory MeasureTheory
open Classical
namespace QuantumLTF.Example

private theorem disagreement_triangle {n : ℕ} (f g h : EuclideanSpace ℝ (Fin n) → ℤ) :
    disagree f g ≤ disagree h f + disagree h g := by
  unfold disagree
  have hsub : {x | f x ≠ g x} ⊆ {x | h x ≠ f x} ∪ {x | h x ≠ g x} := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hx (hnot.1.symm.trans hnot.2)
  have h1 : stdGaussian (EuclideanSpace ℝ (Fin n)) {x | f x ≠ g x} ≤
      stdGaussian (EuclideanSpace ℝ (Fin n)) {x | h x ≠ f x} +
      stdGaussian (EuclideanSpace ℝ (Fin n)) {x | h x ≠ g x} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
  rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2

/-- Convert per-instance success to a bound on expected Hamming loss. -/
theorem finite_decoded_hamming_loss {X : Type*} [Fintype X] {m n : ℕ} (ε : ℝ)
    (w : SignString m → EuclideanSpace ℝ (Fin n))
    (decode : X → EuclideanSpace ℝ (Fin n) → ℤ)
    (hsep : ∀ z z', disagree (ltf (w z) 0) (ltf (w z') 0) ≤ 2*ε →
      (hamming z z' : ℝ) ≤ (m : ℝ)/16) :
    ∃ estimate : X → SignString m,
      ∀ z (p : X → ℝ), (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
        (∑ x ∈ Finset.univ.filter (fun x => disagree (decode x) (ltf (w z) 0) ≤ ε), p x) ≥ 2/3 →
        ∑ x, p x * (hamming z (estimate x) : ℝ) ≤ 3*(m : ℝ)/8 := by
  classical
  have optimum (x : X) : ∃ z₀ : SignString m, ∀ z : SignString m,
      disagree (decode x) (ltf (w z₀) 0) ≤ disagree (decode x) (ltf (w z) 0) := by
    obtain ⟨z₀, _, hz₀⟩ := Finset.exists_min_image (Finset.univ : Finset (SignString m))
      (fun z => disagree (decode x) (ltf (w z) 0)) Finset.univ_nonempty
    exact ⟨z₀, fun z => hz₀ z (Finset.mem_univ _)⟩
  let est (x : X) := (optimum x).choose
  refine ⟨est, ?_⟩
  intro z p hpos hmass hsucc
  let good (x : X) := disagree (decode x) (ltf (w z) 0) ≤ ε
  change ∑ x ∈ Finset.univ.filter good, p x ≥ 2/3 at hsucc
  have point (x : X) : (hamming z (est x) : ℝ) ≤
      (m : ℝ) - (15*(m : ℝ)/16) * (if good x then 1 else 0) := by
    by_cases h : good x
    · have hmin := (optimum x).choose_spec z
      have htri := disagreement_triangle (ltf (w z) 0) (ltf (w (est x)) 0) (decode x)
      have hc : disagree (ltf (w z) 0) (ltf (w (est x)) 0) ≤ 2*ε := by
        change disagree (decode x) (ltf (w z) 0) ≤ ε at h
        change disagree (decode x) (ltf (w (est x)) 0) ≤ _ at hmin
        linarith
      have hh := hsep z (est x) hc
      simp only [if_pos h, mul_one]
      linarith
    · simp only [if_neg h, mul_zero, sub_zero]
      exact_mod_cast (show hamming z (est x) ≤ m by
        unfold hamming
        simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin m))) (fun i => z i ≠ est x i))
  have hs : ∑ x, (if good x then p x else 0) ≥ (2/3 : ℝ) := by
    rw [← Finset.sum_filter]
    exact hsucc
  have ht := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 15*(m : ℝ)/16)
  calc
    _ ≤ ∑ x, p x * ((m : ℝ) - (15*(m : ℝ)/16) * (if good x then 1 else 0)) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (point x) (hpos x))
    _ = (m : ℝ) - (15*(m : ℝ)/16) * ∑ x, (if good x then p x else 0) := by
      have hterm (x : X) :
          p x * ((m : ℝ) - (15*(m : ℝ)/16) * (if good x then 1 else 0)) =
            p x * (m : ℝ) - (15*(m : ℝ)/16) * (if good x then p x else 0) := by
        by_cases hx : good x <;> simp [hx] <;> ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hmass, one_mul]
    _ ≤ _ := by linarith only [ht]

end QuantumLTF.Example

theorem solution (n : ℕ) (hn : 2 ≤ n)
    (ε : ℝ) (q m : ℕ)
    (w : SignString (n-1) → EuclideanSpace ℝ (Fin n))
    (U : SignString (n-1) → Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ)
    (hU : ∀ z, U z ∈ Matrix.unitaryGroup (Qubits (n*q+1)) ℂ)
    (c : OracleCircuit gates12 (fun _ : Fin 1 => n*q+1) m)
    (decode : Qubits m → (EuclideanSpace ℝ (Fin n) → ℤ))
    (hsep : ∀ z z', disagree (ltf (w z) 0) (ltf (w z') 0) ≤ 2*ε →
      (hamming z z' : ℝ) ≤ ((n-1 : ℕ) : ℝ)/16)
    (hsucc : ∀ z, probEvent (act (c.unitary fun _ => U z) (zeroKet m))
      (fun x => disagree (decode x) (ltf (w z) 0) ≤ ε) ≥ 2/3) :
    (1/4 : ℝ) ≤ (c.queryCount 0 : ℝ) *
      ((∑ z : SignString (n-1), ∑ i : Fin (n-1),
          specNorm (U z - U (Function.update z i (!(z i))))) /
        ((Fintype.card (SignString (n-1)) : ℝ) * ((n-1 : ℕ) : ℝ))) := by
  let d := n-1
  let N : ℝ := Fintype.card (SignString d)
  let T : ℝ := c.queryCount 0
  let ψ (z : SignString d) := act (c.unitary fun _ => U z) (zeroKet m)
  let p (z : SignString d) (x : Qubits m) := prob (ψ z) x
  let flip (i : Fin d) (z : SignString d) := Function.update z i (!(z i))
  let δ (z : SignString d) (i : Fin d) := specNorm (U z - U (flip i z))
  change (1/4 : ℝ) ≤ T * ((∑ z, ∑ i, δ z i) / (N * d))
  have mass (z : SignString d) : ∑ x, p z x = 1 :=
    (single_oracle_event_hybrid c (U z) (U z) (hU z) (hU z)).1
  obtain ⟨est, hest⟩ := finite_decoded_hamming_loss ε w decode hsep
  have risk (z : SignString d) : (∑ x, p z x * (hamming z (est x) : ℝ)) ≤ 3*(d : ℝ)/8 :=
    hest z (p z) (fun x => sq_nonneg _) (mass z) (hsucc z)
  let bad (i : Fin d) (z : SignString d) (x : Qubits m) : Prop := est x i ≠ z i
  let err (i : Fin d) (z : SignString d) := probEvent (ψ z) (bad i z)
  let corr (i : Fin d) (z : SignString d) := probEvent (ψ z) (fun x => est x i = z i)
  have both (i : Fin d) (z : SignString d) : err i z + corr i z = 1 := by
    change (∑ x ∈ Finset.univ.filter (bad i z), p z x) +
      (∑ x ∈ Finset.univ.filter (fun x => est x i = z i), p z x) = 1
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← mass z]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : est x i = z i <;> simp [bad, h]
  have hflip (i : Fin d) (z : SignString d) : flip i z i = !(z i) := by simp [flip]
  have flip_invol (i : Fin d) : Function.Involutive (flip i) := by
    intro z
    funext j
    by_cases h : j = i
    · subst j
      simp [flip]
    · simp [flip, Function.update_of_ne h]
  let e (i : Fin d) : SignString d ≃ SignString d := ⟨flip i, flip i, flip_invol i, flip_invol i⟩
  have edge (i : Fin d) (z : SignString d) :
      1 - T * δ z i ≤ err i z + err i (flip i z) := by
    have hz (x : Qubits m) : bad i (flip i z) x ↔ est x i = z i := by
      change est x i ≠ flip i z i ↔ _
      rw [hflip]
      cases est x i <;> cases z i <;> decide
    have he : err i (flip i z) = probEvent (ψ (flip i z)) (fun x => est x i = z i) := by
      unfold err probEvent
      simp only [hz]
    have h := (single_oracle_event_hybrid c (U z) (U (flip i z)) (hU z) (hU (flip i z))).2
      (fun x => est x i = z i)
    have h' : |corr i z - probEvent (ψ (flip i z)) (fun x => est x i = z i)| ≤ T * δ z i := by
      dsimp only [corr, ψ, T, δ]
      convert h using 4 <;> try rfl <;> apply Subsingleton.elim
    rw [← he] at h'
    have hl := (le_abs_self (corr i z - err i (flip i z))).trans h'
    linarith only [hl, both i z]
  have coord (i : Fin d) : N - T * (∑ z, δ z i) ≤ 2 * ∑ z, err i z := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (SignString d))) (fun z _ => edge i z)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have he : (∑ z, err i (flip i z)) = ∑ z, err i z := (e i).sum_comp (err i)
    rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    change N - T * (∑ z, δ z i) ≤ _ at h
    linarith only [h]
  have eqrisk (z : SignString d) :
      (∑ i, err i z) = ∑ x, p z x * (hamming z (est x) : ℝ) := by
    have hterm (x : Qubits m) :
        p z x * (hamming z (est x) : ℝ) = ∑ i, if bad i z x then p z x else 0 := by
      have hh : (hamming z (est x) : ℝ) = ∑ i : Fin d, if bad i z x then (1:ℝ) else 0 := by
        unfold hamming
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : est x i = z i <;> simp [bad, h, eq_comm]
      rw [hh, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : bad i z x <;> simp [h]
    have herr (i : Fin d) : err i z = ∑ x, if bad i z x then p z x else 0 := by
      unfold err probEvent
      rw [Finset.sum_filter]
    simp_rw [hterm, herr]
    exact Finset.sum_comm
  have hall := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun i _ => coord i)
  have hL : (∑ i : Fin d, (N - T * (∑ z : SignString d, δ z i))) =
      (d : ℝ)*N - T * (∑ z : SignString d, ∑ i : Fin d, δ z i) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 2
    exact Finset.sum_comm
  have hR : (∑ i : Fin d, (2 * (∑ z : SignString d, err i z))) =
      2 * ∑ z : SignString d, ∑ x, p z x * (hamming z (est x) : ℝ) := by
    rw [← Finset.mul_sum]
    congr 1
    calc
      _ = ∑ z : SignString d, ∑ i : Fin d, err i z := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun z _ => eqrisk z)
  rw [hL, hR] at hall
  have upper := Finset.sum_le_sum (s := (Finset.univ : Finset (SignString d))) (fun z _ => risk z)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at upper
  change _ ≤ N * (3*(d : ℝ)/8) at upper
  have htotal := hall.trans (mul_le_mul_of_nonneg_left upper (by norm_num : (0 : ℝ) ≤ 2))
  have hd : (0 : ℝ) < d := by
    exact_mod_cast (show 0 < d by dsimp [d]; omega)
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card (SignString d) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (SignString d))
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (mul_pos hN hd)).2
  nlinarith only [htotal]
