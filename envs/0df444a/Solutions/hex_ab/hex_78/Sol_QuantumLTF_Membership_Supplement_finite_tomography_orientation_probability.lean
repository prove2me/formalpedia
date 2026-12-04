-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.finite_tomography_orientation_probability
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T17:43:18.249449+00:00
-- url     : https://prove2.me/submissions/80a288e0-c9f3-4ff3-a7ac-8a961792aeca

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_a0.hex_b3.Def_Section5Verified_Section5OrientationAmplification
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision

import Theorems.hex_39.hex_e2.Thm_section5_raw_tomography_joint_success
import Theorems.hex_d6.hex_28.Thm_QuantumLTF_Membership_Supplement_tomography_phase_component_accuracy
import Theorems.hex_f0.hex_64.Thm_QuantumLTF_Membership_Supplement_tomography_choose_real_component
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership QuantumLTF.Membership.Supplement Matrix
set_option autoImplicit false
open Classical in
theorem solution
    {b m n q : ℕ} (P : HKOT23.PureTomography b m) (e : Fin n ↪ Qubits b)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) (u : EuclideanSpace ℂ (Qubits b))
    (hu : ‖u‖ = 1) (hreal : ∀ i, u (e i) = (w i : ℂ))
    (hn : 1 ≤ n) (hgrid : (2:ℝ)^40 * (n:ℝ)^2 ≤ (2:ℝ)^q)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (htomo : 11/12 ≤ P.success u (ε^2/1152)) :
    let T := Qubits P.seedBits × (Fin m → Qubits b) × Qubits (P.seedBits+m*b+P.workspace)
    let p : T → ℝ := fun ⟨r,x,z⟩ =>
      (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
        (∏ j, Complex.normSq (((P.basisCircuit r j).unitary *ᵥ u.ofLp) (x j))) *
        Complex.normSq (P.post.unitary z (P.input r x))
    let est : T → EuclideanSpace ℝ (Fin n) := fun t =>
      let a := (WithLp.toLp 2 fun i : Fin n => readFp (P.realWires (e i)) P.fractionalBits t.2.2 :
        EuclideanSpace ℝ (Fin n))
      let b' := (WithLp.toLp 2 fun i : Fin n => readFp (P.imagWires (e i)) P.fractionalBits t.2.2 :
        EuclideanSpace ℝ (Fin n))
      if ‖b'‖ ≤ ‖a‖ then a else b'
    (∑ t : T, ∑ z : Qubits (n*q) × Qubits (n*q) × Qubits (n*q),
      if section5_oriented_direction w (est t) z ≠ 0 ∧
          ‖NormedSpace.normalize (section5_oriented_direction w (est t) z) - w‖ ≤ ε
      then p t * section5_three_qex_weight n q z else 0) ≥ 73/96 := by
  classical
  intro T p est
  have hp (t : T) : 0 ≤ p t := by
    rcases t with ⟨r,x,z⟩
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.prod_nonneg (fun _ _ => Complex.normSq_nonneg _))) (Complex.normSq_nonneg _)
  apply section5_raw_tomography_joint_success n q hn hgrid w hw est p hp ε hε hε'
  let Good (t : T) : Prop :=
    ‖P.estimate t.2.2‖ = 1 ∧ 1-ε^2/1152 ≤ ‖inner ℂ u (P.estimate t.2.2)‖
  have hgood (t : T) (ht : Good t) :
      est t ≠ 0 ∧ ∃ flip : Bool,
        ‖(if flip then -NormedSpace.normalize (est t) else NormedSpace.normalize (est t)) - w‖ ≤ ε/6 := by
    let z := t.2.2
    let x := (WithLp.toLp 2 fun i : Fin n => readFp (P.realWires (e i)) P.fractionalBits z :
      EuclideanSpace ℝ (Fin n))
    let y := (WithLp.toLp 2 fun i : Fin n => readFp (P.imagWires (e i)) P.fractionalBits z :
      EuclideanSpace ℝ (Fin n))
    let S := ‖P.rawEstimate z‖⁻¹
    have hS : 0 < S := by
      have hh := ht.1
      change ‖P.estimate z‖ = 1 at hh
      unfold HKOT23.PureTomography.estimate at hh
      by_contra! h
      have hzero : (‖P.rawEstimate z‖ : ℝ)⁻¹ = 0 :=
        le_antisymm h (inv_nonneg.mpr (norm_nonneg _))
      simp [hzero] at hh
    have hτ : 0 ≤ ε^2/1152 := by positivity
    have hτ' : ε^2/1152 < 1 := by nlinarith
    obtain ⟨α,β,hphase,hx,hy⟩ := tomography_phase_component_accuracy e w u (P.estimate z)
      hu ht.1 hreal (ε^2/1152) hτ hτ' ht.2
    have hsqrt : Real.sqrt (2*(ε^2/1152)) = ε/24 := by
      rw [show (2*(ε^2/1152) : ℝ) = (ε/24)^2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)]
    rw [hsqrt] at hx hy
    have hxread :
        (WithLp.toLp 2 fun i : Fin n => (P.estimate z (e i)).re) = S • x := by
      ext i
      change (((S : ℂ) * ((x i : ℂ) + Complex.I * (y i : ℂ)))).re = S * x i
      simp [Complex.mul_re]
    have hyread :
        (WithLp.toLp 2 fun i : Fin n => (P.estimate z (e i)).im) = S • y := by
      ext i
      change (((S : ℂ) * ((x i : ℂ) + Complex.I * (y i : ℂ)))).im = S * y i
      simp [Complex.mul_im]
    rw [hxread] at hx
    rw [hyread] at hy
    have hr := tomography_choose_real_component w (S • x) (S • y) hw α β (ε/24) hphase
      (by positivity) (by linarith) hx hy
    have hstep : (if ‖S • y‖ ≤ ‖S • x‖ then S • x else S • y) = S • est t := by
      change (if ‖S • y‖ ≤ ‖S • x‖ then S • x else S • y) =
        S • (if ‖y‖ ≤ ‖x‖ then x else y)
      have hcomp : ‖S • y‖ ≤ ‖S • x‖ ↔ ‖y‖ ≤ ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hS]
        exact mul_le_mul_iff_right₀ hS
      by_cases h : ‖y‖ ≤ ‖x‖
      · rw [if_pos (hcomp.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hcomp.mp h')), if_neg h]
    dsimp only at hr
    rw [hstep, NormedSpace.normalize_smul_of_pos hS] at hr
    refine ⟨?_,?_⟩
    · intro hz
      exact hr.1 (by simp [hz])
    · obtain ⟨flip,hflip⟩ := hr.2
      exact ⟨flip, by linarith⟩
  have hmass : P.success u (ε^2/1152) = ∑ t : T, if Good t then p t else 0 := by
    unfold HKOT23.PureTomography.success HKOT23.PureTomography.probability
    change _ = ∑ t : Qubits P.seedBits × (Fin m → Qubits b) × Qubits (P.seedBits+m*b+P.workspace),
      if Good t then p t else 0
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : Good (r,x,z)
    · have h' := h
      change ‖P.estimate z‖ = 1 ∧ 1-ε^2/1152 ≤ ‖inner ℂ u (P.estimate z)‖ at h'
      rw [if_pos h, if_pos h']
      exact (mul_assoc _ _ _).symm
    · have h' := h
      change ¬(‖P.estimate z‖ = 1 ∧ 1-ε^2/1152 ≤ ‖inner ℂ u (P.estimate z)‖) at h'
      rw [if_neg h, if_neg h']
      simp
  calc
    (11:ℝ)/12 ≤ P.success u (ε^2/1152) := htomo
    _ = _ := hmass
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t _
      by_cases h : Good t
      · rw [if_pos h, if_pos (hgood t h)]
      · rw [if_neg h]
        split_ifs
        · exact hp t
        · exact le_rfl
