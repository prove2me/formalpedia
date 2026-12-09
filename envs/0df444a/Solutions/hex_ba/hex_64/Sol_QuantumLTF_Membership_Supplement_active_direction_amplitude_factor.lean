-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.active_direction_amplitude_factor
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:32:33.910866+00:00
-- url     : https://prove2.me/submissions/ae3b719c-5b1f-4b8e-925b-de0e6f24c3bc

import Mathlib
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Theorems.hex_8e.hex_26.Thm_QuantumLTF_Membership_Supplement_dirAmp_clean_high_bits
import Theorems.hex_fa.hex_8d.Thm_QuantumLTF_Membership_Supplement_dirTensorPow_marginal_first

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement

theorem solution {n : ℕ} (a b m k : ℕ) (hn : n ≤ 2^b)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) :
    let u : EuclideanSpace ℂ (Qubits b) := WithLp.toLp 2 (dirAmp b w)
    let inactive (z : Fin k → Qubits (a+b)) := ∏ j, dirAmp (a+b) w (z j)
    ‖u‖ = 1 ∧ (∑ z, Complex.normSq (inactive z)) = 1 ∧
    ∀ (high : Fin m → Qubits a) (low : Fin m → Qubits b) (z : Fin k → Qubits (a+b)),
      (∏ j, dirAmp (a+b) w (Fin.append (fun j : Fin m => Fin.append (high j) (low j)) z j)) =
        if ∀ j, high j = (fun _ => false) then (∏ j, u (low j))*inactive z else 0 := by
  intro u inactive
  have H (s t : ℕ) (h : n ≤ 2^s) :
      ∑ z : Fin t → Qubits s, Complex.normSq (∏ j, dirAmp s w (z j)) = 1 := by
    let x : Fin 0 → Qubits s := fun i => Fin.elim0 i
    have Hm := dirTensorPow_marginal_first s 0 t h w hw x x
    have amp_real (z : Qubits s) : star (dirAmp s w z) = dirAmp s w z := by
      unfold dirAmp
      rw [star_sum]
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp
    have E (z : Fin t → Qubits s) :
        dirTensorPow s (0+t) w (flatReg (0+t) s (Fin.append x z)) (flatReg (0+t) s (Fin.append x z)) =
          (Complex.normSq (∏ j, dirAmp s w (z j)) : ℂ) := by
      have Hs (i : Fin (0+t)) : splitReg (0+t) s
          (flatReg (0+t) s (Fin.append x z)) i = Fin.append x z i := by
        funext q; simp [splitReg,flatReg]
      simp only [dirTensorPow,Matrix.of_apply,Hs,Complex.normSq_eq_conj_mul_self,← Complex.star_def,
        star_prod,← Finset.prod_mul_distrib,amp_real]
      refine Fintype.prod_equiv (finCongr (Nat.zero_add t)) _ _ ?_
      intro i
      obtain ⟨j,rfl⟩ := (finCongr (Nat.zero_add t)).symm.surjective i
      have E : (finCongr (Nat.zero_add t)).symm j = Fin.natAdd 0 j := by
        apply Fin.ext
        simp
      rw [E,Fin.append_right]
      simp only [← E,Equiv.apply_symm_apply]
    have aux (z : Fin t → Qubits s) :
        dirTensorPow s (0+t) w (flatReg (0+t) s (Fin.append x z)) (flatReg (0+t) s (Fin.append x z)) =
          (Complex.normSq (∏ j, dirAmp s w (z j)) : ℂ) := E z
    simp_rw [aux] at Hm
    rw [← Complex.ofReal_sum] at Hm
    apply Complex.ofReal_injective
    simpa [dirTensorPow] using Hm
  have hnab : n ≤ 2^(a+b) := by
    refine hn.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨?_,H (a+b) k hnab,?_⟩
  · have E := H b 1 hn
    have hsum : ∑ x : Qubits b, Complex.normSq (dirAmp b w x) = 1 := by
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Qubits b))]
      simpa [Equiv.funUnique] using E
    have hs : ‖u‖^2 = 1 := by
      simpa [PiLp.norm_sq_eq_of_L2,Complex.sq_norm,u] using hsum
    nlinarith [norm_nonneg u]
  · classical
    intro high low z
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    change (∏ j, dirAmp (a+b) w (Fin.append (high j) (low j)))*inactive z = _
    by_cases h : ∀ j, high j = fun _ => false
    · simp [h,dirAmp_clean_high_bits a b hn,u]
    · push_neg at h
      obtain ⟨j,hj⟩ := h
      have E : (∏ j, dirAmp (a+b) w (Fin.append (high j) (low j))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp [dirAmp_clean_high_bits a b hn,hj]
      rw [E,zero_mul,if_neg]
      exact fun H => hj (H j)
