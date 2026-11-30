-- Prove2me | solution 1 for section5_qex_weighted_measurement
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T19:56:52.546867+00:00
-- url     : https://prove2.me/submissions/2bfc5fe9-9c62-41aa-a02f-ea2454a62506

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_a0.hex_b3.Def_Section5Verified_Section5OrientationAmplification
import Mathlib
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership

/-! Three finite-QEX votes amplify orientation success, for either sign. -/



theorem section5_qex_distribution_nonneg (n q : ℕ) (z : Qubits (n*q)) :
    0 ≤ section5_qex_distribution n q z := by
  exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg (fun x _ => (Real.exp_pos _).le))









end
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership

/-! Exact Born probabilities of the published finite QEX state. The label bit
is deterministic given the spatial outcome, with the source's negative-label
convention; the spatial marginal is exactly the finite Gaussian distribution. -/

theorem section5_qex_probability_snoc {n q : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (x : Qubits (n*q)) (b : Bool) :
    prob (qexKet (q:=q) w) (Fin.snoc x b)=
      if b=decide (ltf w 0 (gridPoint x)= -1) then section5_qex_distribution n q x else 0 := by
  classical
  simp only [prob,ket,EuclideanSpace.inner_single_left,map_one,one_mul,qexKet,
    Fin.snoc_castSucc,Fin.snoc_last]
  split_ifs with h
  · change ‖(Real.sqrt (section5_qex_distribution n q x):ℂ)‖^2=section5_qex_distribution n q x
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      Real.sq_sqrt (section5_qex_distribution_nonneg n q x)
  · simp







end
set_option autoImplicit false
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership
theorem solution {n q : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (G : Qubits (n*q+1) → ℝ) :
    (∑ z : Qubits (n*q+1), prob (qexKet (q:=q) w) z*G z)=
      ∑ x : Qubits (n*q), section5_qex_distribution n q x*
        G (Fin.snoc x (decide (ltf w 0 (gridPoint x)= -1))) := by
  classical
  have hsnoc (b : Bool) (x : Qubits (n*q)) :
      (Fin.snocEquiv (fun _ : Fin (n*q+1) => Bool)) (b,x)=Fin.snoc x b := rfl
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n*q+1) => Bool))]
  simp only [Fintype.sum_prod_type,hsnoc,section5_qex_probability_snoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  cases h : decide (ltf w 0 (gridPoint x)= -1) <;> simp [h]
