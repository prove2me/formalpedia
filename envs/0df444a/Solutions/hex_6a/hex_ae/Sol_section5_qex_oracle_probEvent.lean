-- Prove2me | solution 1 for section5_qex_oracle_probEvent
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T19:59:18.939538+00:00
-- url     : https://prove2.me/submissions/66f29734-af07-486b-bd72-78441bf17361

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
import Theorems.hex_60.hex_9e.Thm_section5_qex_weighted_measurement
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership

/-! Exact Born probabilities of the published finite QEX state. The label bit
is deterministic given the spatial outcome, with the source's negative-label
convention; the spatial marginal is exactly the finite Gaussian distribution. -/





theorem section5_qex_probEvent {n q : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (P : Qubits (n*q+1) → Prop) [DecidablePred P] :
    probEvent (qexKet (q:=q) w) P=
      ∑ x : Qubits (n*q), if P (Fin.snoc x (decide (ltf w 0 (gridPoint x)= -1))) then
        section5_qex_distribution n q x else 0 := by
  have hh := section5_qex_weighted_measurement w (fun z => if P z then 1 else 0)
  simpa only [probEvent,Finset.sum_filter,mul_ite,mul_one,mul_zero,ite_mul,one_mul,zero_mul]
    using hh



end
set_option autoImplicit false
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership
theorem solution {n q : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (U : Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ) (hU : IsQEX (q:=q) w U)
    (P : Qubits (n*q+1) → Prop) [DecidablePred P] :
    probEvent (act U (zeroKet (n*q+1))) P=
      ∑ x : Qubits (n*q), if P (Fin.snoc x (decide (ltf w 0 (gridPoint x)= -1))) then
        section5_qex_distribution n q x else 0 := by
  have hstate : act U (zeroKet (n*q+1))=qexKet (q:=q) w :=
    congrArg (WithLp.toLp 2) hU.2
  rw [hstate]
  exact section5_qex_probEvent w P
