-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.tomography_ideal_input_56
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T17:10:01.211156+00:00
-- url     : https://prove2.me/submissions/a3befa13-790b-4579-bade-0559a8a36e59
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_b2.hex_b3.Def_QuantumLTF_Membership_Supplement_IsStateOnSpan
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Definitions.hex_e2.hex_b0.Def_QuantumLTF_Membership_Supplement_padDensity
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed

import Theorems.hex_78.hex_9e.Thm_HKOT23_pure_tomography_finite_precision
import Theorems.hex_df.hex_85.Thm_QuantumLTF_Membership_Supplement_compile_tomography_orientation
import Theorems.hex_a0.hex_81.Thm_QuantumLTF_Membership_Supplement_dirTensorPow_state

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement
open scoped ComplexOrder

theorem solution :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ K' : ℕ,
      ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ K : ℕ, C * n / ε ^ 2 ≤ K → ∀ q : ℕ, c * (n : ℝ) ^ 2 / ε ^ 2 ≤ 2 ^ q →
      ∀ s : ℕ, n ≤ 2 ^ s →
        ∃ (e : ℕ) (cq : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) (K * s + e))
          (pp : Circuit gatesRev (K * s + e)) (ℓo fo : ℕ) (ov : Fin n → (Fin ℓo ↪ Fin (K * s + e))),
          Uncontrolled cq ∧ ForwardOnly cq ∧ cq.queryCount 0 ≤ 3 ∧
          (cq.gateCount : ℝ) ≤ C' * (n / ε ^ 2) * (1 + Real.log (1 / ε)) * Real.log n ^ K' ∧
          (pp.size : ℝ) ≤ C' * (n / ε) ^ K' ∧
          ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            (dirTensorPow s K w).IsHermitian ∧ (dirTensorPow s K w).trace = 1 ∧
          ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
            (pp.unitary * cq.unitary (fun _ => U)) ∈ Matrix.unitaryGroup (Qubits (K*s+e)) ℂ ∧
            open Classical in
            probMixed (pp.unitary * cq.unitary fun _ => U) (padDensity e (dirTensorPow s K w))
              (fun z =>
                let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => readFp (ov i) fo z
                v ≠ 0 ∧ ‖‖v‖⁻¹ • v - w‖ ≤ ε) ≥ 73 / 96 := by

  obtain ⟨C,c,hC,hc,C',hC',K',h⟩ :=
    compile_tomography_orientation HKOT23.pure_tomography_finite_precision
  refine ⟨C,c,hC,hc,C',hC',K',?_⟩
  intro n hn ε hε hε' K hK q hq s hs
  obtain ⟨e,cq,pp,ℓo,fo,ov,hunc,hf,hqueries,hgate,hpost,hgood⟩ :=
    h n hn ε hε hε' K hK q hq s hs
  refine ⟨e,cq,pp,ℓo,fo,ov,hunc,hf,hqueries,hgate,hpost,?_⟩
  intro w hw
  have hstate := dirTensorPow_state (K := K) hs w hw
  exact ⟨hstate.1.isHermitian, hstate.2.1, hgood w hw⟩
