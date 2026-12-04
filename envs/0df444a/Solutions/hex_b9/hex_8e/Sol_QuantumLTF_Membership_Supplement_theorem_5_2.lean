-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.theorem_5_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T17:07:06.958441+00:00
-- url     : https://prove2.me/submissions/a81384d7-f6b5-4c12-bca9-395ba9aa664c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Theorems.hex_41.hex_af.Thm_QuantumLTF_Membership_Supplement_prepend_qex_to_circuit
import Theorems.hex_95.hex_b0.Thm_QuantumLTF_Membership_Supplement_hermite_phase_postprocessor

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧
      ∀ (n D : ℕ) (η : ℝ), 2 ≤ D → 0 < η → η < 1 / 2 → Real.log (4 * n / η) < D →
      ∀ q : ℕ,
        64 * (n : ℝ) ^ 2 * (D + 1) ≤ 2 ^ q →
        20736 * (n : ℝ) ^ 2 * (D + 1) / η ^ 2 ≤ 2 ^ q →
        165888 * (n : ℝ) / η ^ 4 ≤ 2 ^ q →
        4 / Real.pi * Real.log (12 * Real.sqrt (2 * n) / η) ≤ 2 ^ q →
        C * (D : ℝ) ^ (9 / 4 : ℝ) * (4 * n / η) ^ (13 / 4 : ℝ) ≤ 2 ^ q →
        ∃ (a : ℕ) (c : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) (n * q + 1 + a))
          (F0 : EuclideanSpace ℂ (Qubits (n * q + a))),
          Uncontrolled c ∧ ForwardOnly c ∧ c.queryCount 0 = 1 ∧
          (c.gateCount : ℝ) ≤ C' * n * Real.log (2 ^ q) ^ 3 * Real.log (4 * n / η) ∧
          ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
          ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
            ∃ Fw : EuclideanSpace ℂ (Qubits (n * q + a)), ‖Fw‖ = 1 ∧
              (∀ (r : Qubits (n * q)) (y : Bool) (s : Qubits a),
                act (c.unitary fun _ => U) (zeroKet (n * q + 1 + a))
                    (Fin.append (Fin.snoc (α := fun _ => Bool) r y) s) =
                  (1 / Real.sqrt 2 : ℂ) *
                    (if y then Fw (Fin.append r s) else F0 (Fin.append r s))) ∧
              projDist n q a D w Fw ≤ η := by

  obtain ⟨C, hC, C', hC', hs⟩ := hermite_phase_postprocessor
  refine ⟨C,hC,C',hC',?_⟩
  intro n D η hD hη hη' hlog q h1 h2 h3 h4 h5
  obtain ⟨a,V,F0,hbound,hpost⟩ := hs n D η hD hη hη' hlog q h1 h2 h3 h4 h5
  obtain ⟨c,hc,hf,hq,hsize,hrun⟩ := prepend_qex_to_circuit n q a V
  refine ⟨a,c,F0,hc,hf,hq,?_ ,?_⟩
  · simpa only [hsize] using hbound
  · intro w hw U hU
    rw [hrun w U hU]
    exact hpost w hw
