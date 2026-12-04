-- Prove2me | solution 1 for QuantumLTF.Example.theorem_5_12
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T09:52:39.524479+00:00
-- url     : https://prove2.me/submissions/a7aabc44-77bc-4d2c-9c7b-a53368e4c636
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Theorems.hex_45.hex_6f.Thm_QuantumLTF_Example_rotated_qex_hypercube
import Theorems.hex_4c.hex_4b.Thm_QuantumLTF_Example_finite_qex_hypercube_hybrid

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example Classical

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (8 * Real.pi) →
      ∀ q m (c : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) m)
        (decode : Qubits m → (EuclideanSpace ℝ (Fin n) → ℤ)),
        (∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 → ∀ U, IsQEX w U →
          probEvent (act (c.unitary fun _ => U) (zeroKet m))
            (fun z => disagree (decode z) (ltf w 0) ≤ ε) ≥ 2 / 3) →
        C * n ^ (1 / 4 : ℝ) / Real.sqrt ε ≤ c.queryCount 0 := by
  refine ⟨1/128, by norm_num, ?_⟩
  intro n hn ε hε hεmax q m c decode hsucc
  obtain ⟨w, U, hstates, hsep, hdist⟩ := rotated_qex_hypercube n hn ε hε hεmax q
  have havg := finite_qex_hypercube_hybrid n hn ε q m w U (fun z => (hstates z).2.1)
    c decode hsep (fun z => hsucc (w z) (hstates z).1 (U z) (hstates z).2)
  have hquerynonneg : (0 : ℝ) ≤ c.queryCount 0 := by positivity
  have hin := havg.trans (mul_le_mul_of_nonneg_left hdist hquerynonneg)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnpow : 0 < (n : ℝ) ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hnpos _
  rw [← mul_div_assoc] at hin
  have hmul := (le_div_iff₀ hnpow).mp hin
  apply (div_le_iff₀ (Real.sqrt_pos.2 hε)).2
  nlinarith only [hmul]
