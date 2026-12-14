-- Prove2me | solution 1 for GaussRepeaterNoGo.theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T07:36:45.406874+00:00
-- url     : https://prove2.me/submissions/c2ffef7d-77c2-462a-8e9e-ad3d74635ead
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_ec.hex_89.Def_GaussRepeaterNoGo_Bosonic
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity
import Definitions.hex_ae.hex_5d.Def_GaussRepeaterNoGo_RepeaterChain
import Theorems.hex_b1.hex_4d.Thm_GaussRepeaterNoGo_capacity_le_of_record_filter_simulations
import Theorems.hex_04.hex_f6.Thm_GaussRepeaterNoGo_repeater_block_record_simulation

open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

open QAlgorithms.RealRegisters (Hilbert)

namespace GaussRepeaterNoGo

theorem _root_.solution (N s : ℕ) (γ : Fin (s + 2) → ℝ) (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1)
    (K : ℕ) (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hR : IsGaussianRepeaterChain N s γ K R)
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) (hA : IsPureLoss N (∏ k, γ k) A) :
    quantumCapacity R ≤ quantumCapacity (fun _ : Fin 0 → ℝ => A) := by
  apply capacity_le_of_record_filter_simulations (E := Hilbert ℕ) R (fun _ : Fin 0 → ℝ => A)
  exact repeater_block_record_simulation N s γ hγ K R hR A hA

end GaussRepeaterNoGo
