-- Prove2me | solution 1 for GlobalTheory.BK.AhatEq.pow_dvd_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:00:57.168204+00:00
-- url     : https://prove2.me/submissions/0ada4f06-b494-4c6e-a64b-b8ed35f7c58e

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_15.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTaylor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.AhatEq
variable {K : Type} [Field K] (P : Polynomial K)
variable {P}
namespace GlobalTheory.BK.AhatEq
theorem _root_.solution {R : Type} [CommRing R] {m : ℕ} {x : R⟦X⟧} (h : X ^ (m + 1) ∣ x) :
    X ^ m ∣ PowerSeries.derivative R x := by
  rw [X_pow_dvd_iff] at h ⊢
  intro n hn
  rw [coeff_derivative, h _ (by omega), zero_mul]
end GlobalTheory.BK.AhatEq
