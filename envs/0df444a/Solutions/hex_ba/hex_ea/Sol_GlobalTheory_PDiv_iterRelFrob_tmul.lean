-- Prove2me | solution 1 for GlobalTheory.PDiv.iterRelFrob_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:56:39.890958+00:00
-- url     : https://prove2.me/submissions/53e608ae-bf00-47da-a416-03d1015f33b4

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_f1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeFrobeniusKernelMulSpanPrimePowers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open Coalgebra Bialgebra
open GlobalTheory GlobalTheory.PDiv
variable (p : ℕ) [hp : Fact p.Prime] (K H : Type) [Field K] [CharP K p] [CommRing H]
  [HopfAlgebra K H] (r : ℕ)
namespace GlobalTheory.PDiv
theorem _root_.solution (c : K) (a : H) : iterRelFrob p K H r (c ⊗ₜ a) = c • a ^ p ^ r :=
  SemiBialgHom.liftBC_tmul _ c a
end GlobalTheory.PDiv
