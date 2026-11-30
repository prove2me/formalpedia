-- Prove2me | solution 1 for BookProof.NsBrstDerivativeGauge.nsHamiltonian2_mapsTo_ker
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-21T12:30:41.558689+00:00
-- url     : https://prove2.me/submissions/efa2cd67-336d-40f6-ab08-966a88fd7e2e

-- Generated from ChapterNsBrstDerivativeGauge.lean — solution of BookProof.NsBrstDerivativeGauge.nsHamiltonian2_mapsTo_ker
import Mathlib
import Definitions.hex_52.hex_97.Def_ChapterNsBrstDerivativeGauge
import Theorems.hex_8e.hex_be.Thm_BookProof_NsBrstDerivativeGauge_nsDerivBrstCharge2_hamiltonian2_comm
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_16.hex_12.Def_ChapterQuantumGravityBrstCharge
import Definitions.hex_24.hex_8a.Def_ChapterNavierStokesGaugeY2
import Definitions.hex_22.hex_86.Def_ChapterNavierStokesGaugeY
open BookProof.NsBrstDerivativeGauge




open MvPolynomial BookProof.BRSTNilpotent BookProof.QuantumGravityBrstCharge
open BookProof.NavierStokesGaugeY BookProof.NavierStokesGaugeY2
open BookProof.NavierStokesGaugeY

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (nu : ℂ) {v : NSGraded} (hv : nsDerivBrstCharge2 v = 0) :
    nsDerivBrstCharge2 (nsHamiltonian2 nu v) = 0 := by

  have h := congrArg (fun L : Module.End ℂ NSGraded => L v)
    (nsDerivBrstCharge2_hamiltonian2_comm nu)
  simpa [Module.End.mul_apply, hv] using h
