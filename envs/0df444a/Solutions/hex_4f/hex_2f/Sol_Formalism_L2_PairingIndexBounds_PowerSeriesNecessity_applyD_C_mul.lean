-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.applyD_C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:56:43.34031+00:00
-- url     : https://prove2.me/submissions/820e15c9-7bab-410e-b4fe-062ee288b430

import Definitions.hex_b9.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_RepRed
import Definitions.hex_6c.hex_89.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_AdmRed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
theorem _root_.solution {σ τ Kc : Type} [Field Kc] (P : MvPolynomial σ (MvPolynomial τ ℤ)) (c : Kc)
    (f : MvPowerSeries σ Kc) : applyD P (MvPowerSeries.C c * f) = c • applyD P f := by
  rw [applyD, applyD, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MvPowerSeries.coeff_C_mul, smul_smul]
  congr 1
  ring
end Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
