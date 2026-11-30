-- Prove2me | solution 1 for AnalyticReference.An.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:15:17.0393+00:00
-- url     : https://prove2.me/submissions/81503fdc-c0ea-4156-9a66-68c2af321538

import Mathlib
import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open Matrix
open scoped ComplexOrder MatrixOrder
variable {r k : ℕ}
namespace AnalyticReference.An
theorem _root_.solution {X : Matrix (Fin r) (Fin r) ℂ} (hX : X.PosSemidef) :
    ∃ S : Matrix (Fin r) (Fin r) ℂ, X = Sᴴ * S := by
  have h0 : 0 ≤ X := hX.nonneg
  refine ⟨CFC.sqrt X, ?_⟩
  have h1 : (CFC.sqrt X).PosSemidef := (CFC.sqrt_nonneg X).posSemidef
  rw [h1.1.eq, CFC.sqrt_mul_sqrt_self X h0]
end AnalyticReference.An
