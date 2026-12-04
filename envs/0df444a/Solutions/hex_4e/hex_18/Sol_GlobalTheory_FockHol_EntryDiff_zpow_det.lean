-- Prove2me | solution 1 for GlobalTheory.FockHol.EntryDiff.zpow_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:41:32.415781+00:00
-- url     : https://prove2.me/submissions/4341f8cd-bfb6-4134-9eb0-934dae7bf11a

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjointStatement
import Definitions.hex_d6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockActionsIsHolomorphicProductKRepFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockHol
open Matrix
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E} {n : ℕ}
namespace GlobalTheory.FockHol
namespace EntryDiff
theorem _root_.solution {M : E → Matrix (Fin n) (Fin n) ℂ} (h : EntryDiff M z) (hd : (M z).det ≠ 0) (x : ℤ) :
    DifferentiableAt ℂ (fun w => (M w).det ^ x) z :=
  h.det.zpow (Or.inl hd)
end EntryDiff
end GlobalTheory.FockHol
