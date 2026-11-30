-- Prove2me | solution 1 for GlobalTheory.CycRoots.ev_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:39:00.336509+00:00
-- url     : https://prove2.me/submissions/b7aacf1e-b026-4206-9f95-c2671e74f6ae

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_11.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgEquivXAddC
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCosetRepresentativesOfFiniteSubgroupPadicIStatement
import Definitions.hex_27.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoprimeVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.CycFr IsLocalRing
open GlobalTheory GlobalTheory.CycRoots
namespace GlobalTheory.CycRoots
theorem _root_.solution {O : Type} [CommRing O] (φ : O⟦X⟧ →ₐ[O] O) (c : O) : φ (C c) = c := φ.commutes c
end GlobalTheory.CycRoots
