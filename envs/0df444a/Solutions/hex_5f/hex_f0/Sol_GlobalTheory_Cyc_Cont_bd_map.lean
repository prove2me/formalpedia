-- Prove2me | solution 1 for GlobalTheory.Cyc.Cont.bd_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:05:21.768433+00:00
-- url     : https://prove2.me/submissions/abbc310d-e777-417f-88ec-9f9dc806cc9e

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Cont
variable {K : Type} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]
namespace GlobalTheory.Cyc.Cont
theorem _root_.solution {O : Type} [CommRing O] (f : O →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) {r : ℝ} (hr : 0 < r)
    (h1 : r ≤ 1) (a : O⟦X⟧) : Bd r 1 (PowerSeries.map f a) := fun k => by
  rw [coeff_map]
  exact mul_le_one₀ (hf _) (by positivity) (pow_le_one₀ hr.le h1)
end GlobalTheory.Cyc.Cont
