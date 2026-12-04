-- Prove2me | solution 1 for GlobalTheory.Cyc.Cont.norm_sum_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:03:46.030251+00:00
-- url     : https://prove2.me/submissions/91d131a4-9bf0-4f67-bb2f-e9c3bea9c83b

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc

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
namespace GlobalTheory.Cyc.Cont
theorem _root_.solution {ι : Type} (s : Finset ι) (f : ι → K) {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c)
    (h : ∀ i ∈ s, ‖f i‖ * x ≤ c) : ‖∑ i ∈ s, f i‖ * x ≤ c := by
  rw [← le_div_iff₀ hx]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    fun i hi => (le_div_iff₀ hx).2 (h i hi)
end GlobalTheory.Cyc.Cont
