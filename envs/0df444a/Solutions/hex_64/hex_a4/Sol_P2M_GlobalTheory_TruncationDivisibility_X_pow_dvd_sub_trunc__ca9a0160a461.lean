-- Prove2me | solution 1 for P2M_GlobalTheory_TruncationDivisibility_X_pow_dvd_sub_trunc__ca9a0160a461
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:25:23.992812+00:00
-- url     : https://prove2.me/submissions/dc81663d-532f-4b71-8e81-371e28a5335b

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_60.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeltaRingHomOfDenseDeltaCommuteLocusStatement
import Definitions.hex_66.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemDeltaCommuteLocusSubringOfIsHausdorffStatement
import Definitions.hex_08.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeltaRingHomPowerSeriesOfRankOneImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.TruncationDivisibility
namespace GlobalTheory.TruncationDivisibility
theorem _root_.solution {R : Type} [CommRing R] (x : R⟦X⟧) (n : ℕ) :
    (X : R⟦X⟧) ^ n ∣ x - (trunc n x : R⟦X⟧) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, Polynomial.coeff_coe, coeff_trunc, if_pos hm, sub_self]
end GlobalTheory.TruncationDivisibility
