-- Prove2me | solution 1 for GlobalTheory.BSP.constantCoeff_natCast_untilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:50:38.113313+00:00
-- url     : https://prove2.me/submissions/56f4669a-dd51-42fb-872a-de76c1e46204

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_03.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEisensteinImageTeichmullerPowStatement
import Definitions.hex_b0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedSpanIsPrimeAndNotMemStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_82.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInjectiveMapIntegersClToWittQuotient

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
open GlobalTheory GlobalTheory.BSP
namespace GlobalTheory.BSP
theorem _root_.solution (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [CharP O l] :
    WittVector.constantCoeff ((l : ℕ) : WittVector l O) = 0 := by
  rw [map_natCast, CharP.cast_eq_zero]
end GlobalTheory.BSP
