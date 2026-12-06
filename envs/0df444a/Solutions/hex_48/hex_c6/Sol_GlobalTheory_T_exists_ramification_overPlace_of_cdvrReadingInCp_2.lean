-- Prove2me | solution 2 for GlobalTheory.T.exists_ramification_overPlace_of_cdvrReadingInCp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:59:08.385541+00:00
-- url     : https://prove2.me/submissions/6ba25c0b-3de8-468c-8570-5911502643d3

import Mathlib
import Definitions.hex_e4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRamificationOverPlaceOfCdvrReadingInCp
import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRamificationOverPlaceOfCdvrReadingInCpStatement
import Theorems.hex_6c.hex_60.Thm_GlobalTheory_ReadingOver_overLa_placeAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ_[p]) (T : CDVR) (io : F →+* T.Fr) (k : T.Fr →+* ℂ_[p]), IsReading φ T io k → ∃ e : ℕ, OverLa (placeAt φ) T.V io e := by
  first | exact @GlobalTheory.ReadingOver.overLa_placeAt | exact GlobalTheory.ReadingOver.overLa_placeAt | (intros; apply GlobalTheory.ReadingOver.overLa_placeAt <;> assumption)
end _root_.GlobalTheory.T
