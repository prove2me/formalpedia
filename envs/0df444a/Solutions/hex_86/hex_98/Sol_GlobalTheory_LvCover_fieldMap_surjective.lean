-- Prove2me | solution 1 for GlobalTheory.LvCover.fieldMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:10:35.383487+00:00
-- url     : https://prove2.me/submissions/7e1b8502-3977-4657-a072-d12547b1dfdd

import Mathlib
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalCoeffF
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_78.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapLevelDivides
import Theorems.hex_55.hex_ce.Thm_GlobalTheory_LvCover_fieldMap_isPullback
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_63.hex_cf.Thm_GlobalTheory_LevelQuotRep_finite_etale_onto_spMap
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LvCover
namespace GlobalTheory.LvCover
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Level H} (Xo : Moduli D l) {c c' : Coeff l} (h : c.F ≤ c'.F) : Surjective (fieldMap Xo h) := by
  haveI := c'.fin
  haveI : Surjective (spMap (IntermediateField.inclusion h).toRingHom) :=
    (GlobalTheory.LevelQuotRep.finite_etale_onto_spMap (IntermediateField.inclusion h).toRingHom).2.2
  exact MorphismProperty.of_isPullback (P := @Surjective) (fieldMap_isPullback Xo h).flip inferInstance
end GlobalTheory.LvCover
