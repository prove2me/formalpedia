-- Prove2me | solution 1 for GlobalTheory.T.oppositeKernelsRationalRowMap_largeConstants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:54:34.291942+00:00
-- url     : https://prove2.me/submissions/1eef2a45-0f6a-4d14-b27b-4d726e7d322a

import Mathlib
import Definitions.hex_bf.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OppositeKernelsRationalRowMapLargeConstants
import Definitions.hex_de.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NrmOneNonneg
import Definitions.hex_a4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OppositeKernelsRationalRowMapLargeConstantsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_51.hex_0a.Thm_GlobalTheory_KerConjMean_ratRowAt_big


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.SumSize GlobalTheory.KerConjMean
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : BigC fun _ ch _ _ => RatRowAt ch := by
  first | exact @GlobalTheory.KerConjMean.ratRowAt_big | exact GlobalTheory.KerConjMean.ratRowAt_big | (intros; apply GlobalTheory.KerConjMean.ratRowAt_big <;> assumption)
end _root_.GlobalTheory.T
