-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Conj.logWeight_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:47:25.957287+00:00
-- url     : https://prove2.me/submissions/7f982891-4916-43b8-964a-cdcfd662abeb

import Mathlib
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_a1.hex_3b.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
import Theorems.hex_82.hex_b0.Thm_Formalism_MainNotions_DIV_Conj_plEq_conj
import Theorems.hex_76.hex_15.Thm_Formalism_DivisionValues_ValuationRepresentative_absNorm_map_ringEquiv
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.DIV.Conj
open Formalism.BasicNotions.DV NumberField IsDedekindDomain
namespace Formalism.MainNotions.DIV.Conj
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) : SizeData₂.lwP (D.what₂.places.conj w) = SizeData₂.lwP w := by
  unfold SizeData₂.lwP lw
  rw [plEq_conj, Formalism.DivisionValues.ValuationRepresentative.absNorm_map_ringEquiv]
end Formalism.MainNotions.DIV.Conj
