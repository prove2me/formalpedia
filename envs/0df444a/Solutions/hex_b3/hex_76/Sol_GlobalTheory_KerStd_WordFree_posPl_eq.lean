-- Prove2me | solution 1 for GlobalTheory.KerStd.WordFree.posPl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:38:23.523382+00:00
-- url     : https://prove2.me/submissions/6d70eda6-8682-4e3b-92fa-f5f9578c7f60

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
import Definitions.hex_48.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WordFreeNumberLeOrbitBound
import Theorems.hex_a0.hex_de.Thm_GlobalTheory_KerStd_WordFree_partner_eq
import Theorems.hex_04.hex_84.Thm_Formalism_BasicNotions_positionPlace_conjugate_partner


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.InvariantFactorPaths.G7 (lgN)
open Formalism.MainNotions.OrbitPlaces (Pl orbMap orbLoc Ent Shape OrbOK)
open PI.OrbBoundFW
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.WordFree
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.KerStd.WordFree
theorem _root_.solution {p : ℕ} (hc : IsResidueClassZero D p) (t : HH D) (n : ℕ) :
    posPl D p (false, t) n = (false, t + n • hP D p) := by
  rw [positionPlace_conjugate_partner, partner_eq hc]
end GlobalTheory.KerStd.WordFree
