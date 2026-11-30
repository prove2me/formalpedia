-- Prove2me | solution 1 for GlobalTheory.WordJumpsCompare.inert_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:55:17.035196+00:00
-- url     : https://prove2.me/submissions/1ced0161-58be-47ce-b412-a4c4944da25d

import Mathlib
import Definitions.hex_9a.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_UnramifiedLatticeEmbeddings
import Definitions.hex_31.hex_4c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_CrystallineWindowLifts
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataDeRhamAdmissible
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiCrysOfConstituent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WordJumpsCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.HTW GlobalTheory.IndefiniteRowSideFullHecke
variable (D : D7)
namespace GlobalTheory.WordJumpsCompare
theorem _root_.solution (l : ℕ) : CrystallineWindowLifts.InertInK D l ↔ UnramifiedCrystallineInputs.InertInK D.host l := Iff.rfl
end GlobalTheory.WordJumpsCompare
