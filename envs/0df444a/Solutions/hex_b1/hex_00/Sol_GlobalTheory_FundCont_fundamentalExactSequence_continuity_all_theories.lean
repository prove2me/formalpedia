-- Prove2me | solution 1 for GlobalTheory.FundCont.fundamentalExactSequence_continuity_all_theories
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:01:13.01133+00:00
-- url     : https://prove2.me/submissions/5f2f5fdc-8862-46a5-9dfa-91d792464921

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedAndEventuallySubMemLat
import Definitions.hex_7c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemDeRhamFiltrationOfForallAinfLattice
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_00.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalExactSequenceContinuityAllTheories
import Theorems.hex_53.hex_33.Thm_GlobalTheory_FundCont_contCore_of_tied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage Filter Topology
open GlobalTheory GlobalTheory.FundCont
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.FundCont
theorem _root_.solution : ∀ D : D7, Formalism.MainNotions.LocalSituation.adm6 D := fun D l _ K =>
  contCore_of_tied (D.locA l) (D.locT l) K
end GlobalTheory.FundCont
