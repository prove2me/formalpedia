-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.packet_iff_local_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:11.468244+00:00
-- url     : https://prove2.me/submissions/1eb32fb4-9d9c-497a-8593-f3cfd6767433

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_b5.hex_ac.Thm_Formalism_MainNotions_BridgeLemma_statement_iff_local_models

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices Formalism.MainNotions Formalism.MainNotions.S
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {Y : TermTie D} (X : TermLocs D Y) (cN : D.what₂.Word → D.what₂.Word → ℝ) (C : ℝ) :
    Stmt D X cN C ↔ (admitted D X cN C → LocalGeneratorsModelsAgree D X cN) :=
  ⟨fun h hA => (statement_iff_local_models X cN hA.2.2.2.2.2.1 hA.2.2.2.2.2.2.1).1 (h hA),
    fun h hA => (statement_iff_local_models X cN hA.2.2.2.2.2.1 hA.2.2.2.2.2.2.1).2 (h hA)⟩
end Formalism.MainNotions.BridgeLemma
