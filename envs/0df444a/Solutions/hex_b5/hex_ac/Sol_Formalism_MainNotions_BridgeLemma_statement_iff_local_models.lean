-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.statement_iff_local_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:34:19.85106+00:00
-- url     : https://prove2.me/submissions/c01f11ec-39bc-4144-ab7d-f15cf4ae21a9

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_ee.hex_a0.Thm_Formalism_MainNotions_BridgeLemma_statement_of_local_block_conditions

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
theorem _root_.solution {Y : TermTie D} (X : TermLocs D Y) (cN : D.what₂.Word → D.what₂.Word → ℝ)
    (h6 : adm6 D) (h7 : adm7 D) : aux₃ D X cN ↔ LocalGeneratorsModelsAgree D X cN := by
  constructor
  · intro h hk
    obtain ⟨δ, M, hA, -, h2, h3, -⟩ := h hk
    exact ⟨δ, M, hA, h2, fun m s hs hm => (h3 m s hs hm).2.2.2⟩
  · exact statement_of_local_block_conditions X cN h6 h7
end Formalism.MainNotions.BridgeLemma
