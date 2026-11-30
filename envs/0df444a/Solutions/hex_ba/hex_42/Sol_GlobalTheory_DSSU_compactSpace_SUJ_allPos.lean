-- Prove2me | solution 1 for GlobalTheory.DSSU.compactSpace_SUJ_allPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:23:53.935219+00:00
-- url     : https://prove2.me/submissions/ef69519a-210d-465a-9320-e3b3b9f33c8f

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_0c.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLocGrowthA
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Theorems.hex_73.hex_c4.Thm_GlobalTheory_DSSU_isClosed_SUJ_in_UJ
import Theorems.hex_c1.hex_01.Thm_GlobalTheory_DSSU_mem_UJset_allPos_iff
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
import Theorems.hex_dc.hex_2b.Thm_Formalism_REAL_maximal_compact_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.DSSU
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [instance] Fam.nacg Fam.ips
namespace GlobalTheory.DSSU
theorem _root_.solution : CompactSpace (SUJ (allPos n)) := by
  have hemb := isClosedEmbeddingMatrix n (allPos n)
  haveI : CompactSpace (UJ (allPos n)) := by
    rw [← isCompact_univ_iff, hemb.1.isEmbedding.isCompact_iff, Set.image_univ, hemb.2]
    convert (maximal_compact_facts n (allPos n)).2.1 using 1
    exact Set.ext mem_UJset_allPos_iff
  exact isCompact_iff_compactSpace.1 (isClosed_SUJ_in_UJ (allPos n)).isCompact
end GlobalTheory.DSSU
