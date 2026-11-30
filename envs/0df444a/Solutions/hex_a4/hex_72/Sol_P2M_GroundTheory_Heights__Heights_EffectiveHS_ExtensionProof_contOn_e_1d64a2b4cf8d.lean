-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_contOn_e_1d64a2b4cf8d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:03:18.644728+00:00
-- url     : https://prove2.me/submissions/70660e5c-1f66-4e77-a5d5-e144954b6e02

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Theorems.hex_9a.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_continuousOn_of_holoOn_af5c37a2d23c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
variable {X : EmbDatum D}
namespace GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
theorem _root_.solution (X : EmbDatum D) (i : Fin X.N) (k : Fin X.A.n) :
    ContinuousOn (X.e i k ∘ (X.A.chart k).symm) (X.A.chart k).target :=
  continuousOn_of_holoOn X.A k ((X.e_mem i).1 k)
end GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
