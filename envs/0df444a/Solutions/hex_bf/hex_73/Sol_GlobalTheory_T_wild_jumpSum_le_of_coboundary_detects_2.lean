-- Prove2me | solution 2 for GlobalTheory.T.wild_jumpSum_le_of_coboundary_detects
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:01:00.119559+00:00
-- url     : https://prove2.me/submissions/2676dea3-0589-46e4-a457-d383557d7419

import Mathlib
import Definitions.hex_1c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildJumpSumLeOfCoboundaryDetects
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_36.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildJumpSumLeOfCoboundaryDetectsStatement
import Theorems.hex_d4.hex_a0.Thm_GlobalTheory_PMon_Ram_jumpSum_wild_top_le_of_detects


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p E r : ℕ) (B : Subgroup (L ≃ₐ[F] L)), p.Prime → 0 < E → OrdIs L p E → AxIn F L p → Detects p r ⊤ B → jumpSum (wild F L) ⊤ B ≤ 6 * E := by
  first | exact @GlobalTheory.PMon.Ram.jumpSum_wild_top_le_of_detects | exact GlobalTheory.PMon.Ram.jumpSum_wild_top_le_of_detects | (intros; apply GlobalTheory.PMon.Ram.jumpSum_wild_top_le_of_detects <;> assumption)
end _root_.GlobalTheory.T
