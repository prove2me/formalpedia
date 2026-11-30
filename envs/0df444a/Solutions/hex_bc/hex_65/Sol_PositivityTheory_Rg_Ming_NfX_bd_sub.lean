-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.NfX.bd_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:18:24.099917+00:00
-- url     : https://prove2.me/submissions/a76d302c-a8b6-477b-bb4c-2b40c25d5088

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.NfX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Ming.NfX
theorem _root_.solution {a b : ℕ} {γ : ValueGroupWithZero k} {P Q : Matrix (Fin a) (Fin b) k}
    (hP : Bd γ P) (hQ : Bd γ Q) : Bd γ (P - Q) := by
  intro i l
  rw [Matrix.sub_apply]
  exact (Valuation.map_sub _ _ _).trans (max_le (hP i l) (hQ i l))
end PositivityTheory.Rg.Ming.NfX
