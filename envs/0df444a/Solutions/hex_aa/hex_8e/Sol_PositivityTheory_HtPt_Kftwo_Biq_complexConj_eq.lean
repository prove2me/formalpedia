-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.Biq.complexConj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:10:02.992261+00:00
-- url     : https://prove2.me/submissions/69ea0b21-0f01-4c82-b5ea-c04e8b946219

import Mathlib
import Definitions.hex_0b.hex_9b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoDefs
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_59.hex_55.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHost
import Theorems.hex_f8.hex_a5.Thm_PositivityTheory_HtPt_Kftwo_Biq_conj_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open PositivityTheory.HtPt.Kftwo.Biq
variable {F : Type} [Field F] [NumberField F] {m : ℕ} (B : Biq F m)
variable [IsCMField F]
namespace PositivityTheory.HtPt.Kftwo.Biq
theorem _root_.solution (hm : 0 < m) (x : F) : IsCMField.complexConj F x = B.σ (B.τ x) := by
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  apply φ.injective
  rw [IsCMField.complexEmbedding_complexConj, B.conj_eq hm]
end PositivityTheory.HtPt.Kftwo.Biq
