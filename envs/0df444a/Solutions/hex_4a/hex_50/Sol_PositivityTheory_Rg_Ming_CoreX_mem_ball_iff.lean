-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.CoreX.mem_ball_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:27:51.63414+00:00
-- url     : https://prove2.me/submissions/b7465d79-429c-491c-92a7-97f3002d6769

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
import Theorems.hex_2f.hex_c9.Thm_PositivityTheory_Rg_Ming_CoreX_idem_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Tls2.Ming3 GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.CoreX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n r j : ℕ}
namespace PositivityTheory.Rg.Ming.CoreX
theorem _root_.solution (hjr : j ≤ r) (c : kˣ) (x : Matrix (Fin n) (Fin r) k) :
    x ∈ ballM c (idem k r n j) ↔
      Lc hjr c x ∧ ∀ i (l : Fin r), j ≤ l.val → valuation k (x i l) ≤ valuation k (c : k) := by
  simp only [ballM, Set.mem_setOf_eq]
  constructor
  · intro h
    refine ⟨fun i a => h i _, fun i l hl => ?_⟩
    have := h i l
    rwa [idem_right i l hl, sub_zero] at this
  · rintro ⟨h1, h2⟩ i l
    by_cases hl : l.val < j
    · have := h1 i ⟨l.val, hl⟩
      have e : Fin.castLE hjr ⟨l.val, hl⟩ = l := Fin.ext rfl
      rwa [e] at this
    · rw [idem_right i l (not_lt.1 hl), sub_zero]; exact h2 i l (not_lt.1 hl)
end PositivityTheory.Rg.Ming.CoreX
