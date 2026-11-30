-- Prove2me | solution 1 for GlobalTheory.FrameReadHw.not_inPsi_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:30:30.681855+00:00
-- url     : https://prove2.me/submissions/3a964140-f580-4e0f-a1f5-b99a57afc45c

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_ec.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameReadingLeadingMinorProductExtremal
import Theorems.hex_ce.hex_da.Thm_GlobalTheory_ThetaRuleCheck_inPsi_conjugate_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameReadHw
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H) {n : ℕ} {Ix : Type} [Fintype Ix]
  {pl : Ix → (E →+* ℂ)}
namespace GlobalTheory.FrameReadHw
theorem _root_.solution (h : IsEnum H pl) (t : Ix) : ¬ InPsi H (ComplexEmbedding.conjugate (pl t)) := by
  rw [GlobalTheory.ThetaRuleCheck.inPsi_conjugate_iff, not_not]
  exact (h.2 _).2 ⟨t, rfl⟩
end GlobalTheory.FrameReadHw
