-- Prove2me | solution 1 for GlobalTheory.FrameReadHw.cof_X_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:17:09.93132+00:00
-- url     : https://prove2.me/submissions/9d499a30-866e-4eef-81f3-8b3564b10f74

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_ec.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameReadingLeadingMinorProductExtremal
import Theorems.hex_98.hex_f0.Thm_GlobalTheory_FrameReadHw_not_inPsi_conj
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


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
theorem _root_.solution (h : IsEnum H pl) (R : Type) [CommRing R] (t : Ix)
    (i : Fin (Dw.mult (ComplexEmbedding.conjugate (pl t)))) (b : Fin n) (hi : (i : ℕ) < n) :
    cof Dw pl R n (X ⟨ComplexEmbedding.conjugate (pl t), i, b⟩) = (gen R n t).adjugate (Fin.rev ⟨i, hi⟩) b := by
  have hno : ¬ ∃ t', pl t' = ComplexEmbedding.conjugate (pl t) := fun hh => not_inPsi_conj h t ((h.2 _).2 hh)
  have hex : ∃ t', ComplexEmbedding.conjugate (pl t') = ComplexEmbedding.conjugate (pl t) := ⟨t, rfl⟩
  have : hex.choose = t := h.1 ((ComplexEmbedding.involutive_conjugate E).injective hex.choose_spec)
  rw [cof, aeval_X, dif_pos hi, dif_neg hno, dif_pos hex, this]
end GlobalTheory.FrameReadHw
