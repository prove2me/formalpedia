-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.AdelicTopology.chiT_ratGL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:03:47.367489+00:00
-- url     : https://prove2.me/submissions/7059c5a2-db57-4f12-8b1d-e50f5b042b7e

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_b5.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSdot
import Definitions.hex_05.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_PCutInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.AdelicTopology
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.CV.AdelicTopology
theorem _root_.solution (hM : Mahler) (τ : ℝ) (c : GL (Fin n) E) (x : GA E n) :
    chiT τ (ratGL E n c * x) = chiT τ x := by
  have h := ((hM E n τ).2.1 c x)
  by_cases hx : x ∈ cutSet E n τ
  · unfold chiT
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.2 hx)]
    rfl
  · unfold chiT
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt h.1 hx)]
end PositivityTheory.Rg.BcB.CV.AdelicTopology
