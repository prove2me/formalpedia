-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E2.duality_diagonalClass_of_affineProperBaseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:41:55.649268+00:00
-- url     : https://prove2.me/submissions/a6067806-14b1-4885-ab42-c19406e4e589

import Definitions.hex_8e.hex_88.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_OneStepOf
import Definitions.hex_b6.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableHolds
import Definitions.hex_3e.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_DualityDiagonalClassOfAffineProperBaseChange
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1
open scoped ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E2
attribute [local instance] borelH
namespace PositivityTheory.Rg.BcB.E2
theorem _root_.solution (h : OrthogonalKeepingOperator) : E.E2 := by
  intro E _ _ _ a b D ι _ K _ _ _ J hJ B _ _ _ _ R p a₀ C Φ hp ha hC h1 hΦ hT
  obtain ⟨M, s, f, a1, a2⟩ := h E a b D ι K J hJ B R p a₀ C Φ (fun _ => 0) hp ha hC h1 hΦ
    (fun x => (hT x).imp fun T t => ⟨t.1, t.2.1, fun u hu v => by rw [t.2.2 u hu, inner_zero_right]⟩)
    (fun _ _ => inner_zero_right _) (fun _ i M => by
      rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
      · exact ENNReal.zero_lt_top
      · filter_upwards [Lp.coeFn_zero ℂ 2 D.ν] with x hx
        have : ((0 : Hs (ι := ι) D) i : H E a b → ℂ) x = 0 := hx
        rw [this, enorm_zero, zero_pow two_ne_zero, mul_zero])
  exact ⟨M, s, f, a1, fun k => ⟨(a2 k).1, (a2 k).2.1, (a2 k).2.2.1, (a2 k).2.2.2.1, (a2 k).2.2.2.2.1, (a2 k).2.2.2.2.2.1⟩⟩
end PositivityTheory.Rg.BcB.E2
