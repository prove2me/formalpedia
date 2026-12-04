-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E1.sb_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:07:37.4461+00:00
-- url     : https://prove2.me/submissions/365e295c-7661-4279-af66-6bbec6dcdcd4

import Definitions.hex_c8.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ProperRatH
import Definitions.hex_47.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_VecClose
import Definitions.hex_de.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_SFunOf
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E
open scoped ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.E1
theorem _root_.solution (h : SFun) : SB := by
  intro E _ _ _ a b D ι _ Φ₁ Φ₂ T₁ T₂ M a1 a2 b1 b2
  obtain ⟨k₁, k₂, -, C, N, h⟩ := h E a b D ι Φ₁ Φ₂ T₁ T₂ M a1 a2 b1 b2
  exact ⟨C, N, fun τ U Φ hτ d1 d2 => ((h τ hτ U).2.2 Φ d1 d2).symm ▸ (h τ hτ U).2.1⟩
end PositivityTheory.Rg.BcB.E1
