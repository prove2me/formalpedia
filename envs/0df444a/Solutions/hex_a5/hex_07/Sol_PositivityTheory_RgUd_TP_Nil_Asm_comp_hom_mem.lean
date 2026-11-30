-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Asm.comp_hom_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:37:25.19548+00:00
-- url     : https://prove2.me/submissions/cbf2fb46-dbd1-47e8-951c-82c716241dee

import Definitions.hex_5c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
import Definitions.hex_73.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_BezoutHypotheses_Bez2
import Definitions.hex_6c.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_ContinuousLin
import Definitions.hex_7c.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_BezoutHypotheses_ContinuousHom
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.TP.Nil.Asm
theorem _root_.solution (t : kˣ) {f : Sp k n → ℂ} (hf : f ∈ locallyConstantCompactSupport (Sp k n) ℂ ℂ) :
    f ∘ hom t ∈ locallyConstantCompactSupport (Sp k n) ℂ ℂ := by
  obtain ⟨hlc, hcs⟩ := hf
  exact ⟨hlc.comp_continuous (continuous_hom t), hcs.comp_homeomorph (homH t)⟩
end PositivityTheory.RgUd.TP.Nil.Asm
