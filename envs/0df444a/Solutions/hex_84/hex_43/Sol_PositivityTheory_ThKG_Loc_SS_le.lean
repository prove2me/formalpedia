-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.SS_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:32.097123+00:00
-- url     : https://prove2.me/submissions/853e4bf4-5fad-4f70-9c0a-bb969f5c0ec6

import Definitions.hex_9d.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_Cross
import Definitions.hex_3c.hex_76.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedMultiplicityOneProportional
import Definitions.hex_c7.hex_78.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv2
import Definitions.hex_96.hex_0c.Def_Development_WeilBound_ThetaLifts_LocalTheory_AdmissiblePureTensorSchwartz
import Theorems.hex_f4.hex_e0.Thm_PositivityTheory_ThKG_Loc_SS_self
import Theorems.hex_45.hex_d2.Thm_PositivityTheory_ThKG_Loc_SS_ne
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} {B : Base F E} {M : Model σ Y W}
namespace PositivityTheory.ThKG.Loc
theorem _root_.solution (v) : SS B M v ≤ SB _ := by
  by_cases h : v = B.v₁
  · subst h; rw [SS_self]; exact Submodule.span_le.2 fun x hx => hx.1
  · rw [SS_ne h]
end PositivityTheory.ThKG.Loc
