-- Prove2me | solution 1 for GlobalTheory.SeeSaw.LiftModel.not_lineLatAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:29.478274+00:00
-- url     : https://prove2.me/submissions/e0ca3dcd-fed7-4a00-8a37-e59f5026cced

import Mathlib
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotLineLatAtZero
import Theorems.hex_c9.hex_e6.Thm_GlobalTheory_SeeSaw_LiftModel_lineLatAt_lineLat
import Theorems.hex_1d.hex_85.Thm_GlobalTheory_SeeSaw_LiftModel_idV_le_idAt
import Theorems.hex_37.hex_d5.Thm_GlobalTheory_SeeSaw_LiftModel_idV_ne_bot
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_4a.hex_98.Thm_GlobalTheory_SeeSaw_idV_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl ValuativeRel
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.LiftModel
variable {D : D7} {u : D.what₂.Word}
namespace GlobalTheory.SeeSaw.LiftModel
theorem _root_.solution (L : HSp D) {ζ : Fin L.rank → D.host.E} (hζ : ζ ≠ 0) {𝔠 : FI D} (h : 𝔠 ≠ 0) (v : Pl D) :
    ¬ LineLatAt L ζ 𝔠 (lineLat L ζ 0) v := by
  intro hl
  refine idV_ne_bot h v ((AddSubgroup.eq_bot_iff_forall _).2 fun a ha => ?_)
  have h1 := idV_le_idAt _ _ a ha
  have := (lineLatAt_lineLat L hζ 0 v a h1).1 ((hl a h1).2 ha)
  rwa [idV_zero, AddSubgroup.mem_bot] at this
end GlobalTheory.SeeSaw.LiftModel
