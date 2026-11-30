-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_Sup_one_mem_fil_3d6a4a9cd8d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:19:30.85157+00:00
-- url     : https://prove2.me/submissions/016ee49e-1842-4a7b-921b-05fed7828f66

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_27.hex_48.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsFilEqBot
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C] {I : Ideal R} {J J' : Ideal B} {L : Ideal C}
namespace FubiniStudyChowHeightFormula₂.Adr
namespace Sup
theorem _root_.solution (δ : DividedPowers J) : (1 : B) ∈ fil δ 0 :=
  Ideal.subset_span ⟨[], by simp, by simp, by simp⟩
end Sup
end FubiniStudyChowHeightFormula₂.Adr
