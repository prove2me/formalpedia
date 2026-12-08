-- Prove2me | solution 1 for GlobalTheory.SeeSaw.ClsPin.toD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:41:10.635846+00:00
-- url     : https://prove2.me/submissions/fd60dee9-2a36-4304-b15c-072f03ecced2

import Mathlib
import Definitions.hex_a4.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StabOrd
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Theorems.hex_60.hex_05.Thm_GlobalTheory_SeeSaw_ClsDat_Is_toK
import Theorems.hex_84.hex_b3.Thm_GlobalTheory_SeeSaw_ClsDat_Is_toT
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b8.hex_22.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toD
import Theorems.hex_ff.hex_d8.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toK
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw
variable {D : D7}
attribute [instance] ClsK.fin
attribute [instance] ClsT.fin
namespace GlobalTheory.SeeSaw
namespace ClsPin
theorem _root_.solution {c : Comm D} {𝒯 : Type} {t : 𝒯 → Tup c} (h : ClsPin t) : ClsPinD t := by
  obtain ⟨ρ, hρ, H⟩ := h
  refine ⟨ρ.toD, hρ.toD, fun s => ?_⟩
  obtain ⟨A, hA⟩ := H s
  exact ⟨⟨_, hA.toK⟩, ⟨_, hA.toT⟩⟩
end ClsPin
end GlobalTheory.SeeSaw
