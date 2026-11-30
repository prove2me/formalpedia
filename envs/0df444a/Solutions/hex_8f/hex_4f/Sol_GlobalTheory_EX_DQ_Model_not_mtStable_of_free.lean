-- Prove2me | solution 1 for GlobalTheory.EX.DQ.Model.not_mtStable_of_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:01:23.826341+00:00
-- url     : https://prove2.me/submissions/df7d03ba-0e66-48d1-bd7b-dad21d950f3f

import Mathlib
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Theorems.hex_bf.hex_47.Thm_GlobalTheory_EX_DQ_Model_range_of_stable
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.DQ GlobalTheory.EX.DQ.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB NumberField
namespace GlobalTheory.EX.DQ.Model
theorem _root_.solution (D : D7) (μ : D.what₂.Tup)
    (hli : LinearIndependent ℂ (fun v : (D.what₂.Mtilde μ).gen => (v : D.what₂.Amb μ))) (hne : (D.what₂.Mtilde μ).gen.Nonempty)
    (a : 𝓞 D.what₂.LL) (ha : (a : D.what₂.LL) ∉ Set.range D.what₂.OtoLL) : ¬ MtStableAt D := fun h => by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨c, hc⟩ := range_of_stable D.what₂.embLL (D.what₂.Mtilde μ) hli hv a (h μ a)
  exact ha ⟨c, D.what₂.embLL.injective hc⟩
end GlobalTheory.EX.DQ.Model
