-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_provision
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:58:30.034585+00:00
-- url     : https://prove2.me/submissions/d83cacd0-d6c1-446d-8136-0d6c66db37b5

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Theorems.hex_ee.hex_81.Thm_Formalism_MainNotions_DIV_Inh_HasDat_of_full
import Theorems.hex_73.hex_6c.Thm_Formalism_MainNotions_DIV_Inh_nonempty_provision_of_cusp_zero
import Theorems.hex_35.hex_2f.Thm_Formalism_MainNotions_DIV_Inh_zero_cusp_model_subsingleton


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (D : D7) (hO : OsRingOfIntegers D) (h66 : HasFullLocalData D) :
    ∃ (B : WeightFamilies.Prov D) (P : ModuliIntegralCharts.Prov D), Nonempty (WeightAlgebra.Prov D B P) := by
  obtain ⟨K, _, _, ⟨e⟩⟩ := hO
  obtain ⟨P, hP⟩ := h66
  exact ⟨zeroCuspModel D K e, P, nonempty_provision_of_cusp_zero D _ P (fun j w => zero_cusp_model_subsingleton D K e j w)
    (fun j h1 _ => HasDat_of_full P hP j h1)⟩
end Formalism.MainNotions.DIV.Inh
