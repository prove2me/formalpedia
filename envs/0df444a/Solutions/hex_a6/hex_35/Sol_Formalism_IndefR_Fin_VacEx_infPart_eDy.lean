-- Prove2me | solution 1 for Formalism.IndefR.Fin.VacEx.infPart_eDy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:40:19.341633+00:00
-- url     : https://prove2.me/submissions/e40c316b-d95c-492b-8996-0bda00167ab0

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Theorems.hex_d2.hex_a5.Thm_Formalism_IndefR_Fin_VacEx_eDy_spec
import Theorems.hex_5b.hex_19.Thm_Formalism_IndefR_Fin_VacEx_eDy_of_not
import Theorems.hex_78.hex_57.Thm_Formalism_IndefR_Fin_VacEx_infPart_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.VacEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.VacEx
theorem _root_.solution (hdy : DyadIdem D) (v : HeightOneSpectrum (𝓞 D.host.F)) : infPart D (eDy (D := D) v) = 0 := by
  by_cases h2 : (2 : 𝓞 D.host.F) ∈ v.asIdeal
  · obtain ⟨⟨he, hc, -⟩, -, ε, hε, hs⟩ := eDy_spec hdy v h2
    exact infPart_idem he hc hε hs
  · rw [eDy_of_not v h2, map_zero]
end Formalism.IndefR.Fin.VacEx
