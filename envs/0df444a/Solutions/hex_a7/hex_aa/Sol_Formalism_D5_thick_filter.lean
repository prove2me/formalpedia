-- Prove2me | solution 1 for Formalism.D5.thick_filter
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T02:18:50.632924+00:00
-- url     : https://prove2.me/submissions/cb51579f-08e3-4624-a3c3-f711894ddc98

import Definitions.hex_14.hex_3a.Def_Formalism_ThickAverageLoss_ParametersAveragedDifferenceBound
import Definitions.hex_a3.hex_52.Def_Formalism_ThickAverageLoss_PartnersToFactorsAt
import Definitions.hex_02.hex_8e.Def_Formalism_ThickAverageLoss_ThickAverageProofs_ThickAverage
import Theorems.hex_04.hex_35.Thm_Formalism_D5_zmod_two_cases_bis
import Theorems.hex_f2.hex_1b.Thm_Formalism_D5_zmod_two_one_add_one
import Theorems.hex_3d.hex_8e.Thm_Formalism_D5_zmod_two_one_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.D5
open Formalism Formalism.CMTypeGaloisData Formalism.WT Formalism.WeightedSieveThreeParameter
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
namespace Formalism.D5
theorem _root_.solution (T2 : Finset H) (u0 t : H) :
    univ.filter (fun g : E0 × H => ¬ InPhi (g + topPl t) ∧ IsThickAt T2 u0 (cconj + g + topPl t))
      = T2.image (fun s => ((((1 : ZMod 2), (0 : ZMod 2)), s + u0 - t) : E0 × H)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  ext ⟨⟨a, b⟩, h⟩
  rcases zmod_two_cases_bis a with rfl | rfl <;> rcases zmod_two_cases_bis b with rfl | rfl <;>
    simp [InPhi, IsThickAt, topPl, cconj, thickPl, zmod_two_one_add_one, zmod_two_one_ne_zero,
      zmod_two_one_ne_zero.symm, h2, sub_eq_iff_eq_add]
end Formalism.D5
