-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LeviCoordinates_BData_exists_sol__caaba86279ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:38:09.431065+00:00
-- url     : https://prove2.me/submissions/adb8fd81-1224-424e-8e7e-b43bdba4466b

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Theorems.hex_5f.hex_42.Thm_Formalism_MainNotions_LeviCoordinates_BData_Wf_equiv
import Theorems.hex_77.hex_9e.Thm_Formalism_MainNotions_LeviCoordinates_BData_Wf_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
attribute [instance] BData.hN BData.hI BData.hC BData.vN BData.vI BData.vF
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}
namespace Formalism.MainNotions.LeviCoordinates.BData
theorem _root_.solution (hX : X.Hyp) {B : X.H → X.Vp} (hB : X.IsFun B) (s1 : X.OrbitSmooth) (s2 : X.OrbitNZ B)
    (s3 : X.CutStep B) (s4 : X.ConvolutionKernelIntegrable) (s5 : X.IdemStep B) (s6 : X.ProjectionSquareIntegrable B) (s7 : X.Pairing B) : ∃ W, X.IsSol W := by
  obtain ⟨χ, hχ⟩ := s3 s2
  obtain ⟨m1, m2, hfin⟩ := s6 χ hχ
  exact ⟨X.Wf B χ, m1, m2, Wf_equiv hX hB s1 hχ s4, hfin, Wf_ne_zero hχ m2 s7, s5 χ hχ⟩
end Formalism.MainNotions.LeviCoordinates.BData
