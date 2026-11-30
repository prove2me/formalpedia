-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.bessel_existence_of_ordered
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:47:20.317624+00:00
-- url     : https://prove2.me/submissions/a4224bc0-a15b-4935-8058-1dc1ca56d33f

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Theorems.hex_48.hex_97.Thm_P2M_Formalism_MainNotions_LeviCoordinates_BData_exists_sol__caaba86279ee
import Theorems.hex_3d.hex_1a.Thm_Formalism_MainNotions_LeviCoordinates_bessel_existence_iff_solutions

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
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C : ℝ) (ha : FunctionalContinuityOrder D C) (hS : BesselExistenceFacts) : Conclusion2 D C := by
  rw [bessel_existence_iff_solutions]
  intro X hX hC
  obtain ⟨B, b1, b2, b3⟩ := ha X.k X.r X.z X.c X.u X.v X.b hX.1 hC X.H X.σ hX.2.1 X.Vp X.π hX.2.2.1
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hS X hX B ⟨b1, b2, b3⟩
  exact BData.exists_sol' hX ⟨b1, b2, b3⟩ s1 s2 s3 s4 s5 s6 s7
end Formalism.MainNotions.LeviCoordinates
