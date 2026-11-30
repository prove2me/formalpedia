-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LeviCoordinates_BData_W__equiv_e3986758d6a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:13:24.32826+00:00
-- url     : https://prove2.me/submissions/4b03ac55-78f6-4e81-a60c-a566d0a82d85

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Theorems.hex_b0.hex_63.Thm_Formalism_MainNotions_LeviCoordinates_unitary_group_mul_mem
import Theorems.hex_8f.hex_c6.Thm_Formalism_MainNotions_LeviCoordinates_discrete_series_map_mul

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
theorem _root_.solution (hX : X.Hyp) {B : X.H → X.Vp} (hB : X.IsFun B) (hs : X.OrbitSmooth) :
    IsSPsiEquiv X.z X.ψ X.π (X.W' B) := by
  intro h hh m hm g hg
  have hhm : h * m ∈ X.G := unitary_group_mul_mem hh.1 hm.1
  unfold W'
  rw [discrete_series_map_mul hX.2.1 hhm hg]
  exact hB.1.2.2.1 h hh m hm _ (hs g hg)
end Formalism.MainNotions.LeviCoordinates.BData
