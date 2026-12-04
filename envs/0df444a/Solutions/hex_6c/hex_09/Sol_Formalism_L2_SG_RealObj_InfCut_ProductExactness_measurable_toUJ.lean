-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.ProductExactness.measurable_toUJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:54:03.329286+00:00
-- url     : https://prove2.me/submissions/43271ba0-1061-4864-b125-936b656a97a9

import Mathlib
import Definitions.hex_c2.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFrameWZeroExists
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_85.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JUMeasurableEmbedding
import Theorems.hex_06.hex_4f.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_jU_eq
import Theorems.hex_72.hex_b6.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_jU_measurableEmbedding
import Theorems.hex_d8.hex_89.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_uMat_toUJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
theorem _root_.solution {α : Type*} [MeasurableSpace α] (M : α → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ c, IsIsom ε (M c)) (hmeas : ∀ i j, Measurable fun c => M c i j) :
    Measurable fun c => toUJ ε (hM c) := by
  refine (jU_measurableEmbedding ε).measurable_comp_iff.mp ?_
  have h : (jU ε ∘ fun c => toUJ ε (hM c)) = fun c => (M c : Fin n → Fin n → ℂ) := by
    funext c
    exact (jU_eq ε _).trans (uMat_toUJ ε (hM c))
  rw [h]
  exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hmeas i j
end Formalism.L2.SG.RealObj.InfCut.ProductExactness
