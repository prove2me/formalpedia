-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.Avg.inv_mem_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:05:29.608934+00:00
-- url     : https://prove2.me/submissions/2ceceb36-ee67-428c-9510-868b68521711

import Definitions.hex_88.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfA
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK
import Definitions.hex_dd.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasFDerivAtIntegralPIter
import Definitions.hex_f2.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsUnitDetOfCartan
import Theorems.hex_eb.hex_02.Thm_Formalism_IndefR_Tow_SobPf_Avg_isUnit_det_of_UH
import Theorems.hex_66.hex_0f.Thm_Formalism_IndefR_Tow_SobPf_Avg_UH_inv_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf Formalism.IndefR.Tow.SobPf.Avg
variable {n : ℕ}
namespace Formalism.IndefR.Tow.SobPf.Avg
theorem _root_.solution {G u : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G.det) (hu : u ∈ Formalism.QuantumDeterminants.UH G) :
    u⁻¹ ∈ Formalism.QuantumDeterminants.UH G := by
  show (u⁻¹)ᴴ * G * u⁻¹ = G
  rw [UH_inv_left hG hu, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_of_UH hG hu),
    Matrix.mul_one]
end Formalism.IndefR.Tow.SobPf.Avg
