-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.Avg.UH_inv_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:56:23.788294+00:00
-- url     : https://prove2.me/submissions/f89a3d47-56cb-4415-a058-67063735c2ee

import Definitions.hex_88.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfA
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK
import Definitions.hex_dd.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasFDerivAtIntegralPIter
import Definitions.hex_f2.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsUnitDetOfCartan
import Theorems.hex_eb.hex_02.Thm_Formalism_IndefR_Tow_SobPf_Avg_isUnit_det_of_UH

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
    (u⁻¹)ᴴ * G = G * u := by
  have hu' : uᴴ * G * u = G := hu
  have hdu := isUnit_det_of_UH hG hu
  have hdh : IsUnit uᴴ.det := by rw [Matrix.det_conjTranspose]; exact hdu.star
  rw [Matrix.conjTranspose_nonsing_inv]
  calc (uᴴ)⁻¹ * G = (uᴴ)⁻¹ * (uᴴ * G * u) := by rw [hu']
    _ = G * u := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (uᴴ)⁻¹, Matrix.nonsing_inv_mul _ hdh, Matrix.one_mul]
end Formalism.IndefR.Tow.SobPf.Avg
