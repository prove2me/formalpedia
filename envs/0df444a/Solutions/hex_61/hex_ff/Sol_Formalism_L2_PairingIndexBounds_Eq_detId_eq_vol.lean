-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.detId_eq_vol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:41:11.908216+00:00
-- url     : https://prove2.me/submissions/dea93b94-690a-43dd-bd5c-3f1f4156beff

import Definitions.hex_3b.hex_32.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_ReductionOf
import Definitions.hex_3a.hex_06.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdeal
import Theorems.hex_06.hex_39.Thm_Formalism_ELL_ExponentialCoefficientWeight_mul_le
import Theorems.hex_e5.hex_87.Thm_Formalism_ELL_FormalGroupPointsSubgroup_mul_le
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_11.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_detId_mul_vol_le
import Theorems.hex_c2.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_sd_int
import Theorems.hex_3b.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_unitDisc
import Theorems.hex_58.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_vol_mul_cS_le
import Theorems.hex_f5.hex_73.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_vol_mul_cS_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Matrix
variable (D : D7)
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution {N : ℕ} {L L' : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} (hL : SD D L) :
    TaylorLogMetric.detId D L L' = DN.vol D L' * CU.cS D (DN.vol D L) := by
  have h1 : DN.vol D L * CU.cS D (DN.vol D L) = 1 :=
    le_antisymm (DN.vol_mul_cS_le_one (D := D) L (DN.sd_int (D := D) hL)) (DN.unitDisc (D := D) N L hL)
  apply le_antisymm
  · calc TaylorLogMetric.detId D L L' = TaylorLogMetric.detId D L L' * (DN.vol D L * CU.cS D (DN.vol D L)) := by rw [h1, mul_one]
      _ = TaylorLogMetric.detId D L L' * DN.vol D L * CU.cS D (DN.vol D L) := by rw [mul_assoc]
      _ ≤ DN.vol D L' * CU.cS D (DN.vol D L) :=
        Submodule.mul_le.mpr fun a ha b hb =>
          Submodule.mul_mem_mul (DN.detId_mul_vol_le (D := D) L L' ha) hb
  · exact DN.vol_mul_cS_le (D := D) L L' (DN.sd_int (D := D) hL)
end Formalism.L2.PairingIndexBounds.Eq
