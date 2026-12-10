-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.detId_eq_vol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T09:48:19.163766+00:00
-- url     : https://prove2.me/submissions/34f8b873-5e1e-4ff8-9ad2-a06d239c4113

import Definitions.hex_85.hex_52.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_ReductionOf
import Definitions.hex_84.hex_64.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_NormOneUnitIdeal
import Theorems.hex_06.hex_39.Thm_Formalism_ELL_ExponentialCoefficientWeight_mul_le
import Theorems.hex_e5.hex_87.Thm_Formalism_ELL_FormalGroupPointsSubgroup_mul_le
import Theorems.hex_11.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_detId_mul_vol_le
import Theorems.hex_c2.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_sd_int
import Theorems.hex_3b.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_unitDisc
import Theorems.hex_58.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_vol_mul_cS_le
import Theorems.hex_f5.hex_73.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_vol_mul_cS_le_one
import Theorems.hex_e3.hex_8a.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_detId_mul_vol_le
import Theorems.hex_28.hex_3a.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_sd_int
import Theorems.hex_6f.hex_7f.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_unitDisc
import Theorems.hex_be.hex_a6.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_vol_mul_cS_le
import Theorems.hex_a0.hex_6a.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_vol_mul_cS_le_one
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Matrix
open Formalism.L2.Ker.Cd.IntegralLatticeDensity
variable (D : Car)
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
theorem _root_.solution {N : ℕ} {L L' : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} (hL : SD D L) :
    TaylorLogMetric.detId D L L' = DN.vol D L' * CU.cS D (DN.vol D L) := by
  refine le_antisymm ?_ (DN.vol_mul_cS_le D L L' (DN.sd_int D hL))
  have hu : DN.vol D L * CU.cS D (DN.vol D L) = 1 :=
    le_antisymm (DN.vol_mul_cS_le_one D L (DN.sd_int D hL)) (DN.unitDisc D N L hL)
  calc TaylorLogMetric.detId D L L' = TaylorLogMetric.detId D L L' * (DN.vol D L * CU.cS D (DN.vol D L)) := by
        rw [hu, mul_one]
    _ = TaylorLogMetric.detId D L L' * DN.vol D L * CU.cS D (DN.vol D L) := (mul_assoc _ _ _).symm
    _ ≤ DN.vol D L' * CU.cS D (DN.vol D L) := by
        have h := DN.detId_mul_vol_le D L L'
        rw [Submodule.mul_le]
        intro m hm n hn
        exact Submodule.mul_mem_mul (h hm) hn
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
