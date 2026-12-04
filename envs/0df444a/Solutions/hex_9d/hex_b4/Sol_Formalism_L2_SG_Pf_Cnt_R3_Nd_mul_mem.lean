-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.Nd_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:04:52.367509+00:00
-- url     : https://prove2.me/submissions/412af7db-4537-448c-ac46-2a8c808b9b2d

import Definitions.hex_bb.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_StepsR
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Definitions.hex_5a.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDet
import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Theorems.hex_f6.hex_03.Thm_Formalism_L2_SG_Pf_Cnt_R3_mem_inv_coeIdeal
import Theorems.hex_c7.hex_c0.Thm_Formalism_L2_SG_Pf_Cnt_R3_Nd_mem
import Theorems.hex_8c.hex_9c.Thm_Formalism_L2_SG_Pf_Cnt_R3_ddI_ne
import Theorems.hex_a1.hex_d4.Thm_Formalism_L2_SG_Pf_Cnt_R3_ddS_zpow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7)
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution (a : Fin D.R.rS) {x : D.host.E} (hx : x ∈ ddS D ^ (-((D.R.rS : ℤ) - (a : ℕ)))) :
    ∃ o : 𝓞 D.host.E, algebraMap (𝓞 D.host.E) D.host.E o =
      algebraMap (𝓞 D.host.E) D.host.E ((Nd D ^ (D.R.rS - a) : ℕ) : 𝓞 D.host.E) * x := by
  rw [ddS_zpow, mem_inv_coeIdeal ((ddI_ne D).2 _)] at hx
  obtain ⟨o, ho⟩ := hx _ (by exact Ideal.pow_mem_pow (Nd_mem D) _)
  exact ⟨o, by rw [ho, mul_comm, Nat.cast_pow]⟩
end Formalism.L2.SG.Pf.Cnt.R3
