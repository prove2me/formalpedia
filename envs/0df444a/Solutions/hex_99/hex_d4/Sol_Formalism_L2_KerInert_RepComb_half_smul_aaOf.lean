-- Prove2me | solution 1 for Formalism.L2.KerInert.RepComb.half_smul_aaOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:44:35.495686+00:00
-- url     : https://prove2.me/submissions/dbbed6a7-8ea2-440f-b95d-8cc2ad32ee78

import Definitions.hex_bb.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepComb
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_86.hex_24.Thm_Formalism_L2_Ker_IntOff_add
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_77.hex_1d.Thm_Formalism_L2_Ker_TorS_add
import Theorems.hex_fd.hex_7f.Thm_Formalism_L2_Ker_exists_integral_mul_order_element
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_5a.hex_7a.Thm_PI_KLW_Unimod_add_mem
import Theorems.hex_83.hex_18.Thm_PI_KLW_Unimod_smul_mem
import Theorems.hex_f4.hex_10.Thm_PI_KLW_Unimod_zero_mem
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepComb
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {a b : ℕ}
namespace Formalism.L2.KerInert.RepComb
theorem _root_.solution (cc : Ideal (𝓞 D.host.K)) {t₀ : 𝓞 D.host.E} (h₀ : t₀ ∈ D.host.𝔟) {r : D.host.E}
    (hr : r ∈ Formalism.L2.PairingIndexBounds.F.aaOf D cc) : t₀ • r ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨c, -, t, ht, rfl⟩ := hr
    obtain ⟨w, hw⟩ := exists_integral_mul_order_element h₀ ht
    refine Submodule.mem_one.2 ⟨algebraMap (𝓞 D.host.K) (𝓞 D.host.E) c * w, ?_⟩
    rw [Algebra.smul_def]
    show (((c : 𝓞 D.host.K) : D.host.K) : D.host.E) * (w : D.host.E) = (t₀ : D.host.E) * _
    rw [hw]
    ring
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [smul_add]; exact add_mem h1 h2
  | smul o x _ h => rw [smul_comm]; exact Submodule.smul_mem _ o h
end Formalism.L2.KerInert.RepComb
