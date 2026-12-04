-- Prove2me | solution 1 for Formalism.L2.KerInert.ParameterChangeLemmas.subst_single_var
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:39:44.79748+00:00
-- url     : https://prove2.me/submissions/b7c8081e-ec6a-4ec0-80b8-e6558a2e4d4d

import Definitions.hex_ed.hex_76.Def_Formalism_LocalToGlobal_InertKernelTheory_OneCopyTh1
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_b3.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMRead
import Theorems.hex_2c.hex_7d.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_const
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_5e.hex_0b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_const
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_2a.hex_97.Thm_Formalism_L2_Th1_F_TaylorWp_T_const
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_a3.hex_a4.Thm_UpperTheory_MU_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
open Formalism.L2.KerInert.ParameterChangeLemmas
open IntegralOrthonormalChange
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.ParameterChangeLemmas
theorem _root_.solution {σ τ : Type*} (S : σ → MvPowerSeries τ ℂ_[p]) (hS : MvPowerSeries.HasSubst S)
    (f : PowerSeries ℂ_[p]) (i : σ) :
    MvPowerSeries.subst S (PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries σ ℂ_[p]) f) =
      PowerSeries.subst (S i) f := by
  have hX : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X i : MvPowerSeries σ ℂ_[p])) :=
    (PowerSeries.HasSubst.X i).const
  rw [PowerSeries.subst, MvPowerSeries.subst_comp_subst_apply hX hS, PowerSeries.subst]
  congr 1
  funext _
  exact MvPowerSeries.subst_X hS i
end Formalism.L2.KerInert.ParameterChangeLemmas
