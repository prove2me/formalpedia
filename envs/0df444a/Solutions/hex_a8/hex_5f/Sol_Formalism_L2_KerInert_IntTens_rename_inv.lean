-- Prove2me | solution 1 for Formalism.L2.KerInert.IntTens.rename_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:22:34.119323+00:00
-- url     : https://prove2.me/submissions/f5a16590-adcd-4f05-8fc5-902f1c79e368

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_be.hex_0c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntTens
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
variable {σ τ : Type*} {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.IntTens
theorem _root_.solution (f : σ → τ) [Filter.TendstoCofinite f] (F : MvPowerSeries σ ℂ_[p]) :
    MvPowerSeries.rename f F⁻¹ = (MvPowerSeries.rename f F)⁻¹ := by
  by_cases h : MvPowerSeries.constantCoeff F = 0
  · rw [(MvPowerSeries.inv_eq_zero).2 h, map_zero, eq_comm, MvPowerSeries.inv_eq_zero,
      MvPowerSeries.constantCoeff_rename, h]
  · have h' : MvPowerSeries.constantCoeff (MvPowerSeries.rename f F) ≠ 0 := by
      rwa [MvPowerSeries.constantCoeff_rename]
    rw [MvPowerSeries.eq_inv_iff_mul_eq_one h', ← map_mul, mul_comm, MvPowerSeries.mul_inv_cancel F h, map_one]
end Formalism.L2.KerInert.IntTens
