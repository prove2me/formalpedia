-- Prove2me | solution 1 for Formalism.L2.KerInert.IntTens.integralMv_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:10:51.49503+00:00
-- url     : https://prove2.me/submissions/707286ed-3758-4589-afbb-b2c8b11b12ca

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_be.hex_0c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Theorems.hex_1f.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_isPadicIntegral_sum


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
theorem _root_.solution (f : σ → τ) [Filter.TendstoCofinite f] {F : MvPowerSeries σ ℂ_[p]}
    (hF : IntegralMv F) : IntegralMv (MvPowerSeries.rename f F) := fun n => by
  rw [MvPowerSeries.coeff_rename]
  exact isPadicIntegral_sum _ _ fun x _ => hF x
end Formalism.L2.KerInert.IntTens
