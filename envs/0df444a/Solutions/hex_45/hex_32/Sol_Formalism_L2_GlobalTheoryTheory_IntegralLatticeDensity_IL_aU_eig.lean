-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.aU_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:24:10.701407+00:00
-- url     : https://prove2.me/submissions/2d8d41f5-8e17-4ace-97d3-460e0ef703a7

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Theorems.hex_e7.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_cf_swap
import Theorems.hex_cd.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_U
import Theorems.hex_e6.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_smul
import Theorems.hex_fd.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_fix_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
theorem _root_.solution (T : Tor D) {La₁ : AddSubgroup (VC D N N')} {G : VC D N N' → ℂ}
    (hG : G ∈ ThSp D T La₁) {y : VC D N N'} (hy : y ∈ La₁) (x z : VC D N N') :
    al D T y * U D T y (U D T x G) z = ep T x y * U D T x G z := by
  have h1 := U_U T y x G z
  have h2 : U D T x G z = al D T y * cf T x y * U D T (x + y) G z := by
    conv_lhs => rw [← fix_eq T hG hy]
    rw [U_smul, U_U]; ring
  rw [h1, h2, add_comm y x, cf_swap]
  ring
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
