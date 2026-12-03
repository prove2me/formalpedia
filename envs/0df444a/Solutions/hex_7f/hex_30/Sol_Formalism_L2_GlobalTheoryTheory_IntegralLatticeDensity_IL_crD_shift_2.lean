-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.crD_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:49:19.926067+00:00
-- url     : https://prove2.me/submissions/44915cd2-9b61-4570-9db9-b49d050b12f7

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Theorems.hex_fd.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_crD_U
import Theorems.hex_7b.hex_10.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_crD_smul
import Theorems.hex_45.hex_32.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_aU_eig
import Theorems.hex_a7.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_al_mul_conj
import Theorems.hex_e6.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_smul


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
    (hG : G ∈ ThSp D T La₁) {y : VC D N N'} (hy : y ∈ La₁) (x x' z : VC D N N') :
    crD T (trm T G x) (trm T G x') (z + y) =
      ep T x y * starRingEnd ℂ (ep T x' y) * crD T (trm T G x) (trm T G x') z := by
  rw [← crD_U]
  have hx : ∀ u : VC D N N', (fun w => al D T y * U D T y (trm T G u) w) =
      fun w => ep T u y * trm T G u w := by
    intro u; funext w
    show al D T y * U D T y (fun z => al D T u * U D T u G z) w = ep T u y * (al D T u * U D T u G w)
    rw [U_smul, ← mul_assoc, mul_comm (al D T y), mul_assoc, aU_eig T hG hy]
    ring
  have h := crD_smul T (al D T y) (al D T y) (U D T y (trm T G x)) (U D T y (trm T G x')) z
  rw [hx x, hx x', al_mul_conj, one_mul, crD_smul] at h
  exact h.symm
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
