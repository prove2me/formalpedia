-- Prove2me | solution 1 for Formalism.L2.Ker.lc_fockF_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:22:32.709098+00:00
-- url     : https://prove2.me/submissions/7294e756-5395-4ef4-8583-003acac654a7

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Theorems.hex_c4.hex_1b.Thm_Formalism_L2_Ker_nm_fockF_zero_left
import Theorems.hex_a3.hex_11.Thm_Formalism_REAL_fischerInner_eq_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
open Formalism.BranchingDeterminantCap
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.Ker
theorem _root_.solution {σ : Type} (f : MvPolynomial σ ℂ) : fockF f 0 = 0 := by
  rw [fischerInner_eq_star, nm_fockF_zero_left, star_zero]
end Formalism.L2.Ker
