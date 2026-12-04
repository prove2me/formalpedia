-- Prove2me | solution 1 for Formalism.L2.Ker.lc_den_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:14:20.832235+00:00
-- url     : https://prove2.me/submissions/6d0a2023-0875-46ac-aeb8-130288bbb489

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Theorems.hex_0b.hex_ab.Thm_Formalism_GradedWeylDivisibility_fockPos
import Theorems.hex_c9.hex_65.Thm_Formalism_L2_Ker_lm_extremal_ne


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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N n : ℕ} (hN : N = n + 1) (l : ι → DomWeight N) (s : ι → DomWeight n)
namespace Formalism.L2.Ker
theorem _root_.solution {k : ℕ} (m : ι → DomWeight k) : 0 < ∏ τ, (fockF (extremal ℂ k (m τ)) (extremal ℂ k (m τ))).re :=
  Finset.prod_pos fun τ _ => (fockPos _ _ (lm_extremal_ne (K := ℂ) (m τ))).1
end Formalism.L2.Ker
