-- Prove2me | solution 1 for Formalism.L2.Ker.lc_nfAll_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:08:19.656005+00:00
-- url     : https://prove2.me/submissions/f32962dd-ad9f-4d03-9774-915173f8396f

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Theorems.hex_49.hex_8d.Thm_Formalism_L2_Ker_fockF_smul_smul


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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N n : ℕ} (hN : N = n + 1) (l : ι → DomWeight N) (s : ι → DomWeight n)
namespace Formalism.L2.Ker
theorem _root_.solution {k : ℕ} (m : ι → DomWeight k) (c : ℂ) (q : MvPolynomial (ι × Fin k × Fin k) ℂ) :
    Formalism.MainNotions.product_first_zeroth_parts.nfAll m (c • q) (c • q) = (c * star c) * Formalism.MainNotions.product_first_zeroth_parts.nfAll m q q := by
  unfold Formalism.MainNotions.product_first_zeroth_parts.nfAll
  rw [fockF_smul_smul, mul_div_assoc]
end Formalism.L2.Ker
