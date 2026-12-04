-- Prove2me | solution 1 for Formalism.L2.Ker.lc_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:18:53.079921+00:00
-- url     : https://prove2.me/submissions/f5d5f431-e381-483b-acdb-86550d5abbe8

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Theorems.hex_04.hex_5d.Thm_Formalism_L2_Ker_nmJ_fockF
import Theorems.hex_1e.hex_4e.Thm_Formalism_L2_Ker_nm_br_fockF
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
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
namespace Formalism.L2.Ker
theorem _root_.solution (F : MvPolynomial (Fin N × Fin N) ℂ) (hF : F ∈ nablaSq ℂ N l) (v : MvPolynomial (Fin n × Fin n) ℂ)
    (hv : v ∈ nablaSq ℂ n s) :
    fockF (brOne ℂ hN l s F) v * (bFac (fun _ : Unit => nmB hN l s) : ℂ) =
      (((cBr hN l s : ℤ) : ℂ) * kapBr ℂ hN l s) * fockF F (nmJ hN l (nmB hN l s) v) := by
  rw [nm_br_fockF hN l s F v hv, fischerInner_eq_star F (raiseOne hN (nmB hN l s) v), ← nmJ_fockF hN l _ v F hF,
    ← fischerInner_eq_star]
end Formalism.L2.Ker
