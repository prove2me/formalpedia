-- Prove2me | solution 1 for Formalism.L2.Ker.lc_isoR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:14:23.008662+00:00
-- url     : https://prove2.me/submissions/9d5c0a66-4a88-4910-98b9-ce2b58954783

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Theorems.hex_f2.hex_c8.Thm_Formalism_L2_Ker_fock_pairing_normalized_isometry
import Theorems.hex_0b.hex_ab.Thm_Formalism_GradedWeylDivisibility_fockPos
import Theorems.hex_c9.hex_65.Thm_Formalism_L2_Ker_lm_extremal_ne
import Theorems.hex_34.hex_aa.Thm_Formalism_L2_Ker_nm_fockF_self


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
theorem _root_.solution (p q : MvPolynomial (Fin n × Fin n) ℂ) (hp : p ∈ nablaSq ℂ n s) (hq : q ∈ nablaSq ℂ n s) :
    fockF (nmJ hN l (nmB hN l s) p) (nmJ hN l (nmB hN l s) q) = (lcB hN l s : ℂ) * fockF p q := by
  have h := fock_pairing_normalized_isometry hN l s (nmB hN l s) p q hp hq
  have hs : (((fockF (extremal ℂ n s) (extremal ℂ n s)).re : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (fockPos _ _ (lm_extremal_ne (K := ℂ) s)).1.ne'
  rw [nm_fockF_self (extremal ℂ n s), nm_fockF_self (nmJ hN l (nmB hN l s) (extremal ℂ n s))] at h
  unfold lcB
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff hs, h]
end Formalism.L2.Ker
