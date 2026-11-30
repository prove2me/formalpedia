-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.twist_dualZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:14:57.685626+00:00
-- url     : https://prove2.me/submissions/ca5fdd71-66c0-4a92-aadc-38c3037076f9

import Definitions.hex_d7.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MapIntRatComplex
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Theorems.hex_7a.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sgNat_anti
import Theorems.hex_00.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_twist_dualQ
import Theorems.hex_e2.hex_f5.Thm_Formalism_GradedWeylDivisibility_dualWeylIntRat
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_e7.hex_e0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_map_dpowR
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {n : ℕ} (lt : DomWeight (n + 1)) (sg : DomWeight n) (h0 : lt.w (Fin.last n) = 0)
    (hI : Interlace lt sg) (q : MvPolynomial (Fin n × Fin n) ℤ) (hq : q ∈ dualWeyl ℤ n n sg.natW) :
    dpowR ℤ n sg.detShift.toNat * q ∈ dualWeyl ℤ n n (sgNat sg) := by
  rw [Formalism.GradedWeylDivisibility.dualWeylIntRat, map_mul, map_dpowR]
  exact Formalism.GradedWeylDivisibility.weylLeDual ℚ n n le_rfl _ (sgNat_anti lt sg h0 hI)
    (twist_dualQ lt sg h0 hI _ (Formalism.GradedWeylDivisibility.dualWeylMap ℤ ℚ _ n n _ q hq))
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
