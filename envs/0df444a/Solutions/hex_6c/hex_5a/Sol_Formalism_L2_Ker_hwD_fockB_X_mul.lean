-- Prove2me | solution 1 for Formalism.L2.Ker.hwD_fockB_X_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:07:13.878524+00:00
-- url     : https://prove2.me/submissions/5db966ad-95be-4705-a020-13cce867695a

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Theorems.hex_aa.hex_95.Thm_Formalism_L2_Ker_fockB_monomial_left
import Theorems.hex_cd.hex_03.Thm_Formalism_L2_Ker_hwD_mfact_add_single
import Theorems.hex_70.hex_8b.Thm_Formalism_L2_Ker_hwD_fockB_add_left
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {σ : Type}
namespace Formalism.L2.Ker
theorem _root_.solution (i : σ) (f g : MvPolynomial σ K) : fockB (X i * f) g = fockB f (pderiv i g) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    have h : X i * monomial m a = monomial (m + Finsupp.single i 1) a := by
      rw [mul_comm, X, monomial_mul, mul_one]
    rw [h, fockB_monomial_left, fockB_monomial_left, coeff_pderiv, hwD_mfact_add_single]
    push_cast
    ring
  | add p q hp hq =>
    rw [mul_add, hwD_fockB_add_left, hp, hq, hwD_fockB_add_left]
end Formalism.L2.Ker
