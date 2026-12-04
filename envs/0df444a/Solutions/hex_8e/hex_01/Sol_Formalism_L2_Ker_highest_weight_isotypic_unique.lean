-- Prove2me | solution 1 for Formalism.L2.Ker.highest_weight_isotypic_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T12:10:39.271155+00:00
-- url     : https://prove2.me/submissions/6e846ca1-271e-4dff-9b26-03f9d43819a3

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
import Theorems.hex_2b.hex_42.Thm_Formalism_L2_Ker_hwA_mult_one
import Theorems.hex_42.hex_e9.Thm_Formalism_L2_Ker_hwB_xi
import Theorems.hex_1d.hex_a7.Thm_Formalism_L2_Ker_hwB_pOne
import Theorems.hex_4c.hex_54.Thm_Formalism_L2_Ker_hwC_ioHw_of_single
import Theorems.hex_3e.hex_18.Thm_Formalism_L2_Ker_hwC_single_of
import Theorems.hex_fc.hex_13.Thm_Formalism_L2_Ker_hwD_riesz
import Theorems.hex_c4.hex_37.Thm_Formalism_L2_Ker_hwD_hw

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
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
namespace Formalism.L2.Ker
theorem _root_.solution {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
    (lam : ι → DomWeight N) (sg : ι → DomWeight n) : IoHw hN lam sg K :=
  hwC_ioHw_of_single hN lam sg fun hI hS τ =>
    hwC_single_of hN (lam τ) (sg τ) (hI τ) (hS τ)
      (fun v hv x hx hwv hwx hne => hwA_mult_one hN (lam τ) (sg τ) v x hv hwv hx hwx hne)
      (hwD_riesz (lam τ))
      (fun p v hp hv h => hwD_hw hN (lam τ) (sg τ) p v hp hv h)
      (hwB_pOne hN (lam τ) (sg τ))
      (hwB_xi hN (lam τ) (sg τ) (hI τ) (hS τ))
end Formalism.L2.Ker
