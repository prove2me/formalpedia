-- Prove2me | solution 1 for Formalism.L2.Ker.brStd_xiTen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:57:29.877206+00:00
-- url     : https://prove2.me/submissions/4834fbc3-3f5f-463d-a9c4-6d6a8b5b7c1b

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
import Theorems.hex_7b.hex_a4.Thm_Formalism_L2_Ker_lb_proj_unique
import Theorems.hex_66.hex_66.Thm_Formalism_L2_Ker_branchingProjection_xiTensor
import Theorems.hex_95.hex_0e.Thm_Formalism_L2_Ker_hTen_mem
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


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
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1)
namespace Formalism.L2.Ker
theorem _root_.solution [CharZero K] (lam : ι → DomWeight N) (sg : ι → DomWeight n) (hI : InterlaceAll hN lam sg)
    (hS : SameShiftAll lam sg) :
    ((brStd hN lam sg ⟨xiTen hN K lam sg, xiTen_mem hN lam sg hI hS⟩ : VV K sg) : Pol K ι n) =
      brConst hN K lam sg • hTen K sg := by
  have h1 : brStd hN lam sg ⟨xiTen hN K lam sg, xiTen_mem hN lam sg hI hS⟩ = brStdP hN lam sg (xiTen hN K lam sg) := rfl
  rw [h1, branchingProjection_xiTensor hN lam sg hI hS, Submodule.coe_smul,
    lb_proj_unique sg (hTen K sg) (hTen K sg) (hTen_mem sg) fun v _ => rfl]
end Formalism.L2.Ker
