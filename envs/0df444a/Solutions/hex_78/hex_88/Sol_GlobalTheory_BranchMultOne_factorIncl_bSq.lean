-- Prove2me | solution 1 for GlobalTheory.BranchMultOne.factorIncl_bSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:25:23.08975+00:00
-- url     : https://prove2.me/submissions/068f9d1e-2dea-4fcf-9f03-d932685a8b9b

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BranchesAlongOfIrreducible
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_8e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqSmulBrStdOfEquivariant
import Theorems.hex_aa.hex_3e.Thm_GlobalTheory_BranchMultOne_factorIncl_coe
import Theorems.hex_c6.hex_34.Thm_Formalism_L2_DIV_bVV_coe
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.BranchMultOne
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.BranchMultOne
theorem _root_.solution {n : ℕ} (lam : ι → DomWeight n) (τ₀ : ι) (i : VVIdx lam) (k) :
    factorIncl lam τ₀ i (bSq (lam τ₀) k) = bVV ℂ lam (Function.update i τ₀ k) := by
  apply Subtype.ext
  rw [factorIncl_coe, bSq_coe, bVV_coe, bVVfun]
  congr 1
  funext τ
  exact (Function.apply_update (fun τ k => ssB ℂ (lam τ).natW k) i τ₀ k τ).symm
end GlobalTheory.BranchMultOne
