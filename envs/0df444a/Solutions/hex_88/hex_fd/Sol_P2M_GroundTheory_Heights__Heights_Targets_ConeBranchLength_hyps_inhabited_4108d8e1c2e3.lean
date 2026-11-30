-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ConeBranchLength_hyps_inhabited_4108d8e1c2e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:00:37.448459+00:00
-- url     : https://prove2.me/submissions/24319ec7-4069-496b-9d1a-0adeaa411c0f

import Mathlib
import Definitions.hex_c7.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivPushA
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_7f.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushMultComplex
import Definitions.hex_eb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsConeBranchLength
import Theorems.hex_5b.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Targets_span_Xc_mem_divSupp_1e7d6ee2c6d0
import Theorems.hex_e0.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Targets_lineBranch_branchesAt_31c740b2197d
import Theorems.hex_57.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Inter_Choice_hyps_inhabited_48e99e4ccda0
import Theorems.hex_c0.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_Inter_DegreeGeneric_hyps_inhabited_36d80aab7c4b
import Theorems.hex_c2.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Inter_R1_hyps_inhabited_bed2c6b07b11
import Theorems.hex_13.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_Swap_hyps_inhabited_30a7ad7515a0
import Theorems.hex_b4.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Inter_isArithVar_projLine_149b03129df9
import Theorems.hex_4b.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Inter_isMultiHomog_Xc_fc9bcb75d5ce
import Theorems.hex_0b.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Targets_DivPushMultComplex_hyps_inhabited_d7e8688bbae9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.Inter
namespace GroundTheory.Heights₂.Heights.Targets
namespace ConeBranchLength
theorem _root_.solution :
    ∃ (b : ℕ) (γ : Fin b → ConeBranch (⊥ : Ideal (MRing (PBlk 2))) (0 + Fintype.card Unit + 1) ptZeroOne)
      (ord : Fin b → ℕ),
      IsArithVar (⊥ : Ideal (MRing (PBlk 2))) (0 + 2) ∧ IsMultiHomog (Xc 2 0) (fun _ => 1) ∧
      Xc 2 0 ∉ (⊥ : Ideal (MRing (PBlk 2))) ∧
      (Ideal.span {Xc 2 0} : Ideal (MRing (PBlk 2))) ∈ divSupp ⊥ (Xc 2 0) ∧
      IsHorizontal (Ideal.span {Xc 2 0} : Ideal (MRing (PBlk 2))) ∧
      (Ideal.span {X ⟨(), 0⟩} : Ideal (MRingOver ℂ (PBlk 2))) ∈
        ((Ideal.span {Xc 2 0} : Ideal (MRing (PBlk 2))).map
          (MvPolynomial.map (Int.castRingHom ℂ))).minimalPrimes ∧
      ConeBranchesAt ⊥ (Xc 2 0) (Ideal.span {X ⟨(), 0⟩}) ptZeroOne γ ord :=
  ⟨1, fun _ => lineBranch, fun _ => 1, isArithVar_projLine, isMultiHomog_Xc 2 0,
    by rw [Submodule.mem_bot]; exact X_ne_zero _, span_Xc_mem_divSupp,
    DivPushMultComplex.hyps_inhabited.2.1, DivPushMultComplex.hyps_inhabited.2.2, lineBranch_branchesAt⟩
end ConeBranchLength
end GroundTheory.Heights₂.Heights.Targets
