-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalIntegral_semilocal_le_ea2960a12d5b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T17:25:14.78827+00:00
-- url     : https://prove2.me/submissions/1642e3df-38bc-47d8-a3ab-1bc5cee6b18e

import Mathlib
import Definitions.hex_ac.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsSemilocalIntegral
import Definitions.hex_a6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsValuativeCentre
import Definitions.hex_8e.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PContractRelDimLe
import Definitions.hex_26.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PPFContracted
import Definitions.hex_fc.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PPFContractedDim
import Definitions.hex_52.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PExistsForm
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_06.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalIntegral
import Theorems.hex_d1.hex_70.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalIntegral_exists_relDim_eq_int_adcb32159101
import Theorems.hex_88.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalIntegral_relDim_lt_of_lt_7832e8c64fa7
import Theorems.hex_00.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalIntegral_contract_le_061fb5b3ca5f
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_19.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ContractRelDimLe_proof_46b509c2b5c3
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_be.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_natCast_withBot_withTop_eb5b1b957aeb
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FieldNumbers
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.FieldNumbers.SemilocalIntegral
variable {F : Type u} [Field F] {K K' : Type} [Fintype K] [DecidableEq K] [Fintype K']
  [DecidableEq K'] {j : K ↪ K'} {ι' : K' → Type} [∀ k, Fintype (ι' k)]
namespace GroundTheory.Heights₂.Heights.FieldNumbers.SemilocalIntegral
theorem _root_.solution (hC : ValuativeCentre.Statement.{u}) {P' : Ideal (MRing ι' F)} [P'.IsPrime]
    (hP' : IsMultiProjPrime P') {n : ℕ} (hP'n : relDim P' = (n + 1 : ℕ))
    (hPn : relDim (contractPrime j P') = (n + 1 : ℕ)) {W : Ideal (MRing (fun k => ι' (j k)) F)}
    (hW : IsMultiProjPrime W) (hWn : relDim W = (n : ℕ)) (hPW : contractPrime j P' ≤ W)
    (R : ValuationSubring (FractionRing (MRing ι' F ⧸ P')))
    (hR : ∀ a ∈ degZeroLoc (contractPrime j P') {W}, contractFracMap j P' a ∈ R) :
    ∀ x ∈ degZeroLoc P' (fibrePrimes j P' W), x ∈ R := by
  have hF : ∀ c : F, algebraMap F (FractionRing (MRing ι' F ⧸ P')) c ∈ R := fun c => by
    rw [← (contractFracMap j P').commutes c]
    exact hR _ (Subalgebra.algebraMap_mem _ c)
  obtain ⟨y, hy, hP'y, hcen⟩ := hC F K' ι' P' hP' R hF
  have hle := contract_le hPW R hR hy hP'y hcen
  have := hy.isPrime
  have := hW.isPrime
  have hcases : contractPrime j y = contractPrime j P' ∨ contractPrime j y = W := by
    by_contra hne
    push Not at hne
    have d1 : relDim (contractPrime j y) < relDim (contractPrime j P') :=
      relDim_lt_of_lt (lt_of_le_of_ne (Ideal.comap_mono hP'y) hne.1.symm)
    have d2 : relDim W < relDim (contractPrime j y) := relDim_lt_of_lt (lt_of_le_of_ne hle hne.2)
    obtain ⟨d, hd⟩ := exists_relDim_eq_int (contractPrime j y)
    rw [hd, hPn, PFContracted.natCast_withBot_withTop] at d1
    rw [hd, hWn, PFContracted.natCast_withBot_withTop] at d2
    have e1 := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp d1)
    have e2 := WithTop.coe_lt_coe.mp (WithBot.coe_lt_coe.mp d2)
    push_cast at e1
    omega
  have havoid : ∀ g, g ∉ P' → (∀ W' ∈ fibrePrimes j P' W, g ∉ W') → g ∉ y := by
    rcases hcases with h | h
    · have hyP' : y = P' := by
        by_contra hne
        have d1 := relDim_lt_of_lt (lt_of_le_of_ne hP'y (Ne.symm hne))
        have d2 := ContractRelDimLe.proof F K K' j ι' y hy
        rw [h, hPn, ← hP'n] at d2
        exact lt_irrefl _ (lt_of_lt_of_le d1 d2)
      exact fun g hg _ => hyP' ▸ hg
    · exact fun g _ hgW => hgW y ⟨hy, hP'y, h⟩
  intro x hx
  unfold degZeroLoc at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, f, g, hf, hg, hgP, hgW, rfl⟩ := hx
    exact (hcen b f g hf hg (havoid g hgP hgW)).1
  | algebraMap c => exact hF c
  | add a a' _ _ ha ha' => exact R.add_mem _ _ ha ha'
  | mul a a' _ _ ha ha' => exact R.mul_mem _ _ ha ha'
end GroundTheory.Heights₂.Heights.FieldNumbers.SemilocalIntegral
