-- Prove2me | solution 1 for GlobalTheory.BrCompare.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:06:44.219636+00:00
-- url     : https://prove2.me/submissions/84538d68-9ac4-469a-9960-e939a73e9314

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientS
import Definitions.hex_cb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsBasisAtBlock
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeOfHighestVectorRowOperatorStableStatement
import Definitions.hex_9f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastRowTopComponentDualWeylEqMonomialMulStatement
import Definitions.hex_f2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorsInDualWeylModuleStatement
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylSpannedByInterlacingStatement
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLastZeroInclusionStatement
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPairingLastRowMonomialReadsCoefficientStatement
import Definitions.hex_4e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProductStatement
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Theorems.hex_a2.hex_b2.Thm_GlobalTheory_BrCompare_pTilde_eq
import Theorems.hex_bf.hex_d2.Thm_GlobalTheory_BrCompare_interlace_iff
import Theorems.hex_32.hex_c0.Thm_GlobalTheory_BrCompare_sameShift_iff
import Theorems.hex_31.hex_77.Thm_GlobalTheory_BrCompare_extLat_eq
import Theorems.hex_32.hex_64.Thm_GlobalTheory_BrCompare_brIntegral_iff_at
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_BrCompare_brIntegral_of_at
import Theorems.hex_c2.hex_f4.Thm_GlobalTheory_BrCompare_at_of_rank_one
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_af.hex_eb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InterlacingEquivariance_interlace_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
noncomputable section
open GlobalTheory GlobalTheory.BrCompare
open GlobalTheory.IndefiniteRowSideFullHecke Formalism.L2.Col Formalism.L2.Col.Br GlobalTheory.BranchFormula NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.BrCompare
theorem _root_.solution :
    ((∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (N n : ℕ) (hN : N = n + 1)
      (lam : ι → DomWeight N) (sg : ι → DomWeight n), BrIntegral K hN lam sg) ↔ InterlacingNumerators.PTildeIntegral) ∧
    (∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (n : ℕ)
      (lam : ι → DomWeight (n + 1)) (sg : ι → DomWeight n),
      (PTildeAt K lam sg → BrIntegral K rfl lam sg) ∧
      ((n = 0 → ∀ τ, (lam τ).w (Fin.last n) = 0) → (BrIntegral K rfl lam sg ↔ PTildeAt K lam sg)) ∧
      (∀ τ, Br.Interlace rfl (lam τ) (sg τ) ↔ InterlacingNumerators.Interlace (lam τ) (sg τ)) ∧
      (∀ τ, SameShift (lam τ) (sg τ) ↔ InterlacingNumerators.EqualLast (lam τ) (sg τ) ∧ (n = 0 → (lam τ).w (Fin.last n) = 0)) ∧
      (∀ (M : Submodule (𝓞 K) (Fin n → K)) (t : K), InterlacingNumerators.extLat M t = sumLat rfl M t) ∧
      ((∀ τ, InterlacingNumerators.Interlace (lam τ) (sg τ)) → (∀ τ, InterlacingNumerators.EqualLast (lam τ) (sg τ)) →
        ∀ t : ι → K, InterlacingNumerators.pTilde lam sg t = brAt rfl lam sg t)) := by
  refine ⟨⟨fun h K _ _ ι _ n lam sg => ?_, fun h K _ _ ι _ N n hN lam sg => ?_⟩,
    fun K _ _ ι _ n lam sg => ⟨brIntegral_of_at lam sg, brIntegral_iff_at lam sg, fun _ => interlace_iff _ _,
      fun _ => sameShift_iff _ _, extLat_eq, pTilde_eq⟩⟩
  · rcases n with _ | n
    · exact at_of_rank_one lam sg (h K ι _ _ rfl _ sg)
    · exact (brIntegral_iff_at lam sg (by omega)).1 (h K ι _ _ rfl lam sg)
  · subst hN
    exact brIntegral_of_at lam sg (h K ι n lam sg)
end GlobalTheory.BrCompare
