-- Prove2me | solution 1 for GlobalTheory.TateLimit.finite_h2_padic_representation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:50:15.004505+00:00
-- url     : https://prove2.me/submissions/e4c0df1a-7e6a-42ff-9364-a220ab0bc6bf

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_54.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DecompositionGroupMulEquivLocalGaloisCyclotomicStatement
import Definitions.hex_8e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionGroupCyclotomicCharacterZpowNStatement
import Definitions.hex_59.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntLengthEqOfCardQuotientEqCardSubmoduleStatement
import Definitions.hex_e6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTorsionFreeOfCardQuotientPowStatement
import Definitions.hex_77.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntModuleFiniteOfSeparatedOfFiniteQuotientAStatement
import Definitions.hex_be.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QzTorsionZmodEmbeddingStatement
import Definitions.hex_64.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoboundaryOfSubsingletonContCohomologyThreStatement
import Definitions.hex_aa.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCardStatement
import Definitions.hex_cd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContCohomologyTransportMulEquivStatement
import Definitions.hex_4a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTwoCocycleEqPowSmulOfReductionCoboundaryStatement
import Definitions.hex_35.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModLThreeCocycleConditionStatement
import Definitions.hex_aa.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisibleStatement
import Definitions.hex_39.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sha1TorsionLevelFiltrationStatement
import Definitions.hex_6b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCardCokerKerPadicModPowStatement
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Theorems.hex_53.hex_35.Thm_GlobalTheory_TateLimit_reduction_h2_eq_zero_iff
import Theorems.hex_f4.hex_e8.Thm_GlobalTheory_TateLimit_reduction_h2_surjective
import Theorems.hex_b0.hex_8e.Thm_GlobalTheory_TateLimit_card_quot_lpow
import Theorems.hex_63.hex_50.Thm_GlobalTheory_T_padicInt_module_finite_of_separated
import Theorems.hex_60.hex_52.Thm_GlobalTheory_T_padic_coboundary_of_divisible
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open GlobalTheory GlobalTheory.TateLimit
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
namespace GlobalTheory.TateLimit
theorem _root_.solution [ContinuousMul Γ] (ρ : Representation ℤ_[l] Γ ℤ_[l]) (hρ : ContAction ρ)
    (ρr : ∀ r, Representation (ZMod (l ^ r)) Γ (ZMod (l ^ r)))
    (h : ∀ r g x, PadicInt.toZModPow r (ρ g x) = ρr r g (PadicInt.toZModPow r x))
    (h1 : ∀ r, 0 < r → Finite (H1 (ρr r))) (h2 : Finite (H2 (ρr 1)))
    (h3 : Subsingleton (Hn (ρr 1) 3)) : Module.Finite ℤ_[l] (H2 ρ) := by
  refine GlobalTheory.T.padicInt_module_finite_of_separated l _ ?_ fun x hx => ?_
  · refine Nat.finite_of_card_ne_zero ?_
    rw [card_quot_lpow 1 _ (reduction_h2_surjective ρ hρ ρr h h3 1) (reduction_h2_eq_zero_iff ρ hρ 1 _ (h 1))]
    exact Nat.card_pos.ne'
  · induction x using Submodule.Quotient.induction_on with
    | H z =>
      rw [Submodule.Quotient.mk_eq_zero]
      refine GlobalTheory.T.padic_coboundary_of_divisible l Γ ρ ρr h h1 z.1 z.2 fun r => ?_
      obtain ⟨y, hy⟩ := hx r
      induction y using Submodule.Quotient.induction_on with
      | H w =>
        rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at hy
        exact ⟨w.1, w.2, hy⟩
end GlobalTheory.TateLimit
