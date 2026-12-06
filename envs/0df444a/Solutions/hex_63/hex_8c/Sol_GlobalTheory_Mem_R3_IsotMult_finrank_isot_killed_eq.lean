-- Prove2me | solution 1 for GlobalTheory.Mem.R3.IsotMult.finrank_isot_killed_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:21:38.043056+00:00
-- url     : https://prove2.me/submissions/9155d9b9-1e13-4c2e-9565-041ba7fa89e2

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignAtBasePlaceEqEmbedding
import Definitions.hex_c0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockFrameConjugationIdentity
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKilledEqOfEqualMultiplicitiesStatement
import Definitions.hex_dc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModelsMultiplicityEqual
import Definitions.hex_73.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotypicSumInfGroupAlgebraKilledEqBotStatement
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyIsoOfEquivariantHomIntoIsotypicSumStatement
import Definitions.hex_c9.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RankEquivariantHomsIntoIsotypicSumOfIsoStatement
import Definitions.hex_be.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteTypeIsotypicPartEqISupEquivariantHomsFrameStatement
import Definitions.hex_80.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotypicSumEqOfFramesInnerConjStatement
import Definitions.hex_2d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleFiniteTypeFrameOfCuspMapStatement
import Definitions.hex_02.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RankIsotypicConjTypeEqConjModelStatement
import Definitions.hex_86.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankBaseRowsIsotypicEqGoodFormsIsotypic
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_90.Thm_GlobalTheory_RepCount_apply_mem_irrSum
import Theorems.hex_96.hex_74.Thm_GlobalTheory_T_finrank_killed_eq_of_equal_multiplicities
import Theorems.hex_ba.hex_43.Thm_GlobalTheory_T_isotypicSum_inf_groupAlgebraKilled_eq_bot
import Theorems.hex_5b.hex_ac.Thm_GlobalTheory_T_nonempty_iso_of_equivariantHom_into_isotypicSum
import Theorems.hex_be.hex_f2.Thm_GlobalTheory_T_rank_equivariantHomsInto_isotypicSum_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.IsotMult
namespace GlobalTheory.Mem.R3.IsotMult
theorem _root_.solution : ∀ (H : Type) [Group H] [TopologicalSpace H] (S0 X Y : Type) [AddCommGroup S0] [Module ℂ S0] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] (σ0 : Representation ℂ H S0) (ρ : Representation ℂ H X) (ρ' : Representation ℂ H Y) (C : Submodule ℂ X) (C' : Submodule ℂ Y) (I : Set (MonoidAlgebra ℂ H)), σ0.IsIrreducible → (killed σ0 I ≠ ⊥ → (homInto σ0 ρ C ≠ ⊥ ∨ homInto σ0 ρ' C' ≠ ⊥) → GlobalTheory.PRep.IsAdmissible σ0) → (killed σ0 I ≠ ⊥ → GlobalTheory.PRep.IsAdmissible σ0 → Module.rank ℂ (homInto σ0 ρ C) = Module.rank ℂ (homInto σ0 ρ' C')) → (∀ x ∈ killed ρ I, IsOpen {g : H | ρ g x = x}) → (∀ y ∈ killed ρ' I, IsOpen {g : H | ρ' g y = y}) → FiniteDimensional ℂ ((⨆ f ∈ homInto σ0 ρ C, LinearMap.range f) ⊓ killed ρ I : Submodule ℂ X) → FiniteDimensional ℂ ((⨆ f ∈ homInto σ0 ρ' C', LinearMap.range f) ⊓ killed ρ' I : Submodule ℂ Y) → Module.finrank ℂ ((⨆ f ∈ homInto σ0 ρ C, LinearMap.range f) ⊓ killed ρ I : Submodule ℂ X) = Module.finrank ℂ ((⨆ f ∈ homInto σ0 ρ' C', LinearMap.range f) ⊓ killed ρ' I : Submodule ℂ Y) := by
  intro H _ _ S0 X Y _ _ _ _ _ _ σ0 ρ ρ' C C' I hirr hadm hrank ho ho' f f'
  classical
  have hbot : ∀ {Z : Type} [AddCommGroup Z] [Module ℂ Z] (τ : Representation ℂ H Z) (B : Submodule ℂ Z),
      homInto σ0 τ B = ⊥ → (⨆ g ∈ homInto σ0 τ B, LinearMap.range g) = ⊥ := by
    intro Z _ _ τ B h
    refine iSup₂_eq_bot.2 fun g hg => ?_
    rw [h, Submodule.mem_bot] at hg
    rw [hg, LinearMap.range_zero]
  by_cases hk : killed σ0 I = ⊥
  · rw [GlobalTheory.T.isotypicSum_inf_groupAlgebraKilled_eq_bot _ _ _ σ0 ρ C I hirr hk, GlobalTheory.T.isotypicSum_inf_groupAlgebraKilled_eq_bot _ _ _ σ0 ρ' C' I hirr hk,
      finrank_bot, finrank_bot]
  by_cases h0 : homInto σ0 ρ C = ⊥ ∧ homInto σ0 ρ' C' = ⊥
  · rw [hbot ρ C h0.1, hbot ρ' C' h0.2, bot_inf_eq, bot_inf_eq, finrank_bot, finrank_bot]
  have hadm0 := hadm hk (not_and_or.1 h0)
  have hr := hrank hk hadm0
  have hdec : ∀ {Z : Type} [AddCommGroup Z] [Module ℂ Z] (τ : Representation ℂ H Z) (B : Submodule ℂ Z),
      IsDecomp τ (⨆ g ∈ homInto σ0 τ B, LinearMap.range g) := by
    intro Z _ _ τ B x hx _
    refine (iSup₂_le (fun g hg => ?_) : (⨆ g ∈ homInto σ0 τ B, LinearMap.range g) ≤ irrSum τ _) hx
    rintro _ ⟨s, rfl⟩
    exact GlobalTheory.RepCount.apply_mem_irrSum hirr hadm0
      ⟨fun t => (le_iSup₂_of_le g hg le_rfl : LinearMap.range g ≤ _) ⟨t, rfl⟩, hg.2⟩ s
  refine GlobalTheory.T.finrank_killed_eq_of_equal_multiplicities H X Y ρ ρ' _ _ I (hdec ρ C) (hdec ρ' C') ?_ ho ho' f f'
  intro W _ _ σ hσ _ _
  by_cases hz : homInto σ ρ (⨆ g ∈ homInto σ0 ρ C, LinearMap.range g) = ⊥ ∧
      homInto σ ρ' (⨆ g ∈ homInto σ0 ρ' C', LinearMap.range g) = ⊥
  · rw [hz.1, hz.2, rank_bot, rank_bot]
  have he : Nonempty (σ.asModule ≃ₗ[MonoidAlgebra ℂ H] σ0.asModule) := by
    rcases not_and_or.1 hz with h | h
    · obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      exact GlobalTheory.T.nonempty_iso_of_equivariantHom_into_isotypicSum _ _ _ _ σ0 σ ρ C hirr hσ g hg hg0
    · obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      exact GlobalTheory.T.nonempty_iso_of_equivariantHom_into_isotypicSum _ _ _ _ σ0 σ ρ' C' hirr hσ g hg hg0
  rw [GlobalTheory.T.rank_equivariantHomsInto_isotypicSum_of_iso _ _ _ _ σ0 σ ρ C he, GlobalTheory.T.rank_equivariantHomsInto_isotypicSum_of_iso _ _ _ _ σ0 σ ρ' C' he]
  exact hr
end GlobalTheory.Mem.R3.IsotMult
