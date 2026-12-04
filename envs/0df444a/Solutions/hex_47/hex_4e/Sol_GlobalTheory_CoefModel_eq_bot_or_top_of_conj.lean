-- Prove2me | solution 1 for GlobalTheory.CoefModel.eq_bot_or_top_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:24:47.77587+00:00
-- url     : https://prove2.me/submissions/e54f7dac-26d5-41e7-b5da-08e3300d05fa

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsInfFamFamily
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NegBaseElementImNegBaseEmbedding
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CoefModel
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.CoefModel
theorem _root_.solution {Γ W : Type} [Group Γ] [AddCommGroup W] [Module ℂ W] (ρ : Γ →* Module.End ℂ W)
    (S T : Γ → Prop) (B : Γ) (hS : ∀ U : Submodule ℂ W, (∀ g, S g → ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hT : ∀ g, S g → T (B * g * B⁻¹)) (U : Submodule ℂ W) (hU : ∀ g, T g → ∀ x ∈ U, ρ g x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  have hinv : ∀ x, ρ B (ρ B⁻¹ x) = x := fun x => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have h := hS (U.comap (ρ B)) fun g hg x hx => by
    have h1 := hU _ (hT g hg) _ hx
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul] at h1
    exact h1
  rcases h with h | h
  · left
    rw [eq_bot_iff]
    intro x hx
    have : ρ B⁻¹ x ∈ U.comap (ρ B) := by rw [Submodule.mem_comap, hinv]; exact hx
    rw [h, Submodule.mem_bot] at this
    rw [← hinv x, this, map_zero]
    exact zero_mem _
  · right
    rw [eq_top_iff]
    intro x _
    have : ρ B⁻¹ x ∈ U.comap (ρ B) := by rw [h]; trivial
    rwa [Submodule.mem_comap, hinv] at this
end GlobalTheory.CoefModel
