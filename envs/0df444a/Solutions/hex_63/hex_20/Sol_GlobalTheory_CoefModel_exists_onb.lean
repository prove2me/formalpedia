-- Prove2me | solution 1 for GlobalTheory.CoefModel.exists_onb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:24:57.555341+00:00
-- url     : https://prove2.me/submissions/7cbd4e25-3123-480a-b44c-813b8ef71f4c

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
import Theorems.hex_f6.hex_73.Thm_Formalism_L2_DIV_ps_factor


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
theorem _root_.solution {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    ∃ B : GL (Fin n) ℂ, (B : Matrix (Fin n) (Fin n) ℂ)ᴴ * G * B = 1 := by
  obtain ⟨B, hB, e⟩ := ps_factor hG
  have hB' : IsUnit (Bᴴ).det := by rw [Matrix.det_conjTranspose]; exact hB.star
  refine ⟨(Matrix.nonsingInvUnit _ hB')⁻¹, ?_⟩
  show ((Bᴴ)⁻¹)ᴴ * G * (Bᴴ)⁻¹ = 1
  rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose, e, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hB, Matrix.one_mul, Matrix.mul_nonsing_inv _ hB']
end GlobalTheory.CoefModel
