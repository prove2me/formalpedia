-- Prove2me | solution 1 for GlobalTheory.QPl.Model.w_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:41:41.084484+00:00
-- url     : https://prove2.me/submissions/0dab3a42-ccd8-4a9d-812c-daa67374b2ae

import Mathlib
import Definitions.hex_e3.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsOneComb
import Definitions.hex_77.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDblClosed
import Definitions.hex_ec.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDoubleStep
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
import Definitions.hex_4e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEmbXMul
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeSupportAndFourierRelation
import Definitions.hex_07.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonarchimedeanLocalFieldSecondCountableT2Space
import Definitions.hex_71.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulLeftInvariantVolGL
import Definitions.hex_a0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTwistHeckeCharacters
import Definitions.hex_52.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCOPrXCgrp
import Definitions.hex_7b.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsDoubleDescentRanksOneThreeFive
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_32.hex_81.Thm_GlobalTheory_PrCompactOpen_isCO_prX_Cgrp
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod ValuativeRel
open GlobalTheory.PosOne (toOne Covers)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QPl GlobalTheory.QPl.Model
variable {D : D7}
namespace GlobalTheory.QPl.Model
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {σ : ℕ} {S : Dbl2 ψ σ} (Q : QStep S) (γ : Q.A₁) (β : Q.A₂) :
    Q.w₁ γ ≠ 0 ∧ Q.w₂ β ≠ 0 := by
  have key : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (m : Measure (GL Y Q.k)), m.IsHaarMeasure → ∀ C : Subgroup (GL Y Q.k),
      IsCO C → (((m C).toReal⁻¹ : ℝ) : ℂ) ≠ 0 := fun {Y} _ _ m hm C hC =>
    Complex.ofReal_ne_zero.2 (inv_ne_zero (ENNReal.toReal_ne_zero.2
      ⟨hC.1.measure_ne_zero m ⟨1, C.one_mem⟩, hC.2.measure_lt_top.ne⟩))
  exact ⟨key _ Q.haar₁ _ (GlobalTheory.PrCompactOpen.isCO_prX_Cgrp _ _ _ _ Q.co₁ _).1,
    key _ Q.haar₂ _ (GlobalTheory.PrCompactOpen.isCO_prX_Cgrp _ _ _ _ Q.co₂ _).1⟩
end GlobalTheory.QPl.Model
