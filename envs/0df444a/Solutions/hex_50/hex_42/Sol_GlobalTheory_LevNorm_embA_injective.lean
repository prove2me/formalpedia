-- Prove2me | solution 1 for GlobalTheory.LevNorm.embA_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-11T05:01:24.522173+00:00
-- url     : https://prove2.me/submissions/b985163c-93d1-4b2d-ad65-051091f2dbb7

import Mathlib
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Placed
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_f8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SettingNormaliser
import Definitions.hex_86.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselColumnFormCentralTranslation
import Definitions.hex_dd.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatchingTranslatesBottom
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_93.Thm_Formalism_FrobeniusOrbits_OrbitSg_emb_injective
import Theorems.hex_0d.hex_b7.Thm_Formalism_HermitianLattices_Ext_L3_BallD_emb_injective
import Theorems.hex_f0.hex_f6.Thm_Formalism_HermitianLattices_Ext_L3_StabilizerLattices_emb_injective
import Theorems.hex_9c.hex_54.Thm_Formalism_MainNotions_LocalModelPeriodLattices_emb_injective
import Theorems.hex_a7.hex_65.Thm_GlobalTheory_AdelicU_emb_injective
import Theorems.hex_f7.hex_0b.Thm_GlobalTheory_InverseHalfDifferent_emb_injective
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_injective
import Theorems.hex_f2.hex_e8.Thm_GlobalTheory_MixModel_OrthDec_emb_injective
import Theorems.hex_f5.hex_11.Thm_PIW_ENSpec_emb_injective
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MiTop GlobalTheory.SeeSaw GlobalTheory.Fam ValuativeRel IsLocalRing GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.LevNorm
open Formalism.BasicNotions.TH
namespace GlobalTheory.LevNorm
theorem _root_.solution {D : D7} {S S₀ A L : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (o : OrthDec S₀ A L) :
    Function.Injective (embA d o) := fun _ _ h =>
  congrArg Prod.fst (o.emb_injective (d.wittDecomp_anisotropicEmbedding_injective h))
end GlobalTheory.LevNorm
