-- Prove2me | solution 1 for GlobalTheory.TupleCover.iotaOK_and_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:37:28.609487+00:00
-- url     : https://prove2.me/submissions/6c1d400e-c376-4d3e-977c-21547d77a601

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_ac.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSecCharVal
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_14.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatLargeCoeff
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_d8.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameHeckeCharTrivialOnFiniteUnitsCongOneStatement
import Definitions.hex_97.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterPowEqOneFiniteIdelesOfOrderDvdStatement
import Definitions.hex_8e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqOneOfTrivialFinitePartOneStatement
import Definitions.hex_66.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNthRootIdeleFinitePartOneStatement
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterTrivialBaseFiniteIdelesStatement
import Definitions.hex_55.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteIdeleCharAtDeterminantRootsStatement
import Definitions.hex_9f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOneStatement
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_5d.hex_0f.Thm_GlobalTheory_XiFun_iotaOK_of_latIsom
import Theorems.hex_99.hex_ca.Thm_ReciprocityTheory_L2DbarEstimates_F_FlatWeightedEstimates_reindex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TupleCover
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Member GlobalTheory.CoverHalf Formalism.IndefR.FWT Formalism.L2.DIV
variable {D : D7}
namespace GlobalTheory.TupleCover
theorem _root_.solution (J : CoreJ D) (hJ : LawsJ J) (j : ℕ) (hj : InR D j) (σ : J.Q.c.F →+* ℂ) (hσ : GoodEmb J.Q.c σ)
    (V : HSp D) (hV : J.V j σ = V) (hr : V.rank = D.R.r) :
    IotaOK (J.Q.Dw j) V (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ J.iota j) ∧
      ∀ τ : D.host.E →+* ℂ, τ (J.Q.H.rt : D.host.E) = J.Q.H.rt0 →
        gram τ (-(Matrix.reindex (finCongr hr) (finCongr hr) V.gram).transpose) (J.x₀ j σ τ) =
          Matrix.diagonal fun a : Fin D.R.r => ((sgn (J.Q.Dw j).q (a : ℕ) : ℝ) : ℂ) := by
  subst hV
  obtain ⟨hr₀, -, -, -, -, -, -, hemb, hisom, -⟩ := hJ.adPin j hj _ hσ
  refine ⟨GlobalTheory.XiFun.iotaOK_of_latIsom J.Q hJ.pins j hj _ (hJ.spaceW j hj _ hσ) _ hemb hisom, fun τ hτ => ?_⟩
  obtain ⟨hr', hW⟩ := hJ.modelW j hj _ hσ
  have hU := hJ.unf j hj _ hσ
  let k₀ := (J.dict j σ 1).1
  have h1 := hJ.familyUniformisationBasePointOrthogonal j hj _ hσ k₀ τ (((hU.2.1 k₀).2 τ).2 hτ)
  rwa [(hW k₀).1, (hU.2.1 k₀).1] at h1
end GlobalTheory.TupleCover
