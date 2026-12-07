-- Prove2me | solution 1 for GlobalTheory.TwistTie.exists_psiTie_of_xiAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:38:35.299485+00:00
-- url     : https://prove2.me/submissions/497c282f-fe00-41e1-9612-c10e5a782b9a

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_79.hex_de.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MarkedIsometryHalf
import Definitions.hex_9c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DetSubMemOfConj
import Definitions.hex_96.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTwistCharacterUnitsModSpecialIdealStatement
import Definitions.hex_b4.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsometryAgreeing
import Definitions.hex_3e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FunctionFieldAlgClosedLevel
import Definitions.hex_d1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComponentWeight
import Definitions.hex_5a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryOfTraceEq
import Definitions.hex_6b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOneStatement
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Theorems.hex_fe.hex_30.Thm_GlobalTheory_TwistTie_exists_psiTie_of_values
import Theorems.hex_5f.hex_21.Thm_GlobalTheory_FinalJoin_FieldAlg_recordField_le_of_pinField
import Theorems.hex_de.hex_8f.Thm_GlobalTheory_ShortMove_formPlus_of
import Theorems.hex_6f.hex_43.Thm_GlobalTheory_ShortMove_rank_eq
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwistTie
open GlobalTheory.Member GlobalTheory.CharacterFunction
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H}
namespace GlobalTheory.TwistTie
theorem _root_.solution : ∀ (D : D7) (J : CoreJ D), LawsJ J → ∀ j, InR D j → ∀ (p : ℕ) (I : Ideal (𝓞 D.host.E)) (d : DeltaDat (J.Q.Xo j) J.Q.c 0) (xi : (AfE D)ˣ →* ℂˣ), p.Prime → CoverOK d p I → FnAlgClosed d.Xo₂ d.c₂ → XiOK D p xi → XiAt J j d xi → ∃ ψ, ψ ≠ 1 ∧ d.PsiTie ψ := by
  rintro D J hJ j hj p I d xi hp ⟨rfl, -, hd, hA₂, -⟩ - hxi ⟨hr, U₂, dict₂, hv⟩
  have hσ := J.toCore.good_σ₀
  obtain ⟨_, _, _, _, _, _, _, hL, hI, -⟩ := hJ.adPin j hj J.σ₀ hσ
  obtain ⟨_, hW⟩ := hJ.modelW j hj J.σ₀ hσ
  have k := (J.dict j J.σ₀ 1).1
  exact exists_psiTie_of_values (J.V j J.σ₀) d hr _
    ⟨hJ.pins.1.2.1, hJ.pins.1.2.2.1, hL, GlobalTheory.ShortMove.formPlus_of hJ.pins hj (hJ.spaceW j hj _ hσ) hL hI⟩
    (GlobalTheory.ShortMove.rank_eq hJ.pins hj) _ _ (hW k) ((hJ.unf j hj _ hσ).2.1 k) (hJ.familyUniformisationBasePointOrthogonal j hj _ hσ k) hJ.pins.2.1.1
    (GlobalTheory.FinalJoin.FieldAlg.recordField_le_of_pinField J.Q hJ.pins.2.2.1) hp hd hA₂ xi hxi U₂ dict₂ hv
end GlobalTheory.TwistTie
