-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.coneInvB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T15:27:42.799855+00:00
-- url     : https://prove2.me/submissions/05aa5ec9-a78e-4fc6-9426-7e18ad6909c6

import Mathlib
import Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLin
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_74.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLocalPartCaseBStatement
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBThirdStatement
import Definitions.hex_b2.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBFourthStatement
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseBStatement
import Definitions.hex_42.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeInvarianceSecondOfHyp
import Theorems.hex_31.hex_65.Thm_GlobalTheory_ThK_LemF_coneLin_locOp
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_ThK_LemF_coneLin_smooth
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e8.hex_2a.Thm_GlobalTheory_T_stabilizer_haar_local_factor_case_b
import Theorems.hex_37.hex_79.Thm_GlobalTheory_T_stabilizer_local_part_case_b
import Theorems.hex_92.hex_d0.Thm_GlobalTheory_T_theta_action_exists
import Theorems.hex_b3.hex_6d.Thm_GlobalTheory_T_theta_triple_local_part_case_b_fourth
import Theorems.hex_de.hex_92.Thm_GlobalTheory_T_theta_triple_local_part_case_b_third
import Theorems.hex_35.hex_27.Thm_GlobalTheory_ThK_locOp_mem
import Theorems.hex_b7.hex_73.Thm_GlobalTheory_ThK_mem_KAt
import Theorems.hex_04.hex_61.Thm_P2M_GlobalTheory_ThK_Inhab_pairV__320446c4615b
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.LemF
theorem _root_.solution (hPr : GlobalTheory.FunPr.Hypotheses₂) : ConeInvB := by
  intro F E _ _ _ _ _ σ B a b G G₁ H H' hC e' he' ei' ev' hl K hK X om om' om₁ om₁' hT hT₁ v μK μ hμK hμ l hlinv g hg φ hφ
  have hA := GlobalTheory.T.theta_action_exists hPr
  have hP' := GlobalTheory.ThK.Inhab.pairV' hT
  rw [GlobalTheory.T.stabilizer_local_part_case_b hPr F E σ B a b G G₁ H H' hC e' he' ei' ev' hl K hK X om om' om₁ om₁' hT hT₁ v μK μ hμK hμ l _ (locOp_mem _ _ _),
    GlobalTheory.T.stabilizer_local_part_case_b hPr F E σ B a b G G₁ H H' hC e' he' ei' ev' hl K hK X om om' om₁ om₁' hT hT₁ v μK μ hμK hμ l φ hφ]
  have e : ∀ k : KAt K (evFin F v),
      coneLin B G.M' om' v (ev' v) μ (shiftB σ H H') X.ν ((a - (b + 2)) / 2 + 1) l (locOp v (om' (g, 1)) φ) k.1 =
        coneLin B G.M' om' v (ev' v) μ (shiftB σ H H') X.ν ((a - (b + 2)) / 2 + 1) l φ (k.1 * g) := fun k =>
    coneLin_locOp hA hP' _ _ _ _ _ l hg (mem_KAt.1 k.2).2 hφ
  simp_rw [e]
  exact GlobalTheory.T.stabilizer_haar_local_factor_case_b hPr F E σ B a b G G₁ H H' hC K hK X om om' om₁ om₁' hT hT₁ v μK hμK _
    (coneLin_smooth hA hP' _ _ _ _ _ l hφ)
    (GlobalTheory.T.theta_triple_local_part_case_b_third hPr F E σ B a b G G₁ H H' hC e' he' ei' ev' hl X om om' om₁ om₁' hT hT₁ v μ hμ l hlinv φ hφ)
    (GlobalTheory.T.theta_triple_local_part_case_b_fourth hPr F E σ B a b G G₁ H H' hC e' he' ei' ev' hl X om om' om₁ om₁' hT hT₁ v μ hμ l hlinv φ hφ) g hg
end GlobalTheory.ThK.LemF
