-- Prove2me | solution 2 for GlobalTheory.SeeConjChar.argT_mem_intAf_and_chi2_eq_chiS_of_mem_Kset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:42:42.209257+00:00
-- url     : https://prove2.me/submissions/d3bb95db-42a8-4296-899b-1d16eb1a6361

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CPAsIdeal
import Definitions.hex_c2.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiSRfl
import Definitions.hex_7b.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTIota
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_59.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OtherInstanceCharacterEqConjInstancePsiValueInte
import Theorems.hex_4c.hex_82.Thm_GlobalTheory_SeeConjChar_argT_finE_eq
import Theorems.hex_93.hex_4c.Thm_GlobalTheory_SeeConjChar_intAf_cast
import Theorems.hex_bd.hex_aa.Thm_GlobalTheory_SeeConjChar_chiS_cast
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_c1.hex_69.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mv
import Theorems.hex_38.hex_7d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_int
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory GlobalTheory.SeeConjChar
namespace GlobalTheory.SeeConjChar
theorem _root_.solution : ∀ {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D) (κ : GA D (Yc D 0)), ((iotaX X h).toMulEquiv κ).2 ∈ X.B.I.Kset → GlobalTheory.SeeConjChar.argT X h (finE (Yc D 0) κ) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E ∧ X.chi2 ((iotaX X h).toMulEquiv κ).2 = GlobalTheory.SeeConjChar.chiS X h (GlobalTheory.SeeConjChar.argT X h (finE (Yc D 0) κ)) := by
  intro D X h κ hK
  rw [argT_finE_eq X h κ]
  refine ⟨intAf_cast X h _ ?_, ?_⟩
  · obtain ⟨hef, hz0, hb⟩ := X.vectorsInLattice
    have hnxt : ∀ a, Formalism.L2.SG.HidaSetting.nxt X.e0 X.z0 a ∈ X.B.I.Lf := fun a => by
      unfold Formalism.L2.SG.HidaSetting.nxt
      split_ifs
      exacts [(hef _).1, hz0]
    unfold GlobalTheory.FlagBasis.chiArg
    refine Subring.add_mem _ (Subring.sum_mem _ fun a _ => ?_) (Subring.sum_mem _ fun i _ => ?_)
    · exact Formalism.L2.SG.Pf.unitaryCongruence.hA_int _ (hef a).2 (Formalism.L2.SG.Pf.unitaryCongruence.K_mv _ hK (hnxt a))
    · split_ifs with hi
      · exact Formalism.L2.SG.Pf.unitaryCongruence.hA_int _ (hb i).2 (Formalism.L2.SG.Pf.unitaryCongruence.K_mv _ hK (hb _).1)
      · exact Subring.zero_mem _
  · exact (chiS_cast X h _).symm
end GlobalTheory.SeeConjChar
