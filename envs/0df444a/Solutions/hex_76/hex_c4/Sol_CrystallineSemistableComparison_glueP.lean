-- Prove2me | solution 1 for CrystallineSemistableComparison.glueP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T05:58:07.901057+00:00
-- url     : https://prove2.me/submissions/1cd37850-31bc-43d5-b872-f5771a3c4431

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtMapP
import Definitions.hex_d6.hex_8b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_PairingFirstChernValue
import Definitions.hex_74.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneEx
import Definitions.hex_9f.hex_be.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernCompatGlue
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
import Definitions.hex_cd.hex_d1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_EtaleMapFirstChern
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Definitions.hex_df.hex_8a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneExAlt
import Theorems.hex_33.hex_59.Thm_P2M_CrystallineSemistableComparison_GlueP__xlaws_661d6c0640f9
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_92.hex_41.Thm_CrystallineSemistableComparison_Adic_IsSys_compat
import Theorems.hex_af.hex_68.Thm_CrystallineSemistableComparison_RelDim_uniq
import Theorems.hex_0b.hex_c4.Thm_CrystallineSemistableComparison_cupEx
import Theorems.hex_7d.hex_96.Thm_CrystallineSemistableComparison_facts
import Theorems.hex_e6.hex_f4.Thm_CrystallineSemistableComparison_glueL
import Theorems.hex_6c.hex_3a.Thm_CrystallineSemistableComparison_limOne_ex
import Theorems.hex_f2.hex_3c.Thm_CrystallineSemistableComparison_phiPlus
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c1.hex_c1.Thm_GlobalTheory_CompanionTheory_BaseAcris_main
import Theorems.hex_a5.hex_bc.Thm_GlobalTheory_CompanionTheory_ContFn_main
import Theorems.hex_33.hex_80.Thm_GlobalTheory_CompanionTheory_FilMul_main
import Theorems.hex_5b.hex_3e.Thm_GlobalTheory_CompanionTheory_LocAic_main
import Theorems.hex_42.hex_21.Thm_GlobalTheory_CompanionTheory_PDAcyc_main
import Theorems.hex_b6.hex_32.Thm_GlobalTheory_CompanionTheory_PerfFil_Expand_main
import Theorems.hex_74.hex_eb.Thm_GlobalTheory_CompanionTheory_ReesBasis_main
import Theorems.hex_9d.hex_7b.Thm_GlobalTheory_CompanionTheory_SecRules_main
import Theorems.hex_d1.hex_b9.Thm_GlobalTheory_CompanionTheory_TensOne_main
import Theorems.hex_45.hex_f6.Thm_GlobalTheory_CompanionTheory_ThickHom_main
import Theorems.hex_17.hex_f4.Thm_GlobalTheory_CompanionTheory_ThickLine_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_23.hex_0a.Thm_GlobalTheory_PolynomialNormBound_main
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_db.hex_eb.Thm_GlobalTheory_Pst_NoLogTheta_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_23.hex_1d.Thm_UpperTheory_Reformulated_B_Yra7_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
open GlueP'
namespace CrystallineSemistableComparison
theorem _root_.solution : GlueP := fun hCf hI h hE hP l _ K _ r ζ =>
  Exists.elim (cupEx l K r) fun μ hμ =>
  Exists.elim (h.p l K) fun Amp hA =>
  Exists.elim (hE l K ζ) fun e he =>
  Exists.elim (hP l K r ζ μ Amp hμ) fun F hF =>
  Exists.elim (phiPlus l K (per l K) Model.Sm r.perC r.iso (dat Amp) (r.xend ζ μ) (r.xmid ζ μ Amp) (facts l K)
      (hCf l K r).1 (hI l K) (glueL l K Amp (h.compatH l) (h.rin l) h.uniq hA.1 hA.2.1) (GlueE.emap Amp e he.1)
      (GlueB'.bmap Amp (h.main l) (h.compat l) (h.c1 l)) (GlueB'.bphi Amp (h.main l) (h.compat l) (h.c1 l))
      hA.2.2.1.some F (xlaws Amp r ζ μ (h.rin l) h.uniq (h.compatH l) (h.main l) (h.compat l) (h.c1 l) e he.1 he.2.1
        he.2.2.1 F hF)) fun c hc =>
  ⟨μ, F.k, c, hμ, fun M hM => ⟨he.2.2.2.2 M, Exists.elim (limOne_ex r M) fun x hx => ⟨_, x, hx, rfl⟩,
    fun L => ⟨he.2.2.2.1 M L.1, Exists.elim (hA.2.1 M hM) fun D hD => (hF.first_chern_class_exists ⟨D, hD⟩ hM L).2⟩⟩, hc⟩
end CrystallineSemistableComparison
