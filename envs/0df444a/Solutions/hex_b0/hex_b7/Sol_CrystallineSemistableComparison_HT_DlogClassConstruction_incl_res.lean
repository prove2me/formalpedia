-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.DlogClassConstruction.incl_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:37:26.964489+00:00
-- url     : https://prove2.me/submissions/7528054b-1f70-4707-8fb0-8929ef4947bc

import Mathlib
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_4f.hex_ee.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PowKPull
import Definitions.hex_89.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsFirstChernDeRhamUnique
import Definitions.hex_7b.hex_57.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_KIsoPf
import Definitions.hex_77.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFiltrationViaTruncation
import Definitions.hex_b8.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClosed
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_a2.hex_0b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_DlogClassExistsUnique
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext
import Theorems.hex_3b.hex_a8.Thm_GlobalTheory_CompanionTheory_ConeTopChart_key
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
open GlobalTheory.CatH (face toLast)
open CrystallineSemistableComparison.HT.DlogClassConstruction
namespace CrystallineSemistableComparison.HT.DlogClassConstruction
theorem _root_.solution {b : Base} {L : b.Fun} {Q Q' : ObjectProperty (Thick L)} (h : Q' ≤ Q) (r r' : ℤ) (j : ℕ)
    (x : CH.H (sq (thFil L r) (thFil L r')) j) :
    ((incl h).sq (incl_fil h r) (incl_fil h r')).pull j ((CH.Mor.restrict (sq (thFil L r) (thFil L r')) Q.ι).pull j x) =
      (CH.Mor.restrict (sq (thFil L r) (thFil L r')) Q'.ι).pull j x := by
  obtain ⟨z, hz, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj _ j).1 x
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => Subtype.ext ?_))
  have key : ∀ (T : Thick L) (h') (w : T.B ⧸ T.pdPow r'.toNat), Ideal.quotientMap (T.pdPow r'.toNat) (RingHom.id T.B) h' w = w := by
    intro T h' w
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
    rfl
  exact key _ _ _
end CrystallineSemistableComparison.HT.DlogClassConstruction
