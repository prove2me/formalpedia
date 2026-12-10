-- Prove2me | solution 1 for GlobalTheory.Core.Rk.TrueModel.exists_isPerTrue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T12:49:48.459389+00:00
-- url     : https://prove2.me/submissions/b71458ce-5a11-4abe-b3d7-287b8792338c

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltCols
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_89.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvLgCanonical
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
import Definitions.hex_6b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivHermitianFrameNormAtComplexPlaceStatement
import Definitions.hex_60.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroColumnsClassSumFormPosDefStatement
import Definitions.hex_e4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsPrescribedUnitaryFormsStandInsStatement
import Definitions.hex_3d.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFormsHermLatticeGoodAndComplexBasis
import Definitions.hex_a4.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDivStageStandIn
import Definitions.hex_3c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitsOrderOfEq
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCombOfMemClosureFinset
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSStageUnconditional
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_b9.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AmbIsTrueOfAmbTrue
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_9e.hex_cd.Thm_Formalism_MainNotions_OrbitPlaces_classSum
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f4.hex_c2.Thm_GlobalTheory_Mem_Col2_TC_Q_notMem_of_ok
import Theorems.hex_55.hex_3c.Thm_GlobalTheory_Mem_FieldsLaws_fields_ok
import Theorems.hex_4c.hex_da.Thm_GlobalTheory_PeriodOnStep_isConcrete_forms
import Theorems.hex_9e.hex_68.Thm_GlobalTheory_PeriodOnStep_isFormsOf_MtildeH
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
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Df
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.TrueModel
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)
namespace GlobalTheory.Core.Rk.TrueModel
theorem _root_.solution (h : I.Ok) (u : B.Word) : ∃ e, IsPerTrue I l u (rowJ I l h u) e := by
  have hX := GlobalTheory.Mem.FieldsLaws.fields_ok B
  obtain ⟨κ, ι, -, -, e⟩ := PeriodOnStep.isConcrete_forms (Pr := B.primes X) B.wts I.Ch I.sel (I.tup I.mu0) I.Ps
    (I := I.chIn u I.mu0) (I.perIn u I.mu0).b0
    (I.perIn u I.mu0).til (I.perIn u I.mu0).ext (I.perIn u I.mu0).tz (I.perIn u I.mu0).H
    (Finset.disjoint_right.2 (Q_notMem_of_ok h I.mu0)) B.embLL hX (B.hcW u) (I.atIn u I.mu0) (I.fmIn l.pr u I.mu0)
    (l.ch u _) (l.lev u _) (l.per u _) (l.atL u _) (l.fmL u _) (l.ovr u _)
    (PeriodOnStep.isFormsOf_MtildeH (Pr := B.primes X) B.wts I.Ch I.sel (I.tup I.mu0) I.Ps hX)
  exact ⟨((PeriodClassSum.classSum (Pr := B.primes X) B.wts I.Ch I.sel (I.tup I.mu0) I.Ps _).compl₁₂ κ.toLinearMap ι.toLinearMap),
    fun x z => (e x z).symm⟩
end GlobalTheory.Core.Rk.TrueModel
