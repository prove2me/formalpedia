-- Prove2me | solution 1 for GlobalTheory.ScalAA.log_discr_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:41:56.477321+00:00
-- url     : https://prove2.me/submissions/bc86ab21-ce65-486d-a486-d74d9c839694

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntegrableAaVacOfConductor
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemValuationEq
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_16.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfiniteScalarBounds
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_f7.hex_20.Thm_Formalism_HC_Der_finrank_E
import Theorems.hex_23.hex_1f.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_size
import Theorems.hex_4e.hex_62.Thm_Formalism_L2_Col_ChainCounts_finrank_E
import Theorems.hex_6b.hex_91.Thm_Formalism_L2_Col_Fields_Ok_finrank_E
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_2d.hex_a9.Thm_GlobalTheory_CurveLattice_discr_ne_zero
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9e.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MLI_finrank_E


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.ScalAA
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.RowTest
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
namespace GlobalTheory.ScalAA
theorem _root_.solution {large₂ : SizeData₂ D} {F : Face D A} (s : HidaSetting large₂ R F) :
    Real.log |(discr D.host.E : ℝ)| ≤ D.R.f * large₂.sc.L / 50 := by
  obtain ⟨-, -, h4f, h44, -, -, -, -, -, hrd, hcond, -, -, -⟩ := s.size
  have hd : (0 : ℝ) < |(discr D.host.E : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero D.host.E)
  have hfr := ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI.finrank_E D
  have hf : (1 : ℝ) ≤ D.R.f := by
    have : 1 ≤ D.R.f := le_trans (Nat.one_le_pow _ _ (by omega)) h4f
    exact_mod_cast this
  have e : Real.log D.host.rdE = Real.log |(discr D.host.E : ℝ)| / (2 * D.R.f) := by
    rw [Formalism.BasicNotions.Host.rdE, Real.log_rpow hd, hfr]; push_cast; ring
  have h1 := hrd.trans hcond
  rw [e, div_le_iff₀ (by positivity)] at h1
  nlinarith
end GlobalTheory.ScalAA
