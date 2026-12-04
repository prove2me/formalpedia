-- Prove2me | solution 1 for GlobalTheory.CompPhase.NI_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:41:29.701331+00:00
-- url     : https://prove2.me/submissions/6250e479-8d47-41f9-8daf-9a56360c8a87

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatiblePhaseExists
import Theorems.hex_27.hex_55.Thm_GlobalTheory_CompPhase_exA_unitary
import Theorems.hex_a0.hex_0f.Thm_GlobalTheory_CompPhase_mem_of_param
import Theorems.hex_09.hex_5e.Thm_GlobalTheory_CompPhase_exists_param
import Theorems.hex_fd.hex_2b.Thm_GlobalTheory_CompPhase_exists_logA
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_0f.hex_c0.Thm_GlobalTheory_AutFunCompare_NI_eq
import Theorems.hex_59.hex_f6.Thm_GlobalTheory_AutFunCompare_adj_mul_self_iff
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_AutFunCompare_exists_dual
import Theorems.hex_97.hex_3d.Thm_GlobalTheory_AutFunCompare_mem_unipRad_idem
import Theorems.hex_f4.hex_4a.Thm_GlobalTheory_MixModel_mt_injective
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompPhase
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace GlobalTheory.CompPhase
theorem _root_.solution (K : Subgroup (GA D V)) (hK : IsClosed (K : Set (GA D V))) (hQ : GQ V ≤ K) (hR : GinfC V ≤ K) {r : ℕ}
    {C : Matrix (Fin V.rank) (Fin r) D.host.E} (hC : IsIsoFrame V C) : NI V C ≤ K := by
  intro n hn
  obtain ⟨L, hL, -⟩ := GlobalTheory.AutFunCompare.exists_dual D.sp.cm V C hC.2.1 hC.2.2
  rw [GlobalTheory.AutFunCompare.NI_eq] at hn
  have hn' := (GlobalTheory.AutFunCompare.mem_unipRad_idem D.sp.cm V C L hL n).1 hn
  have h' := exists_param (exA_unitary hC hL)
  obtain ⟨c, hc⟩ := h'
  have h := exists_logA ((GlobalTheory.AutFunCompare.adj_mul_self_iff D.sp.cm V _).2 n.2) hn'.1 hn'.2
  obtain ⟨z, hz⟩ := h
  have hzn : c z = n := GlobalTheory.MixModel.mt_injective V ((hc z).trans hz)
  rw [← hzn]
  exact mem_of_param K hK hQ hR _ c hc z
end GlobalTheory.CompPhase
