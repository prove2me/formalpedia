-- Prove2me | solution 1 for MultiplicativeInnerProducts.CompanionTheory.Member.InnerProductScaling.ipM_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:19:56.683397+00:00
-- url     : https://prove2.me/submissions/91afd339-888d-4df3-ac74-42cfd38d8a30

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsAdelicChain
import Definitions.hex_c8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelRowsReadingEmbeddingGoodRowsModelWithNorm
import Theorems.hex_7c.hex_4f.Thm_MultiplicativeInnerProducts_CompanionTheory_Member_InnerProductScaling_isMultiplicityInner_smul_measure
import Theorems.hex_93.hex_d3.Thm_Formalism_IndefR_Mult_hasPeterssonInner_unique
import Theorems.hex_87.hex_3a.Thm_Formalism_IndefR_Mult_ipM_spec
import Theorems.hex_6c.hex_47.Thm_GlobalTheory_GardingVec_sm_ne_bot
import Theorems.hex_42.hex_99.Thm_GlobalTheory_SchurConst_exists_vec
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MultiplicativeInnerProducts
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open MultiplicativeInnerProducts.CompanionTheory MultiplicativeInnerProducts.CompanionTheory.Member MultiplicativeInnerProducts.CompanionTheory.Member.InnerProductScaling
namespace MultiplicativeInnerProducts.CompanionTheory.Member.InnerProductScaling
theorem _root_.solution {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (μ : Measure (GA D V))
    (𝓕 : Set (GA D V)) (T T' : MMap M) (c : ℝ) (hc : 0 ≤ c) (a : ℂ) (h : IsMultIP M μ 𝓕 T T' a) :
    ipM M (ENNReal.ofReal c • μ) 𝓕 T T' = (c : ℂ) * a := by
  obtain ⟨v, hv⟩ := GlobalTheory.SchurConst.exists_vec M (GlobalTheory.GardingVec.sm_ne_bot D V S M)
  have h' := isMultiplicityInner_smul_measure M μ 𝓕 T T' c hc a h
  exact hasPeterssonInner_unique M _ 𝓕 T T' v hv (ipM_spec M _ 𝓕 T T' ⟨_, h'⟩) h'
end MultiplicativeInnerProducts.CompanionTheory.Member.InnerProductScaling
