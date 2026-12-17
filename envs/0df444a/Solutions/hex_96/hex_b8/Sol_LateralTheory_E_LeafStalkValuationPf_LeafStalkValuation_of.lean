-- Prove2me | solution 1 for LateralTheory.E.LeafStalkValuationPf.LeafStalkValuation_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:22.362367+00:00
-- url     : https://prove2.me/submissions/257fd996-ee44-47b4-9f27-a575fd93b3cf

import Definitions.hex_87.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtendCut
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_40.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimSmoothSurjectiveTotal
import Definitions.hex_d8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineSpaceSmoothNormal
import Definitions.hex_d3.hex_08.Def_Development_EtaleCohomology_EtaleSheaves_LeafStalkValuationPf
import Theorems.hex_d6.hex_3c.Thm_LateralTheory_E_LeafStalkValuationPf_valuationRing_of_dimLE
import Theorems.hex_51.hex_0d.Thm_LateralTheory_E_LeafStalkValuationPf_stalk_facts
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_02.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_eq
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafStalkValuationPf
namespace LateralTheory.E.LeafStalkValuationPf
theorem _root_.solution : LateralTheory.E.LeafExtendCut.LeafStalkValuation := by
  intro Ω _ C _ c x y hx hc _
  obtain ⟨h1, h2, h3⟩ := stalk_facts Ω c hc y
  refine ⟨valuationRing_of_dimLE _ h3, ?_⟩
  obtain rfl : x = genericPoint C := hx.eq (genericPoint_spec C)
  exact (inferInstance : IsFractionRing (C.presheaf.stalk y) C.functionField)
end LateralTheory.E.LeafStalkValuationPf
