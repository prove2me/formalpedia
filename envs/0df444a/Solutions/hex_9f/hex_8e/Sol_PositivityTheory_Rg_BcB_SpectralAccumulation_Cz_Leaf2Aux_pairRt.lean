-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.pairRt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T11:48:44.471696+00:00
-- url     : https://prove2.me/submissions/adf348af-38b8-4b50-9940-ef716ee7344f

import Definitions.hex_c8.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_GrowPHolds
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_c3.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_IntegrableDescendSupP
import Theorems.hex_94.hex_37.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_Leaf2Aux_Pair_descend_rmul
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_14.hex_3e.Thm_GlobalTheory_AdelicU_IsRestrictedProd_isMulRightInvariant
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_9d.hex_c7.Thm_GlobalTheory_CovolGL_isMulRightInvariant
import Theorems.hex_78.hex_3b.Thm_GlobalTheory_Cusp_Cocompact_isMulRightInvariant
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_60.hex_05.Thm_GlobalTheory_Grow_IsQuotIntL1_mul_right
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_a1.hex_16.Thm_GlobalTheory_Grow_RapidDec_mul_right
import Theorems.hex_47.hex_dc.Thm_GlobalTheory_RestrMeas_IsHaarProd_isMulRightInvariant
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_d2.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_right
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory ComplexConjugate Filter Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux
open Pair
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux
theorem _root_.solution : PairRt := by
  intro E _ _ _ N x f g hf hg
  have : (Measure.haar : Measure (GA E N)).IsMulRightInvariant := GlobalTheory.CovolGL.isMulRightInvariant E N _
  have hmp : MeasurePreserving (rmulEquiv x) (quotMeasure (latticeGL E N) (Measure.haar : Measure (GA E N)))
      (quotMeasure (latticeGL E N) (Measure.haar : Measure (GA E N))) := measurePreserving_rmul x
  have hg' : LeftInv (latticeGL E N) fun y => g (y * x⁻¹) := LeftInv.mul_right (Γ := latticeGL E N) hg x⁻¹
  unfold pr pet
  refine (integral_congr_ae (Eventually.of_forall fun q => ?_)).trans (hmp.integral_comp'
    (fun q => descend (latticeGL E N) f q * conj (descend (latticeGL E N) (fun y => g (y * x⁻¹)) q)))
  change f (q.out * x) * conj (g q.out) = descend (latticeGL E N) f (rmul (latticeGL E N) x q) *
    conj (descend (latticeGL E N) (fun y => g (y * x⁻¹)) (rmul (latticeGL E N) x q))
  rw [descend_rmul hf, descend_rmul hg', mul_inv_cancel_right]
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux
