-- Prove2me | solution 1 for GlobalTheory.TorRef.isPolFanOn_posPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:04:00.449065+00:00
-- url     : https://prove2.me/submissions/e19b1307-f09d-415c-9221-6a5233262c14

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineInvariantFan
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_99.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RefinementHolds
import Theorems.hex_b2.hex_0d.Thm_GlobalTheory_TorRef_posPart_evalR
import Theorems.hex_77.hex_8c.Thm_GlobalTheory_TorRef_evalZ_posPart_eq
import Theorems.hex_b1.hex_c4.Thm_GlobalTheory_TorRef_evalR_posPart_eq
import Theorems.hex_44.hex_33.Thm_GlobalTheory_TorRef_isCone_posPart_iff
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_be.hex_24.Thm_GlobalTheory_CubeFace_face
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_a8.hex_be.Thm_GlobalTheory_PolFan_smul_mem_psdCone
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ShFam
open GlobalTheory GlobalTheory.TorRef
variable {O : Type} [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] {bar : O → O} {φ : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
namespace GlobalTheory.TorRef
theorem _root_.solution (hF : IsPolFanOn bar φ X) : IsPolFanOn bar (posPart φ) X where
  homog B hB t ht := by
    rw [evalR_posPart_eq hF hB, evalR_posPart_eq hF (smul_mem_psdCone hB ht)]
    exact hF.homog B hB t ht
  superadd B hB B' hB' := by
    rw [evalR_posPart_eq hF hB, evalR_posPart_eq hF hB', posPart_evalR]
    exact (hF.superadd B hB B' hB').trans (le_max_left _ _)
  integral β hβ hp := by rw [evalZ_posPart_eq hF hβ hp]; exact hF.integral β hβ hp
  pos β hβ hp h0 := by rw [evalZ_posPart_eq hF hβ hp]; exact hF.pos β hβ hp h0
  face m m' γ s hγ := (isCone_posPart_iff hF).2 (hF.face m m' γ s ((isCone_posPart_iff hF).1 hγ))
  cover B hB := by
    obtain ⟨m, γ, c, hγ, hc, e⟩ := hF.cover B hB
    exact ⟨m, γ, c, (isCone_posPart_iff hF).2 hγ, hc, e⟩
  finite := by
    obtain ⟨S, hS, h⟩ := hF.finite
    exact ⟨S, hS, fun m γ hγ => h m γ ((isCone_posPart_iff hF).1 hγ)⟩
end GlobalTheory.TorRef
