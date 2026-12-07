-- Prove2me | solution 1 for GlobalTheory.HoweGlobalPair.FinPlaceSmall.thetaSub_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:08:58.439187+00:00
-- url     : https://prove2.me/submissions/7048e242-bdc2-49d2-b5a2-7e5dea884966

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_55.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubGAlgDOne
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ee.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AlgAtLeAlgD
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelInfAlt
import Definitions.hex_d4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RankSchwartzBruhatAdicCompletionPiLeAleph0
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
import Definitions.hex_2b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsOrbitKernel
import Theorems.hex_cc.hex_b5.Thm_GlobalTheory_HoweGlobalPair_FinPlaceSmall_locOp_acts
import Theorems.hex_97.hex_82.Thm_GlobalTheory_HoweGlobalPair_FinPlaceSmall_locOp_mem
import Theorems.hex_64.hex_37.Thm_GlobalTheory_HoweGlobalPair_FinPlaceSmall_augAt_le_SB
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_b7.hex_e5.Thm_GlobalTheory_ThK_LocalOps_acts_unique
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HoweGlobalPair GlobalTheory.HoweGlobalPair.FinPlaceSmall
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {Bs : Base F E} {a a' : ℕ} {G : Geo σ a a'} {Xc : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
namespace GlobalTheory.HoweGlobalPair.FinPlaceSmall
theorem _root_.solution (hT : IsTriple Bs G Xc om om') (v : Pl F) (N : Submodule ℂ ↥(SB (Fin a' × Fin (a + a') → Fv F v)))
    (hrel : GlobalTheory.HoweGlobalPair.relFin om' v ≤ N) (hst : ∀ g ∈ GlobalTheory.HoweGlobalPair.opFin om' v, ∀ x ∈ N, g x ∈ N) :
    GlobalTheory.Published.ThetaSub om' v (N.map (SB (Fin a' × Fin (a + a') → Fv F v)).subtype) := by
  refine ⟨?_, Submodule.map_subtype_le _ _, ?_⟩
  · intro z hz
    exact ⟨⟨z, augAt_le_SB v hz⟩, hrel hz, rfl⟩
  · rintro h hh φ ⟨x, hx, rfl⟩ φ₁ hφ₁ hA
    have e := GlobalTheory.ThK.LocalOps.acts_unique v _ x.2 hA (locOp_acts hT v hh x)
    exact ⟨locOp hT v hh x, hst _ (locOp_mem hT v hh) x hx, e.symm⟩
end GlobalTheory.HoweGlobalPair.FinPlaceSmall
