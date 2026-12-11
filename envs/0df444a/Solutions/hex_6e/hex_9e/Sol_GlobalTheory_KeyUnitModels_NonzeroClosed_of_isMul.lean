-- Prove2me | solution 1 for GlobalTheory.KeyUnitModels.NonzeroClosed.of_isMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T20:58:31.726287+00:00
-- url     : https://prove2.me/submissions/520929ad-6598-4f91-84e4-117b352673e4

import Mathlib
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FibreFramesOnModels
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PushInvertibleModelOfIso
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModelBaseChangeOverring
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSecPullNonzeroOnFibres
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_60.hex_74.Thm_GlobalTheory_PrimitiveRegular_mem_basicOpen
import Theorems.hex_cc.hex_76.Thm_GlobalTheory_SecGlue_Rel_gs_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1b.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_not_isUnit
import Theorems.hex_ce.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_eq_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyUnitModels
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
open IsLocalRing ReciprocityTheory.ChartRestriction.G.H1 Formalism.L2.Pj
variable {V K : Type} [CommRing V] [Field K] [Algebra V K]
namespace GlobalTheory.KeyUnitModels
namespace NonzeroClosed
theorem _root_.solution [IsLocalRing V] {X : Over (Sp V)} {L : LB X.left} {θ σ : L.Sec} {a : V}
    (h : IsMul (X := X) σ a θ) (hσ : NonzeroClosed (X := X) σ) : IsUnit a ∧ NonzeroClosed (X := X) θ := by
  obtain ⟨g, hg, hσ⟩ := hσ
  obtain ⟨k₀, hb₀⟩ := TopologicalSpace.Opens.mem_iSup.1 hσ
  have hk₀ : g ∈ L.U k₀ := X.left.basicOpen_le _ hb₀
  have un : IsUnit (gs (𝟙 _) g _ (σ.f k₀)) := by
    rw [gs_eq (𝟙 _) g _ hk₀]; exact (X.left.mem_basicOpen _ _ hk₀).1 hb₀
  refine ⟨?_, g, hg, TopologicalSpace.Opens.mem_iSup.2 ⟨k₀, ?_⟩⟩
  · by_contra hr
    rw [(sec_eq_iff _ _ _ _).1 h k₀ g hk₀] at un
    exact cst_not_isUnit X.hom g hg hr (isUnit_of_mul_isUnit_left un)
  · rw [h k₀, Scheme.basicOpen_mul] at hb₀
    exact hb₀.2
end NonzeroClosed
end GlobalTheory.KeyUnitModels
