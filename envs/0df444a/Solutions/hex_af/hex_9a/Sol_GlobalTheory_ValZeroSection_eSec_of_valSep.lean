-- Prove2me | solution 1 for GlobalTheory.ValZeroSection.eSec_of_valSep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:00:13.734001+00:00
-- url     : https://prove2.me/submissions/7d59f355-bdf1-4144-95f6-3ea5a3d191e6

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_47.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ESecPfA
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuations
import Definitions.hex_98.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveSectionStatement
import Theorems.hex_f6.hex_c3.Thm_GlobalTheory_ValZeroSection_exists_forms_val
import Theorems.hex_e6.hex_68.Thm_GlobalTheory_ValZeroSection_exists_gen_ne_zero
import Theorems.hex_fc.hex_00.Thm_GlobalTheory_ValZeroSection_exists_ratio
import Theorems.hex_08.hex_8a.Thm_Formalism_L2_Pj_esecW_eq
import Theorems.hex_1a.hex_83.Thm_Formalism_L2_Pj_esec_inc_pow
import Theorems.hex_c8.hex_fb.Thm_Formalism_L2_Pj_inCurveSec
import Theorems.hex_f2.hex_2d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_finite_pts_of_curve
import Theorems.hex_47.hex_db.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_emb
import Theorems.hex_88.hex_68.Thm_GlobalTheory_GenSep_exists_ratio
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped WithZero
open GlobalTheory GlobalTheory.ValZeroSection
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.ValZeroSection
theorem _root_.solution {D : D7} {T : Top D} (h : LawsP T) {j : ℕ} (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
    (hT : GenFromTest (T.Q.Xo j) T.Q.c hG) {ka wL wF : WeightFamilies.Wt D j} (G : GlobalFamilyData (recPlus h j hj) ka wL wF)
    (la : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO))
    (hC : CompSplitSt h j hG) (hB : BIRSt h j hj hG G) (hV : ValSepSt h j hj hG G la) :
    ESecSt (E := extAll h j hj) (hM := intAtExt_extAll h j hj) G la := by
  classical
  intro y hw g0 hM hg0
  have hfin : Finite (PtsG G la) := (finite_pts_of_curve _
    (inCurveSec (E := extAll h j hj) (hM := intAtExt_extAll h j hj) G la y (fun ζ => (hw ζ).toSecPt) g0 hM hg0)).1
  have := Fintype.ofFinite (PtsG G la)
  obtain ⟨Zc, ι, h1, h2, h3, h4⟩ := hV y hw
  have hgen := fun ζ => exists_gen_ne_zero (hw ζ).toSecPt
  obtain ⟨k, p, q, hpq⟩ := exists_forms_val (fun Z : Comp (T.Q.Xo j) T.Q.c => Om Z) Zc (fun ζ => (hw ζ).T) ι
    (fun w => (recB h.toLawsCore).Cusp j w)
    (fun Z w F => evC hG Z ((F : (recB h.toLawsCore).Cusp j w) : T.R j))
    (fun ζ w F => (hw ζ).ev (emb (recPlus h j hj) la G.N ((recPJ h j hj).inc w F)))
    h1 h2 h3 h4 (fun k => addL (wt0 D j) wL (k + 1))
    (fun ζ k => by
      obtain ⟨i, hi⟩ := hgen ζ
      rw [← esecW_eq]
      refine ⟨esecPow h hj (G.w i) k, ?_⟩
      rw [esec_inc_pow]
      exact fun h0 => pow_ne_zero (k + 1) hi
        (((map_pow ((hw ζ).ev.comp (emb (recPlus h j hj) la G.N)) _ _).symm).trans h0))
    (fun a => by
      obtain ⟨k, p, q, hpq⟩ := exists_ratio h hj hG hT G hC hB (Finset.univ.image Zc)
        (fun Z hZ => by
          obtain ⟨ζ, -, rfl⟩ := Finset.mem_image.1 hZ
          obtain ⟨i, hi⟩ := hgen ζ
          exact ⟨i, fun h0 => hi (h2 ζ wL (G.w i) h0)⟩) a
      exact ⟨k, p, q, fun ζ => hpq (Zc ζ) (Finset.mem_image_of_mem Zc (Finset.mem_univ ζ))⟩)
    (fun ζ => vV (hw ζ).T.V ((hw ζ).ev (emb (recPlus h j hj) la G.N ((recPJ h j hj).inc wF g0))))
  exact ⟨k + 1, emb (recPlus h j hj) la G.N ((recPJ h j hj).inc _ p),
    emb (recPlus h j hj) la G.N ((recPJ h j hj).inc _ q),
    emb_mem_Vw (recPlus h j hj) la G.N _ p, emb_mem_Vw (recPlus h j hj) la G.N _ q,
    fun β hβ => hasseRp_emb (recPlus h j hj) la hβ _, fun β hβ => hasseRp_emb (recPlus h j hj) la hβ _, hpq⟩
end GlobalTheory.ValZeroSection
