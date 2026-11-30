-- Prove2me | solution 1 for GlobalTheory.Reg.UnitBall.phiPt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:20.072217+00:00
-- url     : https://prove2.me/submissions/79fd315d-61b5-42a8-83a1-fbe8400a53e2

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_ec.hex_fc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EfRankSum
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_43.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuationsStatement
import Definitions.hex_86.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IntegralElementsGenericLinearSectionGaussPointStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SubalgebraEqIntegralClosureOfValuesResiduesStatement
import Definitions.hex_cb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRatioFormsAtPointsStatement
import Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GaussValuationDensityGenerationLocalisationStatement
import Definitions.hex_5f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSubfieldValuationClosureStatement
import Definitions.hex_e8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralCongrWeakApproximationStatement
import Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LocStructStRecord
import Theorems.hex_48.hex_45.Thm_GlobalTheory_Reg_UnitBall_pow_form
import Theorems.hex_bf.hex_bc.Thm_GlobalTheory_Reg_UnitBall_mul_form
import Theorems.hex_96.hex_61.Thm_GlobalTheory_Reg_UnitBall_ev_sec
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_Reg_UnitBall_exists_ev_ne
import Theorems.hex_86.hex_39.Thm_GlobalTheory_Reg_UnitBall_jz_ratio
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_16.hex_a0.Thm_Formalism_L2_Pj_SecPt_lift_frac
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_37.Thm_GlobalTheory_GenSep_ev_sec
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.UnitBall
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
variable {y : PtsG G la → E.Pt' la} (hs : ∀ ζ, SecPt ζ (y ζ))
variable {ζ : PtsG G la} {y₀ : E.Pt' la} (h : SecPt ζ y₀)
variable {Ω : Type} [Field Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω) (jz : Ω →+* h.T.Fr)
  (h2 : ∀ (u : WeightFamilies.Wt D j) (F : B.Cusp j u), gF (X.inc u F) = 0 → h.ev (emb (xplus X E hM) la G.N (X.inc u F)) = 0)
  (h3 : ∀ (u : WeightFamilies.Wt D j) (F F' : B.Cusp j u), jz (gF (X.inc u F)) * h.ev (emb (xplus X E hM) la G.N (X.inc u F')) =
    jz (gF (X.inc u F')) * h.ev (emb (xplus X E hM) la G.N (X.inc u F)))
include h2 h3
namespace GlobalTheory.Reg.UnitBall
theorem _root_.solution (S : Subfield h.T.Fr) (hK : ∀ c, h.ev (algebraMap (Kp (xplus X E hM) la G.N) (Rp (xplus X E hM) la G.N) c) ∈ S)
    (hΩ : ∀ a, jz a ∈ S) (b : OsK (xplus X E hM) la G.w) : phiPt h b ∈ S := by
  obtain ⟨x, rfl⟩ := toOsK_surjective (xplus X E hM) la G.w b
  obtain ⟨k, g, hg, hx⟩ := (mem_Hfr (xplus X E hM) la G.w).1 ((mem_Frac0 (xplus X E hM) la G.w).1 x.2)
  rw [phiPt_to, hx, h.lift_frac]
  obtain ⟨k₀, hk⟩ := exists_ev_ne h
  set w₀ := h.ev (emb (xplus X E hM) la G.N (X.inc wL (G.w k₀))) with hw₀
  have hs0 : h.ev (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec (xplus X E hM) la G.w 0) / w₀ ∈ S := by
    rw [ev_sec, Finset.sum_div]
    refine S.sum_mem fun k _ => ?_
    rw [mul_div_assoc, ← jz_ratio h gF jz h2 h3 _ _ hk]
    exact S.mul_mem (hK _) (hΩ _)
  have hg' : h.ev g / w₀ ^ k ∈ S := by
    clear hx
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨F, rfl⟩ := hg
      obtain ⟨H, hH⟩ := pow_form (X := X) (G.w k₀) k
      obtain ⟨H', hH'⟩ := mul_form (X := X) (G.w k₀) k F
      have e : h.ev (emb (xplus X E hM) la G.N (X.inc _ H)) = w₀ ^ (k + 1) := by
        rw [hH]; exact (congrArg h.ev (map_pow (emb (xplus X E hM) la G.N) _ _)).trans (map_pow _ _ _)
      have e' : h.ev (emb (xplus X E hM) la G.N (X.inc _ H')) = w₀ * h.ev (emb (xplus X E hM) la G.N (X.inc _ F)) := by
        rw [hH']; exact (congrArg h.ev (map_mul (emb (xplus X E hM) la G.N) _ _)).trans (map_mul _ _ _)
      have h1 := jz_ratio h gF jz h2 h3 H' H (by rw [e]; exact pow_ne_zero _ hk)
      rw [e, e', pow_succ', mul_div_mul_left _ _ hk] at h1
      exact h1 ▸ hΩ _
    | zero => rw [map_zero, zero_div]; exact S.zero_mem
    | add a b _ _ ha hb => rw [map_add, add_div]; exact S.add_mem ha hb
    | smul c a _ ha => rw [Algebra.smul_def, map_mul, mul_div_assoc]; exact S.mul_mem (hK c) ha
  have e : h.ev g * (h.ev (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec (xplus X E hM) la G.w 0))⁻¹ ^ k = h.ev g / w₀ ^ k * (h.ev (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec (xplus X E hM) la G.w 0) / w₀)⁻¹ ^ k := by
    rw [inv_div, div_pow, inv_pow, div_mul_div_cancel₀ (pow_ne_zero k hk), div_eq_mul_inv]
  rw [e]
  exact S.mul_mem hg' (S.pow_mem (S.inv_mem hs0) k)
end GlobalTheory.Reg.UnitBall
