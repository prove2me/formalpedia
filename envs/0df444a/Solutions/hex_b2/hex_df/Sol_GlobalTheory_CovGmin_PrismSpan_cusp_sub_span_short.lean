-- Prove2me | solution 1 for GlobalTheory.CovGmin.PrismSpan.cusp_sub_span_short
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:55:47.134531+00:00
-- url     : https://prove2.me/submissions/380bcd9b-a395-4c68-87c0-02d25253b1f9

import Mathlib
import Definitions.hex_a1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThFamMono
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsLeSpanShortThetaSeries
import Definitions.hex_5c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ShortThetaSeriesDominantWeightIsCuspForm
import Definitions.hex_ff.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepLevelCoverPrincipalLevelLawsGalois
import Definitions.hex_71.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelArithmeticGroupsContainCongruence
import Definitions.hex_76.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyUnimodular
import Definitions.hex_76.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaRuleLinearInHarmonicPolynomial
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortValTotOfPinned
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialCoefficientEmbeddingNormLeOfL1Bound
import Theorems.hex_a6.hex_ee.Thm_GlobalTheory_CovGmin_PrismSpan_idCover_laws
import Theorems.hex_f0.hex_66.Thm_GlobalTheory_CovGmin_PrismSpan_cusp_sub_span
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_dc.hex_e6.Thm_GlobalTheory_AnValPh1_hX
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_a5.hex_4f.Thm_GlobalTheory_Dict_shortInCusp_cusp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_94.hex_6e.Thm_GlobalTheory_RawSpan_betaH_ne_zero
import Theorems.hex_e7.hex_be.Thm_GlobalTheory_RawSpan_idCover_isLev
import Theorems.hex_6c.hex_4e.Thm_GlobalTheory_RawSpan_phiHat_indPhi_mk
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_RawSpan_span_mk_eq_top
import Theorems.hex_f3.hex_a7.Thm_GlobalTheory_RawSpan_thLaValAt_of_isShortRule
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_48.hex_d1.Thm_GlobalTheory_SW_HeckeId_Hyp_smul_mem
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_SemicharIndep_smul_mem
import Theorems.hex_db.hex_c6.Thm_GlobalTheory_ShortRuleLinear_eq_sum_of_isShortRule
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_75.hex_18.Thm_GlobalTheory_chartIndependence_unconditional
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Theta
open GlobalTheory GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.DegVal GlobalTheory.DegCmp
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW latOn latW normOn petOn GoodOn GoodW rankOn degOn rankW)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR latN levDet secRing transl pull KeepsCusp)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.BadCount
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CovGmin GlobalTheory.CovGmin.PrismSpan
open Formalism.L2.PjFree (Unf.ofPj)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace GlobalTheory.CovGmin.PrismSpan
theorem _root_.solution {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (σ₀ : c.F →+* ℂ) (hσ₀ : GoodEmb c σ₀)
    (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ)) (hr : 1 ≤ r) (hA : l.A = 1)
    (hG : ∀ k k', ((U σ₀).X k).Gm = ((U σ₀).X k').Gm ∧ ((U σ₀).X k).ξ0 = ((U σ₀).X k').ξ0)
    (hP : ∀ k, GlobalTheory.Dict.HasPrinc ((U σ₀).X k) l.M)
    (hχ : ∀ a n, Dom a n → ∀ k, GlobalTheory.Dict.ChiOne ((U σ₀).X k) (laU (U σ₀) a n k))
    [StarRing (𝓞 E)] (nab : NabV Xo c) (hnab : IsNab Xo c nab) (bad : ℕ) (hbad : 0 < bad)
    (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hD : Dom a n) (hLP : LastPos Dw a)
    (hn : 8 * (Module.finrank ℚ E / 2) * (Dw.p + Dw.q) + 4 ≤ n) (ρ : ℝ)
    (hshort : ∀ Λ : GenLat E n, Λ.Unimod → Λ.TrivAt bad → ∀ P ∈ harmL (Dw := Dw) c Λ a,
      P ∈ Submodule.span c.F {Q | Q ∈ harmL (Dw := Dw) c Λ a ∧ GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightData.polyNorm c Q ≤ ρ}) :
    (cusp Xo c U a n : Set (Rul Xo c)) ⊆ Submodule.span c.F {f | f ∈ cusp Xo c U a n ∧
      ∃ (x0 : Fin n → LevQc Dw l) (La : GenLat E n) (N : ℕ) (P : MvPolynomial (LtN Dw n) c.F),
        Submodule.span (𝓞 E) (Set.range x0) = ⊤ ∧ La.Unimod ∧ La.TrivAt bad ∧ La.TrivAt l.M ∧
          La.LevOK N l.M ∧ P ∈ harmL c La a ∧ GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightData.polyNorm c P ≤ ρ ∧
          ∀ (p : TRing c.F) (y : FrPt Xo c p.R), thLaValAt Xo c nab (phiHat c (indPhi c x0)) La N P y (f p y)} := by
  have hC := GlobalTheory.chartIndependence_unconditional
  have h1 : 1 ≤ Dw.p + Dw.q := (hU σ₀ hσ₀).1 ▸ hr
  have hlaws := idCover_laws nab hnab bad n h1 n
  intro f hf
  refine Submodule.span_le.2 ?_ (cusp_sub_span U σ₀ hσ₀ hU hr hA hG hP hχ nab hnab bad hbad a n hD hLP hn hf)
  rintro g ⟨hgs, Λ, N, x0, P, hΛ, hb, hM, hO, hX, hPm, hrule⟩
  obtain ⟨m, cf, Q, hsum⟩ := Submodule.mem_span_set'.1 (hshort Λ hΛ hb P hPm)
  choose gs hgs1 hgs2 using fun i =>
    (hlaws.2.2.2.2.2 a hD Λ N x0 (Q i).1 hΛ hb hM hO hX (Q i).2.1).2
  have hlin := GlobalTheory.ShortRuleLinear.eq_sum_of_isShortRule hC Xo c (RawSpan.idCover nab n)
    (RawSpan.idCover_isLev nab n) hnab a Λ N x0 hΛ hM hO m cf (fun i => (Q i).1) g gs (fun i => (Q i).2.1) hgs hgs1
    (by rw [hsum]; exact hrule) hgs2
  have hX' := hX
  rw [decide_eq_true (rfl : n = n)] at hX'
  have hcusp := GlobalTheory.Dict.shortInCusp_cusp hC E H Dw l Xo c n (RawSpan.idCover nab n) r (fun σ => Unf.ofPj (U σ)) hr hU
    hlaws.1 hlaws.2.1 hlaws.2.2.1 hlaws.2.2.2.2.1 nab bad n a hD hLP
  rw [hlin]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have hβ := RawSpan.betaH_ne_zero (Dw := Dw) (c := c) Λ
  have hmem : betaH (Dw := Dw) c Λ • gs i ∈ {f | f ∈ cusp Xo c U a n ∧
      ∃ (x0 : Fin n → LevQc Dw l) (La : GenLat E n) (N : ℕ) (P : MvPolynomial (LtN Dw n) c.F),
        Submodule.span (𝓞 E) (Set.range x0) = ⊤ ∧ La.Unimod ∧ La.TrivAt bad ∧ La.TrivAt l.M ∧
          La.LevOK N l.M ∧ P ∈ harmL c La a ∧ GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightData.polyNorm c P ≤ ρ ∧
          ∀ (p : TRing c.F) (y : FrPt Xo c p.R), thLaValAt Xo c nab (phiHat c (indPhi c x0)) La N P y (f p y)} := by
    refine ⟨Submodule.smul_mem _ _ (hcusp ⟨hgs1 i, Λ, N, x0, (Q i).1, hΛ, hb, hM, hO, hX, (Q i).2.1, hgs2 i⟩),
      fun b => Submodule.Quotient.mk (x0 b), Λ, N, (Q i).1, RawSpan.span_mk_eq_top x0 hX', hΛ, hb, hM, hO, (Q i).2.1,
      (Q i).2.2, fun p y => ?_⟩
    rw [RawSpan.phiHat_indPhi_mk]
    exact RawSpan.thLaValAt_of_isShortRule nab hnab hΛ hM hO (Q i).2.1 x0 (hgs1 i) (hgs2 i) p y
  have e : gs i = (betaH (Dw := Dw) c Λ)⁻¹ • (betaH (Dw := Dw) c Λ • gs i) := by
    rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
end GlobalTheory.CovGmin.PrismSpan
