-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_localChange_of_vectorSpace_626a1b81b826
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T20:09:06.618394+00:00
-- url     : https://prove2.me/submissions/8111d44e-a0d0-4f86-ad73-92b1d0213781

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_64.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_OneBlockIdealEqComapProjIdeal
import Definitions.hex_6d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_EvalConeChartMonomialNeZeroMore
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_ab.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsFormOfMemChartRing
import Definitions.hex_cf.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsWeightedHomogeneousAeval
import Definitions.hex_b3.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LocalChangeOfVectorSpace
import Theorems.hex_47.hex_57.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_sectionVal_ne_zero_80141eb069f1
import Theorems.hex_b6.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_toFun_ne_zero_88a1d5a92167
import Theorems.hex_24.hex_be.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_supNormLE_cast_350c0c00c8b3
import Theorems.hex_8d.hex_47.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_sectionVal_mem_chartLat_4b855423f822
import Theorems.hex_46.hex_68.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionInjectivityEquivalence_funFieldEquiv_aeval_177c06d9efd6
import Theorems.hex_b0.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_ChartFormsAlt_proof_20f45a120250
import Theorems.hex_59.hex_02.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_symm_conePoints_cdac442ac8de
import Theorems.hex_e2.hex_13.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_mkF_11dd0b252176
import Theorems.hex_47.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_toFun_1ac65f6dd72f
import Theorems.hex_e7.hex_22.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_hermLine_pow_metric_3a5cd82fc8d2
import Theorems.hex_a9.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_powDivStd_eq_01081adce247
import Theorems.hex_81.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_twistPow_deg_f99d9fdb283d
import Theorems.hex_99.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_twistPow_metric_b6d4d757a33f
import Theorems.hex_a4.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_SectionInjectivity_evalCone_chartMonomial_ne_zero_af6a06a6bc14
import Theorems.hex_21.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_SectionInjectivity_proof_6840946bc339
import Theorems.hex_78.hex_50.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_evalCone_chartMonomial_ne_zero_504e49938418
import Theorems.hex_d9.hex_93.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_mkF_eq_of_mem_c6a1a6b1f6e0
import Theorems.hex_f4.hex_49.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_proof_2216872fd496
import Theorems.hex_a3.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_SmallSections_proof_c35f9e518aa3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ chartLat)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionInjectivityEquivalence
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionInjectivityEquivalence
theorem _root_.solution (hA : GroundTheory.Heights₂.Heights.SectionInjectivity.Statement)
    (hS : GroundTheory.Heights₂.Heights.SmallSections.Statement) : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionInjectivity.Statement := by
  intro ι _ _ n P M k q a C hkq ha e he0 heC D hD G Γ m
  have hsv : sectionVal e ≠ 0 := sectionVal_ne_zero e he0
  refine ⟨fun s₁ _ s₂ _ h ↦ mul_right_cancel₀ (pow_ne_zero _ hsv) h, fun s hs ↦ ?_⟩
  obtain ⟨F, hF, rfl, hbd⟩ := hs
  set N := twistPow M (q - k) a C with hN
  set D₁ := AddBlockData.toObjects D
  obtain ⟨sF, hsF⟩ := (hS ι n P D₁).1 m F hF
  have hsmall := (hS ι n P D₁).2 N hD.symm G.d G.g G.isFormSystem Γ.r Γ.f Γ.δ Γ.isHomogGenerators
    m F hF
  have hpts : D₁.extPoints = conePoints D.ext ℂ := AddBlockEq.addBlockEquiv_symm_conePoints D
  have hbd₁ : ∀ w ∈ D₁.extPoints,
      ‖eval₂ (Int.castRingHom ℂ) (D₁.newPart w) F‖ ≤ D₁.plusMetric N G.d G.g Γ.f Γ.δ w ^ m := by
    intro w hw
    rw [hpts] at hw
    exact hbd w hw
  set t := a * m with ht
  set L := ((M.pow (q - k)).mul (HermLine.standard n)).pow t with hL
  have hdeg : m • D₁.deg = L.deg := by
    show m • D.deg = _
    rw [hD, twistPow_deg]
    funext b
    simp only [hL, HermLine.pow, HermLine.mul, Pi.smul_apply, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, ht]
    push_cast
    ring
  set sA := sF.cast hdeg
  have hsA : sA.SupNormLE L (-(t * C)) := by
    intro z hz c d' ε hform hzc
    have hmk : P.mkF ε = sF.toFun * P.mkF (chartMonomial c d') :=
      SectionSmall.mkF_eq_of_mem sF hform.2
    rw [hsF] at hmk
    have hb := (hsmall ε (chartMonomial c d') hmk).2 hbd₁ z hz
    have hμ := norm_pos_iff.mpr (GroundTheory.Heights₂.Heights.SectionInjectivity.evalCone_chartMonomial_ne_zero hzc d')
    have hLz := L.metric_pos z hz.1
    have hNm : N.metric z ^ m = Real.exp (-(t * C)) * L.metric z := by
      rw [hN, twistPow_metric, mul_pow, ← Real.exp_nat_mul, hL, hermLine_pow_metric, hermLine_pow_metric,
        ← pow_mul, ht]
      congr 2
      push_cast
      ring
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hb
      _ = _ := by rw [hNm]; ring
  set e' := e.cast (congrArg HermLine.deg (powDivStd_eq M k)) with he'_def
  have he' : e'.SupNormLE ((M.pow k).mul (HermLine.standard n).inv) C := supNormLE_cast (powDivStd_eq M k) e heC
  have he'0 : e'.toFun ≠ 0 := toFun_ne_zero e' he0
  obtain ⟨s', hs'val, hs'sup⟩ := (hA ι n P M k q hkq e' C he'0 he' t).1 sA hsA
  have h1 : funFieldEquiv P sA.toFun = aeval D.x F := by
    show funFieldEquiv P sF.toFun = _
    rw [hsF]
    exact funFieldEquiv_aeval D F
  have h2 : funFieldEquiv P e'.toFun = sectionVal e := funFieldEquiv_toFun e
  have hx : aeval D.x F * sectionVal e ^ t = sectionVal s' := by
    rw [← funFieldEquiv_toFun s', hs'val, map_mul, map_pow, h1, h2]
  rw [hx]
  refine ⟨sectionVal_mem_chartLat s' (a * q * m) M.deg fun b ↦ ?_, ?_⟩
  · show ((q * t) • M.deg) b = _
    simp only [Pi.smul_apply, nsmul_eq_mul, ht]
    push_cast
    ring
  · intro g f dg df _ _ _ hval z hz
    have hmk : P.mkF g = s'.toFun * P.mkF f := by
      apply (funFieldEquiv P).injective
      rw [map_mul, funFieldEquiv_mkF, funFieldEquiv_mkF, funFieldEquiv_toFun]
      exact hval
    have h := (SectionSmall.proof ι n P (M.pow (q * t)) s').1 0 hs'sup g f hmk z hz
    rw [Real.exp_zero, one_mul, hermLine_pow_metric] at h
    rwa [show q * t = a * q * m by rw [ht]; ring] at h
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionInjectivityEquivalence
