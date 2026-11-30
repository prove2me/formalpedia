-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_proof_0e338982992c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:15:53.286203+00:00
-- url     : https://prove2.me/submissions/c760b55b-8ec6-46d5-a434-b2fdfca97fc2

import Mathlib
import Definitions.hex_2e.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFamilyFiniteCut
import Definitions.hex_ac.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingIso
import Definitions.hex_9b.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocalChart
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
import Definitions.hex_52.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingIsLocal
import Definitions.hex_88.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingNoetherian
import Definitions.hex_49.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingDimLe
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_31.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFibreFinite
import Theorems.hex_4c.hex_13.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_eq_of_le_of_mem_fibre_ce94efe3ddb8
import Theorems.hex_7d.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpDecomposition_proof_b4e6cb9e488f
import Theorems.hex_64.hex_db.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpLocRingIso_proof_5cfc45b6210d
import Theorems.hex_80.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpLocalChart_proof_fd5cbf2af6f5
import Theorems.hex_f3.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpModel_proof_fb0e574579b4
import Theorems.hex_0b.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_proof_2078caeb67c4
import Theorems.hex_1d.hex_63.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimensionInequalityOneGenerator_proof_93f0813fac2e
import Theorems.hex_4a.hex_84.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimensionInequality_proof_859d4d5804d4
import Theorems.hex_99.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingDimLe_proof_8968aad88494
import Theorems.hex_26.hex_15.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingIsLocal_proof_8e011bebbdfd
import Theorems.hex_27.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingLocal_proof_56cc4fc2aa55
import Theorems.hex_1b.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingMem_proof_dab172b54b86
import Theorems.hex_34.hex_82.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingNoetherian_proof_9857bc3e5586
import Theorems.hex_06.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MinimalPrimeMultiHomog_proof_00f169244e2b
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_62.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_proof_5052a3ab7930
import Theorems.hex_8f.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PolynomialDimensionInequality_proof_89ba4b9d3891
import Theorems.hex_e8.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PolynomialPrimeOverZeroHeight_proof_17c289546d57
import Theorems.hex_9e.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_QuotientHeightAddOne_proof_4b05c001e684
import Theorems.hex_70.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ReesAlgebraDim_proof_1bf2fe786d2b
import Theorems.hex_27.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_proof_bd738eb41ba7
import Theorems.hex_0c.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SupSpanMultiHomog_proof_861d53cbe2c3
import Theorems.hex_d7.hex_64.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomogIdeal_blowUpOf_82c52e9c4e5f
import Theorems.hex_ca.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_liftForm_0010deaac07c
import Theorems.hex_1d.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_liftForm_mem_blowUpOf_d5667072f554


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
open BlowUpOverLocFibreFinite
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace BlowUpOverLocFibreFinite
theorem _root_.solution : BlowUpOverLocFibreFinite.Statement.{u} := by
  intro O _ _ _ K _ _ ι _ J _ P n hP N u hu hu' c x hx hxP W hWmin hWrel
  have hPp : P.IsPrime := hP.multiProj.isPrime
  obtain ⟨-, hNoeth, hDim⟩ := HomLocRingLocal.proof (HomLocRingIsLocal.proof HomLocRingMem.proof)
    (HomLocRingNoetherian.proof HomLocRingMem.proof)
    (HomLocRingDimLe.proof HomLocRingMem.proof (HomLocRingIsLocal.proof HomLocRingMem.proof))
    O K ι P hP.multiProj c x hx hxP W hWmin hWrel
  have hWp : W.IsPrime := hWmin.1.1
  have hPW : P ≤ W := le_sup_left.trans hWmin.1.2
  have hxW : x ∈ W := hWmin.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have hI : IsMultiHomogIdeal (blowUpOf P u ⊔ Ideal.span {liftForm (J := J) x}) :=
    SupSpanMultiHomog.proof O (Option K) (extIdx ι J) (blowUpOf P u) (liftForm x) (liftMDeg c)
      (isMultiHomogIdeal_blowUpOf hP.multiProj.multiHomog N u hu) (isMultiHomog_liftForm hx)
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing _
    (blowUpOf P u ⊔ Ideal.span {liftForm (J := J) x})).subset ?_
  rintro Q ⟨hQp, hQh, hQr, hQle, hQW⟩
  have hxQ : liftForm x ∈ Q := by
    rw [← Ideal.mem_comap, hQW]
    exact hxW
  refine ⟨⟨hQp, sup_le hQle ((Ideal.span_singleton_le_iff_mem _).mpr hxQ)⟩, fun Q' hQ' hQ'Q => ?_⟩
  haveI := hQ'.1
  obtain ⟨Q₀, hQ₀, hQ₀Q'⟩ := Ideal.exists_minimalPrimes_le hQ'.2
  have hQ₀p : Q₀.IsPrime := hQ₀.1.1
  have hQ₀Q : Q₀ ≤ Q := hQ₀Q'.trans hQ'Q
  have hQ₀h := MinimalPrimeMultiHomog.proof O (Option K) (extIdx ι J) _ Q₀ hI hQ₀
  have hQ₀r : IsRelevant Q₀ := fun o =>
    let ⟨i, hi⟩ := hQr o
    ⟨i, fun h => hi (hQ₀Q h)⟩
  have hQ₀le : blowUpOf P u ≤ Q₀ := le_sup_left.trans hQ₀.1.2
  have hQ₀W : Q₀.comap (liftForm (ι := ι) (J := J) (R := O)) = W := by
    have hle : Q₀.comap (liftForm (ι := ι) (J := J) (R := O)) ≤ W := hQW ▸ Ideal.comap_mono hQ₀Q
    refine le_antisymm hle (hWmin.2 ⟨Ideal.comap_isPrime _ _,
      sup_le (fun p hp => hQ₀le (liftForm_mem_blowUpOf hp)) ?_⟩ hle)
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact hQ₀.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have h := eq_of_le_of_mem_fibre P W hNoeth hDim hWp hPW hWrel N u hu c x hx hxP hxW
    ⟨hQ₀p, hQ₀h, hQ₀r, hQ₀le, hQ₀W⟩ ⟨hQp, hQh, hQr, hQle, hQW⟩ hQ₀Q
  exact h ▸ hQ₀Q'
end BlowUpOverLocFibreFinite
end GroundTheory.Heights₂.Heights.NumbersDVR
