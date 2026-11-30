-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreMinimal_proof_e57517b8bf50
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:36:05.909767+00:00
-- url     : https://prove2.me/submissions/6063e3b1-cc67-40db-a08b-a7ce9e6187fe

import Mathlib
import Definitions.hex_1a.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocPointLoc
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_c4.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFibreMinimal
import Theorems.hex_19.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_full_8d5f762e8d7e
import Theorems.hex_d3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_full_ac03394930d4
import Theorems.hex_a9.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_full_b68354a103bc
import Theorems.hex_58.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_full_6e6f900afb9f
import Theorems.hex_ae.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_full_3e83791d07cb
import Theorems.hex_88.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_full_1ae94674fa8c
import Theorems.hex_5c.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_full_b71e103d3043
import Theorems.hex_56.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_full_2dd95aaf6200
import Theorems.hex_3c.hex_72.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_full_86bdbec1ad71
import Theorems.hex_8c.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_full_0f663b3745c8
import Theorems.hex_36.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_full_5a5c38a32bde
import Theorems.hex_3a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_full_0f2f0f58e172
import Theorems.hex_6f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_full_5ed47ff014e6
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_17.hex_08.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_full_6df51af375e0
import Theorems.hex_b1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_full_445a4fc5d4ad
import Theorems.hex_17.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_full_f0ce13bb1efa
import Theorems.hex_4e.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_full_8f84846f6911
import Theorems.hex_e5.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_full_6a25c94c4fbb
import Theorems.hex_c3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_full_d8fe33f0d33f
import Theorems.hex_1e.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_full_9a265befc0bd
import Theorems.hex_be.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_full_8a29ddac6ae8
import Theorems.hex_f2.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_full_ddb66bf62e3b
import Theorems.hex_a0.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_full_43857f204b40
import Theorems.hex_bd.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaContracted_full_172c369c81be
import Theorems.hex_15.hex_89.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_full_0a5670f550c6
import Theorems.hex_83.hex_15.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_full_6877e7527e38
import Theorems.hex_12.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_full_0c9654587864
import Theorems.hex_0b.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_full_d903e62f16ff
import Theorems.hex_6e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_full_96f7f7138ed3
import Theorems.hex_65.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_full_2a21a1de630e
import Theorems.hex_ff.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_full_5416d4f8697b
import Theorems.hex_56.hex_65.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_full_27b78af63e63
import Theorems.hex_a5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_full_3c31a3970a42
import Theorems.hex_fa.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumberLE_full_b510e8e83b66
import Theorems.hex_8a.hex_33.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_full_ee704963d4c9
import Theorems.hex_50.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_full_0c66abb922ae
import Theorems.hex_74.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_full_9be0f785df3c
import Theorems.hex_58.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_full_387bac3abff8
import Theorems.hex_cf.hex_82.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_full_76382d88c543
import Theorems.hex_53.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_full_d76226a470e7
import Theorems.hex_4b.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_full_6946d5894041
import Theorems.hex_48.hex_46.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_full_79815419df15
import Theorems.hex_01.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleFiniteSupport_full_d6a4a54ce7a1
import Theorems.hex_91.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleMul_full_367751a6f20c
import Theorems.hex_a4.hex_da.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EffectiveShift_full_223a2e4caf0f
import Theorems.hex_ee.hex_36.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_full_1343954b1686
import Theorems.hex_b9.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_full_2b57b4d2e6f6
import Theorems.hex_36.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_full_d5706813b6b6
import Theorems.hex_6d.hex_91.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericCycleCorresp_full_22d79644875a
import Theorems.hex_e8.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericDimBound_full_7918bed01704
import Theorems.hex_82.hex_85.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericFibProps_full_66d217133ee1
import Theorems.hex_23.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_full_d5874b23092e
import Theorems.hex_88.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_full_cc691bbcb599
import Theorems.hex_cf.hex_27.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_full_7edb3c42e515
import Theorems.hex_a6.hex_98.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_full_691111804308
import Theorems.hex_98.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_full_f4fcd26110e0
import Theorems.hex_bb.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_full_2dc75e0b6f64
import Theorems.hex_6a.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAddFirst_full_7b3fe873157e
import Theorems.hex_7e.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_full_e4a37910a9db
import Theorems.hex_cb.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_full_168c8be204f7
import Theorems.hex_1c.hex_36.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_full_2a840cdbfb6a
import Theorems.hex_61.hex_03.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MaximalIdealHeightFG_full_f637d4f2f285
import Theorems.hex_ba.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MinimalPrimeMultiHomog_full_5c18f995faa6
import Theorems.hex_b6.hex_25.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_full_5651e788a99f
import Theorems.hex_61.hex_59.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_full_a6913b264424
import Theorems.hex_5b.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_full_79502d829842
import Theorems.hex_84.hex_39.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_full_2db4fff2cfec
import Theorems.hex_5b.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_full_9f97c7a61be3
import Theorems.hex_b3.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Representative_full_84d682538147
import Theorems.hex_3b.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ShiftByUniformiser_full_80ad0f2a9b70
import Theorems.hex_ff.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_full_8fe07c1aa7fb
import Theorems.hex_db.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_full_e8abe55b867c
import Theorems.hex_d7.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_full_47011ebc762b
import Theorems.hex_0c.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_full_2811bc85ebb5
import Theorems.hex_36.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_full_77390cb64252
import Theorems.hex_d3.hex_94.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_full_bee9ac9009be
import Theorems.hex_96.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_full_07a10348de93
import Theorems.hex_e8.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialQuotDim_full_95b03c96e5cd
import Theorems.hex_82.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SupSpanMultiHomog_full_d040b0af54bf
import Theorems.hex_b8.hex_56.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_full_dd96a1e44d7a
import Theorems.hex_8b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_UniformiserCase_full_e63a9be032be
import Theorems.hex_67.hex_31.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_comap_liftForm_facts_3c10203679d9
import Theorems.hex_d7.hex_64.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomogIdeal_blowUpOf_82c52e9c4e5f
import Theorems.hex_ca.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_liftForm_0010deaac07c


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
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace BlowUpOverLocFibreMinimal
theorem _root_.solution (h₁ : BlowUpOverLocPointLoc.Statement.{u})
    (h₂ : BlowUpLocRingInj.Statement.{u}) : BlowUpOverLocFibreMinimal.Statement.{u} := by
  intro O _ _ _ K _ _ ι _ J _ P n hP N u hu hu' c x hx hxP W hWmin hWrel W' hW'p hW'h hW'r hW'le hW'c
  have := hP.multiProj.isPrime
  have hxW : x ∈ W := hWmin.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
  have hxW' : liftForm x ∈ W' := by
    rw [← Ideal.mem_comap, hW'c]
    exact hxW
  have hle : blowUpOf P u ⊔ Ideal.span {liftForm x} ≤ W' :=
    sup_le hW'le ((Ideal.span_singleton_le_iff_mem _).mpr hxW')
  refine ⟨⟨hW'p, hle⟩, fun Q hQ hQW' => ?_⟩
  have := hQ.1
  obtain ⟨Q₀, hQ₀min, hQ₀Q⟩ := Ideal.exists_minimalPrimes_le hQ.2
  have hQ₀W' : Q₀ ≤ W' := hQ₀Q.trans hQW'
  have hQ₀p : Q₀.IsPrime := hQ₀min.1.1
  have hQ₀h : IsMultiHomogIdeal Q₀ :=
    MinimalPrimeMultiHomog.full O (Option K) (extIdx ι J) _ Q₀
      (SupSpanMultiHomog.full O (Option K) (extIdx ι J) _ _ (liftMDeg c)
        (isMultiHomogIdeal_blowUpOf hP.multiProj.multiHomog N u hu) (isMultiHomog_liftForm hx)) hQ₀min
  have hQ₀r : IsRelevant Q₀ := fun k => by
    obtain ⟨i, hi⟩ := hW'r k
    exact ⟨i, fun h => hi (hQ₀W' h)⟩
  have hQ₀le : blowUpOf P u ≤ Q₀ := le_sup_left.trans hQ₀min.1.2
  have hQ₀c : Q₀.comap (liftForm (ι := ι) (J := J) (R := O)) = W := by
    obtain ⟨hcp, hPc, -, -⟩ := comap_liftForm_facts hQ₀p hQ₀le hQ₀r
    have hxc : x ∈ Q₀.comap (liftForm (ι := ι) (J := J) (R := O)) :=
      hQ₀min.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hcW : Q₀.comap (liftForm (ι := ι) (J := J) (R := O)) ≤ W := hW'c ▸ Ideal.comap_mono hQ₀W'
    exact le_antisymm hcW (hWmin.2 ⟨hcp, sup_le hPc ((Ideal.span_singleton_le_iff_mem _).mpr hxc)⟩ hcW)
  obtain ⟨h, 𝔫, h𝔫, hl⟩ :=
    h₁ O K ι J P n hP N u hu hu' c x hx hxP W hWmin hWrel W' hW'p hW'h hW'r hW'le hW'c
  obtain ⟨h₀, 𝔮, h𝔮, hl₀⟩ :=
    h₁ O K ι J P n hP N u hu hu' c x hx hxP W hWmin hWrel Q₀ hQ₀p hQ₀h hQ₀r hQ₀le hQ₀c
  have hsub : blowUpLocRing P u W' ≤ blowUpLocRing P u Q₀ := by
    refine Subring.closure_mono ?_
    rintro z ⟨b, F, G, hF, hG, hGW', hz⟩
    exact ⟨b, F, G, hF, hG, fun hGQ => hGW' (hQ₀W' hGQ), hz⟩
  let _ := (Subring.inclusion h).toAlgebra
  let _ := (Subring.inclusion h₀).toAlgebra
  have := h𝔫.isPrime
  have := h𝔮.isPrime
  have : IsLocalization.AtPrime (blowUpLocRing P u W') 𝔫 := hl
  have : IsLocalization.AtPrime (blowUpLocRing P u Q₀) 𝔮 := hl₀
  have : IsLocalRing (blowUpLocRing P u Q₀) := IsLocalization.AtPrime.isLocalRing _ 𝔮
  have hq : 𝔮 ≤ 𝔫 := by
    intro s hs
    by_contra hsn
    have hu1 : IsUnit (algebraMap (blowUpOverLoc P W u) (blowUpLocRing P u W') s) :=
      IsLocalization.map_units (M := 𝔫.primeCompl) _ ⟨s, hsn⟩
    have hu2 : IsUnit (algebraMap (blowUpOverLoc P W u) (blowUpLocRing P u Q₀) s) :=
      hu1.map (Subring.inclusion hsub)
    have hmem := (IsLocalization.AtPrime.to_map_mem_maximal_iff (blowUpLocRing P u Q₀) 𝔮 s).mpr hs
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem hu2
  have hqn : 𝔮 = 𝔫 := h𝔮.eq_of_le h𝔫.ne_top hq
  have hsup : blowUpLocRing P u Q₀ ≤ blowUpLocRing P u W' := by
    intro z hz
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl
      (⟨z, hz⟩ : blowUpLocRing P u Q₀)
    replace hbs : IsLocalization.mk' (blowUpLocRing P u Q₀) b s = ⟨z, hz⟩ := hbs
    have hs : (s : blowUpOverLoc P W u) ∈ 𝔫.primeCompl := hqn ▸ s.2
    obtain ⟨v, hv⟩ : IsUnit (algebraMap (blowUpOverLoc P W u) (blowUpLocRing P u W') s) :=
      IsLocalization.map_units (M := 𝔫.primeCompl) _ ⟨s, hs⟩
    have e1 : z * ((s : blowUpOverLoc P W u) : FractionRing (MRing ι O ⧸ P)) =
        ((b : blowUpOverLoc P W u) : FractionRing (MRing ι O ⧸ P)) := by
      have := congrArg Subtype.val (IsLocalization.mk'_spec (blowUpLocRing P u Q₀) b s)
      rw [hbs] at this
      exact this
    have e2 : ((s : blowUpOverLoc P W u) : FractionRing (MRing ι O ⧸ P)) *
        (((v⁻¹ : (blowUpLocRing P u W')ˣ) : blowUpLocRing P u W') : FractionRing (MRing ι O ⧸ P)) = 1 := by
      have := congrArg Subtype.val v.mul_inv
      rw [hv] at this
      exact this
    have e3 : z = ((algebraMap (blowUpOverLoc P W u) (blowUpLocRing P u W') b *
        ((v⁻¹ : (blowUpLocRing P u W')ˣ) : blowUpLocRing P u W') : blowUpLocRing P u W') :
          FractionRing (MRing ι O ⧸ P)) := by
      rw [Subring.coe_mul, ← mul_one z, ← e2, ← mul_assoc, e1]
      rfl
    rw [e3]
    exact Subtype.property _
  have heq : Q₀ = W' :=
    h₂ O K ι J P u Q₀ W' hQ₀p hQ₀h hQ₀r hQ₀le hW'p hW'h hW'r hW'le (le_antisymm hsup hsub)
  rw [← heq]
  exact hQ₀Q
end BlowUpOverLocFibreMinimal
end GroundTheory.Heights₂.Heights.NumbersDVR
