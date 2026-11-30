-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.minors_DD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:56:37.614857+00:00
-- url     : https://prove2.me/submissions/5cb9a7bd-6f63-417c-8953-336c43b57f5c

import Definitions.hex_ef.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HalfRatioLeSegmentBaseOfStd
import Definitions.hex_c1.hex_b0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_IsTestGTranslate
import Definitions.hex_69.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_DerivSmulConstAll
import Definitions.hex_f6.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_CoefficientIntegralPointwise
import Definitions.hex_1a.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HsInnerSmulSmul
import Definitions.hex_b0.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut4
import Definitions.hex_bf.hex_cb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SepMinors
import Theorems.hex_65.hex_6d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_sep_minors
import Theorems.hex_07.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gi_of
import Theorems.hex_04.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_pq_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_19.hex_a6.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_beInt_int_mixed
import Theorems.hex_d3.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_beInt_integrable_of
import Theorems.hex_c3.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_beta_val
import Theorems.hex_42.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_beta_zero
import Theorems.hex_7d.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_dd_mem
import Theorems.hex_f5.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_half_ratio_le_segment_base_of_std
import Theorems.hex_e4.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_hs_ext
import Theorems.hex_ff.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_incc_dd
import Theorems.hex_c2.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_jcont_of
import Theorems.hex_d2.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_lemB_of
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (hIn : UnitaryGroupStructuralFacts) (hXi : XiExists) (hSm : StSmooth) (h0cut : StCut0) (h1p : StCut1p)
    (h2 : StCut2) (h3 : StCut3) (h4cut : StCut4) (hBI : StBetaInf) (hSB : StSymBeta) (h4c : StInvCC)
    (hInv : StInvGroup) (hD1 : StBeEquiv) (h0 : StSchurG) (h1 : StPairs) (h1' : StBeConv) (hW : StSchurW)
    (hF : StFrame) (h9g : StDichoG) (h9w : StDichoW) (h10 : StMixed)
    (D : RealPlaceData k r Wp Wp) (X : SigData k r) (hD : IsDiag D) (hX : SqIntG D X) (ha : aM k r ≤ X.a) :
    ∀ u₁ ∈ DDinf D X, ∀ u₂ ∈ DDinf D X, ∀ u₃ ∈ DDinf D X, ∀ u₄ ∈ DDinf D X, ∀ e₁ e₂ e₃ e₄ : Wp,
      Mn D X u₁ u₂ u₃ u₄ e₁ e₂ e₃ e₄ = 0 := by
  have hA := half_ratio_le_segment_base_of_std D.k_pos ha
  have ha0 : 0 ≤ X.a := le_trans (by unfold aM nR; positivity) ha
  have hV : ∀ u ∈ DDinf D X, u ∈ Vfl X := by
    rintro u ⟨φ, hφ, rfl⟩; exact dd_mem D X ha0 hφ
  obtain ⟨d, hd⟩ := h0 k r Wp D X hD hX
  obtain ⟨c, hc, hcB⟩ := lemB_of hIn hXi D hA
  obtain ⟨γ, hγ⟩ := hF k r D.z D.k_pos D.z_mem D.T_pos
  have hI := beInt_integrable_of D X hD hX ha h0 h1 h1'
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.1.ne'
  have hzero : (∀ a₁ ∈ DDinf D X, ∀ a₂ ∈ DDinf D X, ∀ η x : Wp, ⟪η, beOp D X a₁ a₂ x⟫_ℂ = 0) →
      ∀ u₁ ∈ DDinf D X, ∀ u₂ ∈ DDinf D X, ∀ u₃ ∈ DDinf D X, ∀ u₄ ∈ DDinf D X, ∀ e₁ e₂ e₃ e₄ : Wp,
        Mn D X u₁ u₂ u₃ u₄ e₁ e₂ e₃ e₄ = 0 := by
    intro hz u₁ hu₁ u₂ hu₂ u₃ hu₃ u₄ hu₄ e₁ e₂ e₃ e₄
    simp only [Mn, hz u₁ hu₁ u₂ hu₂, hz u₁ hu₁ u₄ hu₄, zero_mul, sub_zero]
  rcases h9g k r Wp D X hD hX γ hγ with hZ | ⟨C, hC1, hC2⟩
  · apply hzero
    intro a₁ ha₁ a₂ ha₂ η x
    have i11 := incc_dd hSm D X hD hX ha ha₁ ha₁
    have i22 := incc_dd hSm D X hD hX ha ha₂ ha₂
    have hAA : (ContinuousLinearMap.adjoint (beOp D X a₁ a₂)).comp (beOp D X a₁ a₂) = 0 := by
      apply hs_ext
      intro X₀
      have v1 := beta_val h1p h2 hBI hXi D X hD hd hA hcB (mc X a₁ a₁) a₁ a₁ a₂ a₂ X₀ (fun g _ => rfl)
        i11 i22 (hI _ (hV _ ha₁) _ (hV _ ha₂)) (hI _ (hV _ ha₁) _ (hV _ ha₂))
      have sym := hSB k r Wp D X hD hX γ hγ _ hA (jcont_of hIn D hA) (mc X a₁ a₁)
        (fun g => mc X a₂ a₂ g • X₀) i11 (h1p k r Wp _ 5 _ X₀ i22)
      rw [beta_zero h3 hInv h1p hBI hXi D X hD hX hA hcB γ hγ hZ a₁ a₁ a₂ a₂ X₀
        ((h4c k r Wp D X hD hX γ hγ).2 _ 5 _ i11) i22, v1] at sym
      have h5 : hsInner ((ContinuousLinearMap.adjoint (beOp D X a₁ a₂)).comp (beOp D X a₁ a₂)) X₀ = 0 := by
        rcases mul_eq_zero.1 sym.symm with h | h
        · exact absurd h hc'
        · exact (div_eq_zero_iff.1 h).resolve_right hd'
      rw [h5]
      unfold hsInner
      rw [show hsVec (0 : Wp →L[ℂ] Wp) = 0 by ext i; simp [hsVec], inner_zero_right]
    have hAx : beOp D X a₁ a₂ x = 0 := by
      have h5 : ⟪beOp D X a₁ a₂ x, beOp D X a₁ a₂ x⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hAA]
        simp
      exact inner_self_eq_zero.1 h5
    rw [hAx, inner_zero_right]
  · have hCm : ∀ u ∈ Vfl X, C u ∈ VflA X (X.a - AG k r - 1) := h10 k r Wp D X hD hX γ hγ ha C hC1
    have gi : ∀ a₁ ∈ DDinf D X, ∀ a₂ ∈ DDinf D X, ∀ b₁ ∈ DDinf D X, ∀ b₂ ∈ DDinf D X,
        (ContinuousLinearMap.adjoint (beOp D X b₁ b₂)).comp (beOp D X a₁ a₂) =
          (ContinuousLinearMap.adjoint (beOp D X (C a₁) b₂)).comp (beOp D X (C b₁) a₂) :=
      fun a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ => gi_of hIn hXi hSm h1p h2 hBI hSB h4c h0 h1 h1' D X hD hX ha hd hc hcB
        γ hγ C hC1 hCm ha₁ ha₂ hb₁ hb₂
    have hIC : ∀ a₁ ∈ DDinf D X, ∀ b₂ ∈ DDinf D X, Integrable (beInt D X (C a₁) b₂) (D.μW.prod D.μN) :=
      fun a₁ ha₁ b₂ hb₂ => beInt_int_mixed D X hD hX ha h0 h1 h1' (hCm _ (hV _ ha₁)) (hV _ hb₂)
    have hPQ := fun {a₁ a₂ b₁ b₂ : X.Hs} (ha₁ : a₁ ∈ DDinf D X) (ha₂ : a₂ ∈ DDinf D X)
        (hb₁ : b₁ ∈ DDinf D X) (hb₂ : b₂ ∈ DDinf D X) =>
      h4cut hW k r Wp D hD γ (beOp D X b₁ b₂) (beOp D X a₁ a₂) (beOp D X (C a₁) b₂) (beOp D X (C b₁) a₂)
        (fun h hh => pq_of h0cut hInv hD1 D X hD hX γ hγ C hC2
          (fun a₁ ha₁ a₂ ha₂ => hI _ (hV _ ha₁) _ (hV _ ha₂)) hIC gi ha₁ ha₂ hb₁ hb₂ hh)
    rcases h9w k r Wp D X hD hX γ hγ with hZW | ⟨C₀, hC₀1, -⟩
    · apply hzero
      intro a₁ ha₁ a₂ ha₂ η x
      have h4 := (hPQ ha₁ ha₂ ha₁ ha₂).1 hZW x x η η
      rw [← inner_conj_symm (beOp D X a₁ a₂ x) η, Complex.mul_conj] at h4
      have h6 : Complex.normSq ⟪η, beOp D X a₁ a₂ x⟫_ℂ = 0 := by exact_mod_cast h4
      exact Complex.normSq_eq_zero.1 h6
    · intro u₁ hu₁ u₂ hu₂ u₃ hu₃ u₄ hu₄ e₁ e₂ e₃ e₄
      have hsep := sep_minors ({u : X.Hs // u ∈ DDinf D X} × Wp)
        (fun A B => ⟪A.2, beOp D X A.1.1 B.1.1 B.2⟫_ℂ)
        (fun A F => ⟪A.2, C₀ (beOp D X (C A.1.1) F.1.1 F.2)⟫_ℂ)
        (fun B E => ⟪C₀ (beOp D X (C E.1.1) B.1.1 B.2), E.2⟫_ℂ)
        (fun A B E F => by
          have h4 := (hPQ A.1.2 B.1.2 E.1.2 F.1.2).2 C₀ hC₀1 B.2 F.2 E.2 A.2
          rw [← h4, ← starRingEnd_apply, inner_conj_symm])
        (⟨u₁, hu₁⟩, e₁) (⟨u₂, hu₂⟩, e₂) (⟨u₃, hu₃⟩, e₃) (⟨u₄, hu₄⟩, e₄)
      exact sub_eq_zero.2 hsep
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
