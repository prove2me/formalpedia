-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.ker_D_eq_kLowSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:50:21.194811+00:00
-- url     : https://prove2.me/submissions/df078fe7-81d7-46cd-84a3-88fd16eda1f5

import Definitions.hex_ba.hex_0d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LoweringSpanDiagStable
import Definitions.hex_0a.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Transported
import Definitions.hex_89.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SecondKernelCoupled
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_43.hex_58.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GeneratedSubStable
import Theorems.hex_ea.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_generatedSub_stable
import Theorems.hex_ac.hex_e1.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_casimir_scalar_on_generated
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_68.hex_0f.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_dOp__comm_diagE_7f96b23c099e
import Theorems.hex_14.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_lowestKType_casimir_cone
import Theorems.hex_16.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_diagAction_commutator
import Theorems.hex_83.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_exists_highestWeight_in_stable
import Theorems.hex_fa.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_highestWeight_uniqueness
import Theorems.hex_93.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_line_deg
import Theorems.hex_a1.hex_5f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_line_exists
import Theorems.hex_d0.hex_a8.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_line_ker
import Theorems.hex_8f.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_loweringSpan_kStable
import Theorems.hex_10.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_mem_highestWeightSub_iff
import Theorems.hex_f7.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_mem_tensorFock_of_coeffs
import Theorems.hex_11.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tensorFock_diagAction_stable
import Theorems.hex_3e.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tensorFock_finiteDimensional
import Theorems.hex_68.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tensorFock_mono
import Theorems.hex_03.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tensorForm_diagAction_adjoint
import Theorems.hex_87.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tensorForm_smul_left
import Theorems.hex_ca.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_cpT_cmT_isCAR
import Theorems.hex_0d.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_dOp_comm_diagE
import Theorems.hex_f6.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_eT_commutesCAR
import Theorems.hex_14.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_eT_isGlRep
import Theorems.hex_35.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_layer
import Theorems.hex_b0.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_genSub_eq_iSup_layer
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
import Theorems.hex_95.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_kLowSpan_le
import Theorems.hex_32.hex_d1.Thm_ReciprocityTheory_ChartRestriction_DS_khw_lowK_mem
import Theorems.hex_c5.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_layer_kStable
import Theorems.hex_b4.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_layer_mono
import Theorems.hex_e5.hex_24.Thm_ReciprocityTheory_ChartRestriction_DS_physSub_stable
import Theorems.hex_d8.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_self_mem_kLowSpan
import Theorems.hex_c7.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_tcoef_mem
import Theorems.hex_37.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_tform_add_left
import Theorems.hex_f2.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_tform_conj
import Theorems.hex_27.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_tform_self_re_pos
import Theorems.hex_34.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_tform_sum_left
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ε : Fin n → Bool} {lam : Fin n → ℝ} {h : ℝ}
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
    {E : Fin n → Fin n → Module.End ℂ D} {V : Submodule ℂ D}
    (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v)
    (hint : ∀ a, ∃ m : ℤ, lam a - ((n : ℝ) - 1) / 2 = (m : ℝ)) (hanti : StrictAnti lam)
    (hgap : GapAtLeast ε lam h) (hthr : thrStar ε < h) (hp : 1 ≤ pOf ε) (hq : 1 ≤ qOf ε) :
    ∃ z : TensorProduct ℂ D (Fock n), z ≠ 0 ∧ z ∈ tensFock V ∧
      IsKHWVec ε (diagE ε (eT E) cpT cmT) (gaW ε lam) z ∧
      z ∈ LinearMap.range (TensorProduct.map V.subtype (⋀[ℂ]^(sDeg ε) (Fin n × Fin n → ℂ)).subtype) ∧
      LinearMap.ker (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) ⊓ tensFock (genSub E V) ⊓ physicalSubspace ε =
        kLowSpan ε (diagE ε (eT E) cpT cmT) z ∧
      IsKIrrHW ε (diagE ε (eT E) cpT cmT) (gaW ε lam) (kLowSpan ε (diagE ε (eT E) cpT cmT) z) := by
  classical
  have hE : IsGlRep E := hD.glRep
  have hU : IsInfUnitary ε E := isInfUnitary_of_isDerivedOn hσ hD
  have e : (min (pOf ε) (qOf ε) : ℝ) = (S7.q0 ε : ℝ) := by simp [S7.q0, Nat.cast_min]
  have hbig : max ((n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1)
      (16 * (n : ℝ) * (min (pOf ε) (qOf ε) : ℝ) + 8 * Real.sqrt (2 * (min (pOf ε) (qOf ε) : ℝ))) < h := by
    rw [e]; exact hthr
  have hstd : StdGap ε lam := ⟨hanti, h, hgap, lt_of_le_of_lt (le_max_left _ _) hbig⟩
  have hcone : ∀ (μ : Fin n → ℝ) (w : D), w ∈ genSub E V → w ≠ 0 → IsKHWVec ε E μ w →
      Lap.LemK.InRootCone (μ - lowK ε lam) :=
    Lap.LemK.lowestKType_casimir_cone n ε lam h H σ D E V hσ hD hV hc hVK hint hanti hgap hbig hp hq
  have hcas : ∀ v ∈ genSub E V, casimir E v = ((casVal lam : ℝ) : ℂ) • v := casimir_scalar_on_generated hE hc
  have hlowK : ∀ w ∈ genSub E V, IsKHWVec ε E (lowK ε lam) w → w ∈ V :=
    fun w hw hk => khw_lowK_mem hE hU hV hc hstd hw hk
  obtain ⟨z, hzL, hz0⟩ := line_exists hanti hE hV
  have hzD := line_ker hE hU hV hc hzL
  have hzdeg := line_deg hE hU hV hzL
  obtain ⟨⟨hzK', hzT⟩, hzP⟩ := hzL
  have hzK := (mem_highestWeightSub_iff _ _ _ z).1 hzK'
  have hVk : IsKStableSub ε E V := hV.2.1
  have hGk : IsKStableSub ε E (genSub E V) := fun a b _ v hv => generatedSub_stable E V a b hv
  have hVG : V ≤ genSub E V := fun v hv => Submodule.mem_sInf.2 fun T hT => hT.1 hv
  have hK : ∀ a b c d, ε a = ε b → ε c = ε d →
      diagE ε (eT E) cpT cmT a b * diagE ε (eT E) cpT cmT c d -
        diagE ε (eT E) cpT cmT c d * diagE ε (eT E) cpT cmT a b =
      (if b = c then diagE ε (eT E) cpT cmT a d else 0) - (if d = a then diagE ε (eT E) cpT cmT c b else 0) :=
    fun a b c d hab hcd => diagAction_commutator (eT_isGlRep hE) cpT_cmT_isCAR (eT_commutesCAR E) ε a b c d hab hcd
  set A := diagE ε (eT E) cpT cmT with hA
  set KK := LinearMap.ker (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) ⊓ tensFock (genSub E V) ⊓ physicalSubspace ε with hKK
  have hKKs : IsKStableSub ε A KK := by
    intro a b hab y hy
    obtain ⟨⟨hyD, hyT⟩, hyP⟩ := hy
    refine ⟨⟨?_, tensorFock_diagAction_stable ε hGk hab hyT⟩, (physSub_stable ε E).2.1 a b y hyP⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hyD ⊢
    have h1 := LinearMap.congr_fun
      (dOp_comm_diagE (eT_isGlRep hE) cpT_cmT_isCAR (eT_commutesCAR E) ε a b hab) y
    have h2 := LinearMap.congr_fun
      (dOp'_comm_diagE (eT_isGlRep hE) cpT_cmT_isCAR (eT_commutesCAR E) ε a b hab) y
    simp only [Module.End.mul_apply] at h1 h2
    rw [LinearMap.add_apply, h1, h2, ← map_add, ← LinearMap.add_apply, hyD, map_zero]
  have hzKK : z ∈ KK := ⟨⟨hzD, tensorFock_mono hVG hzT⟩, hzP⟩
  have hZs : IsKStableSub ε A (kLowSpan ε A z) := loweringSpan_kStable hK hzK
  have hZKK : kLowSpan ε A z ≤ KK := kLowSpan_le hKKs hzKK
  have huniq : ∀ y ∈ KK, ∀ μ, IsKHWVec ε A μ y → ∃ c : ℂ, y = c • z := by
    intro y hy μ hyK
    obtain ⟨⟨hyD, hyT⟩, hyP⟩ := hy
    exact highestWeight_uniqueness hanti hE hU hV hcone hcas hlowK hyT hyP hyD hyK (tensorFock_mono hVG hzT) hzP hzD hz0 hzK
  have hTVs : IsKStableSub ε A (tensFock V) := fun a b hab y hy => tensorFock_diagAction_stable ε hVk hab hy
  have hZV : kLowSpan ε A z ≤ tensFock V := kLowSpan_le hTVs hzT
  have hZfd : FiniteDimensional ℂ (kLowSpan ε A z) := by
    have := tensorFock_finiteDimensional (n := n) hV.1
    exact Submodule.finiteDimensional_of_le hZV

  have hfill : ∀ Y : Submodule ℂ (TensorProduct ℂ D (Fock n)), FiniteDimensional ℂ Y → IsKStableSub ε A Y →
      Y ≤ KK → kLowSpan ε A z ≤ Y → Y ≤ kLowSpan ε A z := by
    intro Y hYfd hYs hYK hZY
    let Y' : Submodule ℂ (TensorProduct ℂ D (Fock n)) :=
      { carrier := {y | y ∈ Y ∧ ∀ w ∈ kLowSpan ε A z, tform y w = 0}
        add_mem' := fun {x y} hx hy => ⟨Y.add_mem hx.1 hy.1, fun w hw => by
          rw [tform_add_left, hx.2 w hw, hy.2 w hw, add_zero]⟩
        zero_mem' := ⟨Y.zero_mem, fun w _ => by simp [tform]⟩
        smul_mem' := fun c x hx => ⟨Y.smul_mem c hx.1, fun w hw => by
          rw [tensorForm_smul_left, hx.2 w hw, mul_zero]⟩ }
    have hY'Y : Y' ≤ Y := fun y hy => hy.1
    have hY's : IsKStableSub ε A Y' := by
      intro a b hab y hy
      refine ⟨hYs a b hab y hy.1, fun w hw => ?_⟩
      rw [tensorForm_diagAction_adjoint hU hab]
      exact hy.2 _ (hZs b a hab.symm w hw)
    have hY'0 : Y' = ⊥ := by
      by_contra hne
      have : FiniteDimensional ℂ Y' := Submodule.finiteDimensional_of_le hY'Y
      obtain ⟨w, hw, hw0, μ, hwK⟩ := exists_highestWeight_in_stable hE hU this hY's hne
      obtain ⟨c, rfl⟩ := huniq w (hYK hw.1) μ hwK
      have h0 := hw.2 _ (Submodule.smul_mem _ c (self_mem_kLowSpan z))
      have hpos := tform_self_re_pos hw0
      rw [h0] at hpos
      simp at hpos
    let b := Module.finBasis ℂ (kLowSpan ε A z)
    let f : Y →ₗ[ℂ] (Fin (Module.finrank ℂ (kLowSpan ε A z)) → ℂ) :=
      LinearMap.pi fun i => (tensorFormRight ((b i : kLowSpan ε A z) : TensorProduct ℂ D (Fock n))).comp Y.subtype
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro y hy
      rw [LinearMap.mem_ker] at hy
      have hfi : ∀ i, tform ((b i : kLowSpan ε A z) : TensorProduct ℂ D (Fock n)) (y : TensorProduct ℂ D (Fock n)) = 0 :=
        fun i => congrFun hy i
      have hyY' : (y : TensorProduct ℂ D (Fock n)) ∈ Y' := by
        refine ⟨y.2, fun w hw => ?_⟩
        have hw' : w = ∑ i, (b.repr ⟨w, hw⟩ i) • ((b i : kLowSpan ε A z) : TensorProduct ℂ D (Fock n)) := by
          have := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
          rw [Submodule.coe_sum] at this
          simp only [Submodule.coe_smul] at this
          exact this.symm
        have h1 : tform w (y : TensorProduct ℂ D (Fock n)) = 0 := by
          rw [hw', tform_sum_left]
          exact sum_eq_zero fun i _ => by rw [tensorForm_smul_left, hfi i, mul_zero]
        rw [← tform_conj, h1, star_zero]
      rw [hY'0, Submodule.mem_bot] at hyY'
      exact (Submodule.mem_bot ℂ).2 (Subtype.ext hyY')
    have hle : Module.finrank ℂ Y ≤ Module.finrank ℂ (kLowSpan ε A z) := by
      have := LinearMap.finrank_le_finrank_of_injective hf
      simpa using this
    exact (Submodule.eq_of_le_of_finrank_le hZY hle).symm.le

  have hKKle : KK ≤ kLowSpan ε A z := by
    intro x hx
    have hxT : x ∈ tensFock (genSub E V) := hx.1.2
    rw [genSub_eq_iSup_layer hE hVk] at hxT
    have hdir : Directed (· ≤ ·) (fun k => layer ε E V k) :=
      fun i j => ⟨max i j, layer_mono (le_max_left i j), layer_mono (le_max_right i j)⟩
    have hco : ∀ s, ∃ k, tcoef ((fockBasis n).coord s) x ∈ layer ε E V k :=
      fun s => (Submodule.mem_iSup_of_directed _ hdir).1 (tcoef_mem hxT _)
    choose j hj using hco
    set J := univ.sup j
    have hxJ : x ∈ tensFock (layer ε E V J) :=
      mem_tensorFock_of_coeffs fun s => layer_mono (le_sup (mem_univ s)) (hj s)
    let Y := tensFock (layer ε E V J) ⊓ KK
    have hLs : IsKStableSub ε A (tensFock (layer ε E V J)) :=
      fun a b hab y hy => tensorFock_diagAction_stable ε (layer_kStable hE hVk J) hab hy
    have hYs : IsKStableSub ε A Y := fun a b hab y hy => ⟨hLs a b hab y hy.1, hKKs a b hab y hy.2⟩
    have hYfd : FiniteDimensional ℂ Y := by
      have := tensorFock_finiteDimensional (n := n) (finiteDimensional_layer (ε := ε) (E := E) hV.1 J)
      exact Submodule.finiteDimensional_of_le inf_le_left
    have hzY : z ∈ Y := ⟨tensorFock_mono (layer_mono (Nat.zero_le J)) hzT, hzKK⟩
    exact hfill Y hYfd hYs inf_le_right (kLowSpan_le hYs hzY) ⟨hxJ, hx⟩
  refine ⟨z, hz0, hzT, hzK, hzdeg, le_antisymm hKKle hZKK, hZfd, hZs, ?_, z, self_mem_kLowSpan z, hz0, hzK⟩
  intro S hSle hSs
  by_cases hS0 : S = ⊥
  · exact Or.inl hS0
  right
  have : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hSle
  obtain ⟨w, hw, hw0, μ, hwK⟩ := exists_highestWeight_in_stable hE hU this hSs hS0
  obtain ⟨c, rfl⟩ := huniq w (hZKK (hSle hw)) μ hwK
  have hc0 : c ≠ 0 := fun h0 => hw0 (by rw [h0, zero_smul])
  have hzS : z ∈ S := by
    have := S.smul_mem c⁻¹ hw
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  exact le_antisymm hSle (kLowSpan_le hSs hzS)
end ReciprocityTheory.ChartRestriction.DS.TRGap
