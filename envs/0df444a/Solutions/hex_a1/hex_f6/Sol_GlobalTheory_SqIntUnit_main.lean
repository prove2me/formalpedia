-- Prove2me | solution 1 for GlobalTheory.SqIntUnit.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:26:44.694986+00:00
-- url     : https://prove2.me/submissions/d80b66a1-5e98-4962-89a9-a24562709914

import Mathlib
import Definitions.hex_4e.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedCoeff
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_12.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlHomNnrealTrivialOfScalarTrivialStatement
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrable
import Theorems.hex_5f.hex_06.Thm_GlobalTheory_SqIntUnit_isMulRightInvariant
import Theorems.hex_37.hex_92.Thm_GlobalTheory_SqIntUnit_compactOpen_basis
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_14.hex_bb.Thm_GlobalTheory_LocGL_schur_GL
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_8e.hex_2e.Thm_GlobalTheory_SmGL_UnipHaar_continuous_conj
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open MeasureTheory ComplexConjugate
open GlobalTheory GlobalTheory.SqIntUnit
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
namespace GlobalTheory.SqIntUnit
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ)
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V),
    IsSmooth π → π.IsIrreducible → IsSqIntCoeff π → IsUnitarisable π := by
  intro k _ _ _ _ N V _ _ π hs hi hsq
  classical
  have := Model.nontrivial_of_isIrreducible hi
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨l, hl⟩ := GlobalTheory.ContraRefl.exists_smooth_form_ne hs (compactOpen_basis k N) hv₀
  set L : Module.Dual ℂ V := (l : Module.Dual ℂ V) with hLdef
  have hLo : IsOpen {g : GL (Fin N) k | L ∘ₗ π g = L} := by
    have h1 : IsOpen {g : GL (Fin N) k | π.dual g L = L} := l.2
    have : {g : GL (Fin N) k | L ∘ₗ π g = L} = (fun g => g⁻¹) ⁻¹' {g | π.dual g L = L} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Representation.dual_apply, inv_inv]
      rfl
    rw [this]
    exact h1.preimage continuous_inv
  borelize (AdGL k N)
  let μ : Measure (AdGL k N) := Measure.haar
  have hF : ∀ v, ∃ F : AdGL k N → ℝ, (∀ g, F (QuotientGroup.mk g) = ‖L (π g v)‖) ∧ MemLp F 2 μ := fun v => by
    obtain ⟨F, h1, h2⟩ := hsq μ inferInstance v L hLo
    exact ⟨F, h1, by simpa using h2⟩
  choose F hF1 hF2 using hF
  have hc : ∀ z ∈ Subgroup.center (GL (Fin N) k), ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, π z v = c • v := by
    intro z hz
    obtain ⟨c, hc⟩ := schur_GL hs hi ⟨π z, fun g => by
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
      exact congrArg π (Subgroup.mem_center_iff.1 hz g).symm⟩
    refine ⟨c, ?_, hc⟩
    have h1 := hF1 v₀ z
    have h2 := hF1 v₀ 1
    rw [(QuotientGroup.eq_one_iff z).2 hz] at h1
    rw [QuotientGroup.mk_one, h1, map_one, Module.End.one_apply] at h2
    have h3 : L v₀ ≠ 0 := hl
    have : ‖c‖ * ‖L v₀‖ = 1 * ‖L v₀‖ := by
      rw [one_mul, ← norm_mul, ← smul_eq_mul, ← map_smul, ← hc]
      exact h2
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 h3) this
  let f : V → V → GL (Fin N) k → ℂ := fun v w g => L (π g v) * conj (L (π g w))
  have hfz : ∀ v w g, ∀ z ∈ Subgroup.center (GL (Fin N) k), f v w (g * z) = f v w g := by
    intro v w g z hz
    obtain ⟨c, hc1, hc⟩ := hc z hz
    have h1 : c * conj c = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]
      simp
    simp only [f, map_mul, Module.End.mul_apply, hc, map_smul, smul_eq_mul]
    linear_combination (L (π g v) * conj (L (π g w))) * h1
  let Φ : V → V → AdGL k N → ℂ := fun v w x => f v w (Quotient.out x)
  have hΦ : ∀ v w g, Φ v w (QuotientGroup.mk g) = f v w g := by
    intro v w g
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center (GL (Fin N) k)) g
    show f v w (Quotient.out (QuotientGroup.mk g : AdGL k N)) = f v w g
    rw [hz]
    exact hfz v w g z z.2
  have hfc : ∀ v w, Continuous (f v w) := by
    intro v w
    have h1 : ∀ u, Continuous fun g : GL (Fin N) k => L (π g u) := fun u =>
      ((GlobalTheory.ContraRefl.isLocallyConstant_orbit hs u).comp L).continuous
    exact (h1 v).mul (Complex.continuous_conj.comp (h1 w))
  have hΦc : ∀ v w, Continuous (Φ v w) := by
    intro v w
    refine (QuotientGroup.isQuotientMap_mk (Subgroup.center (GL (Fin N) k))).continuous_iff.2 ?_
    have : Φ v w ∘ QuotientGroup.mk = f v w := funext (hΦ v w)
    rw [this]
    exact hfc v w
  have hnorm : ∀ v w x, ‖Φ v w x‖ = F v x * F w x := by
    intro v w x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hΦ, hF1, hF1]
    simp [f, norm_mul]
  have hint : ∀ v w, Integrable (Φ v w) μ := by
    intro v w
    refine Integrable.mono' ((hF2 v).integrable_mul (hF2 w)) (hΦc v w).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [hnorm]
    rfl
  have hadd1 : ∀ v v' w, Φ (v + v') w = fun x => Φ v w x + Φ v' w x := fun v v' w => funext fun x => by
    simp only [Φ, f, map_add, add_mul]
  have hsmul1 : ∀ (a : ℂ) v w, Φ (a • v) w = fun x => a * Φ v w x := fun a v w => funext fun x => by
    simp only [Φ, f, map_smul, smul_eq_mul, mul_assoc]
  have hadd2 : ∀ v w w', Φ v (w + w') = fun x => Φ v w x + Φ v w' x := fun v w w' => funext fun x => by
    simp only [Φ, f, map_add, mul_add]
  have hsmul2 : ∀ (a : ℂ) v w, Φ v (a • w) = fun x => conj a * Φ v w x := fun a v w => funext fun x => by
    simp only [Φ, f, map_smul, smul_eq_mul, map_mul]
    ring
  let B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun v w => ∫ x, Φ v w x ∂μ)
    (fun v v' w => by rw [hadd1, integral_add (hint _ _) (hint _ _)])
    (fun a v w => by rw [hsmul1, integral_const_mul, RingHom.id_apply, smul_eq_mul])
    (fun v w w' => by rw [hadd2, integral_add (hint _ _) (hint _ _)])
    (fun a v w => by rw [hsmul2, integral_const_mul, smul_eq_mul])
  have hB : ∀ v w, B v w = ∫ x, Φ v w x ∂μ := fun v w => rfl
  have hre : ∀ v x, (Φ v v x).re = F v x ^ 2 := by
    intro v x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hΦ, hF1]
    simp only [f, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  refine ⟨B, fun v w => ?_, fun v hv => ?_, fun h v w => ?_⟩
  · rw [hB, hB, ← integral_conj]
    congr 1
    funext x
    simp only [Φ, f, map_mul, Complex.conj_conj]
    ring
  · have hcont : Continuous fun x => F v x ^ 2 := by
      have : (fun x => F v x ^ 2) = fun x => (Φ v v x).re := funext fun x => (hre v x).symm
      rw [this]
      exact Complex.continuous_re.comp (hΦc v v)
    have hi2 : Integrable (fun x => F v x ^ 2) μ := by
      have : (fun x => F v x ^ 2) = fun x => (Φ v v x).re := funext fun x => (hre v x).symm
      rw [this]
      exact (hint v v).re
    have hreB : (B v v).re = ∫ x, F v x ^ 2 ∂μ := by
      rw [hB]
      show RCLike.re (∫ x, Φ v v x ∂μ) = _
      rw [← integral_re (hint v v)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => hre v x)
    rw [hreB]
    refine lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) (fun h0 => hv ?_)
    have h1 : (fun x => F v x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi2).1 h0.symm
    have h2 : (fun x => F v x ^ 2) = 0 := (Continuous.ae_eq_iff_eq μ hcont continuous_const).1 h1
    have h3 : ∀ g, L (π g v) = 0 := fun g => by
      have := congrFun h2 (QuotientGroup.mk g)
      rw [Pi.zero_apply, hF1] at this
      simpa using this
    let W : Subrepresentation π :=
      ⟨{ carrier := {u | ∀ g, L (π g u) = 0}
         add_mem' := fun {a b} ha hb g => by simp [ha g, hb g]
         zero_mem' := fun g => by simp
         smul_mem' := fun c u hu g => by simp [hu g] },
        fun g u hu h => by
          show L (π h (π g u)) = 0
          rw [← Module.End.mul_apply, ← map_mul]
          exact hu (h * g)⟩
    haveI : IsSimpleOrder (Subrepresentation π) := hi
    rcases eq_bot_or_eq_top W with hW | hW
    · have hvW : v ∈ W.toSubmodule := h3
      rw [hW] at hvW
      exact (Submodule.mem_bot ℂ).1 hvW
    · exfalso
      have hvW : v₀ ∈ W.toSubmodule := by
        rw [hW]
        exact Submodule.mem_top
      have := hvW 1
      rw [map_one, Module.End.one_apply] at this
      exact hl this
  · haveI := isMulRightInvariant μ
    have hinv : ∀ x, Φ (π h v) (π h w) x = Φ v w (x * QuotientGroup.mk h) := by
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [← QuotientGroup.mk_mul, hΦ, hΦ]
      simp only [f, map_mul, Module.End.mul_apply]
    rw [hB, hB, funext hinv]
    exact integral_mul_right_eq_self (Φ v w) _
end GlobalTheory.SqIntUnit
