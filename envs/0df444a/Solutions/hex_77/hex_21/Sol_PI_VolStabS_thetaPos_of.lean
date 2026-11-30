-- Prove2me | solution 1 for PI.VolStabS.thetaPos_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:54:08.448384+00:00
-- url     : https://prove2.me/submissions/412f3157-8c37-4100-ba44-acc38722420c

import Mathlib
import Definitions.hex_c3.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnfoldMain
import Definitions.hex_6b.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNeSt
import Definitions.hex_1a.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabNu
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_2b.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNePos
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_15.hex_45.Thm_PI_VolStabS_gram_orbit_equiv
import Theorems.hex_42.hex_f0.Thm_PI_VolStabS_repO_smul
import Theorems.hex_b1.hex_a9.Thm_PI_VolStabS_um_countable_HFinIn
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
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW Set
open scoped TensorProduct ENNReal Pointwise
namespace PI.VolStabS
theorem _root_.solution (hFin : ThetaFin) (hW : Witt) (hI : InvInv) (hMO : MeasOrb) (hMG : MeasGrp)
    (hTN : TestNear) : ThetaPos := by
  intro F E _ _ _ _ _ σ hE M J hJ ha hc a ha1 ha2 X0 hT hdet μ hμ 𝓕 h𝓕
  haveI : MeasurableMul (HA (AF F) σ J) := (hMG F E σ hE M J hJ ha hc a ha1 ha2 X0 hT hdet).1
  haveI : MeasurableInv (HA (AF F) σ J) := (hMG F E σ hE M J hJ ha hc a ha1 ha2 X0 hT hdet).2
  haveI : μ.IsHaarMeasure := hμ
  haveI : μ.IsInvInvariant := (hI F E σ hE M J hJ ha hc a ha1 ha2 X0 hT hdet).1 μ hμ
  haveI : Countable (HFinIn (AF F) σ J) := um_countable_HFinIn F E σ M J
  haveI hΓc : Countable (GamA σ J) := um_countable_HFinIn F E σ M J
  obtain ⟨φ, hφ0, hadm, U, hUo, hUne, hUpos⟩ := hTN F E σ hE M J hJ ha hc a ha1 ha2 X0 hT hdet
  refine ⟨φ, hφ0, hadm, ?_⟩
  obtain ⟨e, he⟩ := gram_orbit_equiv σ J X0 (hW F E σ hE M J hJ ha hc a ha1 ha2 X0 hT hdet)
  have hsub : orbS (GamA σ J) (ratTup (F := F) (AF F) X0) ⊆
      Set.range (fun γ : GamA σ J => (γ : HA (AF F) σ J) • ratTup (F := F) (AF F) X0) := by
    rintro x ⟨γ, hγ, e⟩
    exact ⟨⟨γ, hγ⟩, e⟩
  haveI hcO : Countable (orbS (GamA σ J) (ratTup (F := F) (AF F) X0)) :=
    ((Set.countable_range _).mono hsub).to_subtype
  have hmφ : Measurable fun g : HA (AF F) σ J => φ (g • ratTup (F := F) (AF F) X0) := by
    have := hMO F E σ hE M J hJ ha hc a ha1 ha2 X0 hT hdet _ hadm.adm
    have h2 := Complex.measurable_re.comp this
    simp only [Function.comp_def, Complex.ofReal_re] at h2
    exact h2
  let θp : HA (AF F) σ J → ℝ≥0∞ := fun h => ∑' x : orbS (GamA σ J) (ratTup (F := F) (AF F) X0),
    ENNReal.ofReal (φ (h⁻¹ • (x : Fin a → Fin M → AF F ⊗[F] E)))
  have hθS : ∀ h : HA (AF F) σ J, θp h =
      ∑' X : {X : Fin a → Fin M → E | gramE σ J X = gramE σ J X0},
        ENNReal.ofReal (φ (h⁻¹ • ratTup (F := F) (AF F) (X : Fin a → Fin M → E))) := by
    intro h
    show ∑' x : orbS (GamA σ J) (ratTup (F := F) (AF F) X0), _ = _
    rw [← e.tsum_eq (fun x => ENNReal.ofReal (φ (h⁻¹ • (x : Fin a → Fin M → AF F ⊗[F] E))))]
    exact tsum_congr fun X => by rw [he X]
  have hθm : Measurable θp := by
    refine Measurable.ennreal_tsum fun x => ?_
    have hx : (fun h : HA (AF F) σ J => ENNReal.ofReal (φ (h⁻¹ • (x : Fin a → Fin M → AF F ⊗[F] E)))) =
        fun h => ENNReal.ofReal (φ ((h⁻¹ * repO _ _ x) • ratTup (F := F) (AF F) X0)) := by
      funext h
      rw [mul_smul, repO_smul]
    rw [hx]
    exact (hmφ.comp (measurable_inv.mul_const _)).ennreal_ofReal
  have hθeq : ∀ h, thetaS F E σ M J (fun X => (φ X : ℂ)) {X | gramE σ J X = gramE σ J X0} h =
      (((θp h).toReal : ℝ) : ℂ) := by
    intro h
    unfold thetaS
    rw [← Complex.ofReal_tsum, hθS h, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    congr 1
    exact tsum_congr fun X => (ENNReal.toReal_ofReal (hφ0 _)).symm
  have hfinI : ∫⁻ h in 𝓕, θp h ∂μ ≠ ⊤ := by
    have := hFin F E σ hE M J hJ ha hc a ha1 ha2 X0 hT hdet μ hμ 𝓕 h𝓕 φ hφ0 hadm.adm
    rw [lintegral_congr hθS]
    exact this.ne
  have hI1 : ∫ h in 𝓕, thetaS F E σ M J (fun X => (φ X : ℂ)) {X | gramE σ J X = gramE σ J X0} h ∂μ =
      (((∫⁻ h in 𝓕, θp h ∂μ).toReal : ℝ) : ℂ) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hθeq), integral_complex_ofReal,
      integral_toReal hθm.aemeasurable (ae_lt_top hθm hfinI)]

  have hinv : ∀ γ ∈ GamA σ J, ∀ h, θp (γ * h) = θp h := by
    intro γ hγ h
    let T : orbS (GamA σ J) (ratTup (F := F) (AF F) X0) ≃
        orbS (GamA σ J) (ratTup (F := F) (AF F) X0) :=
      { toFun := fun x => ⟨γ⁻¹ • (x : Fin a → Fin M → AF F ⊗[F] E), by
          obtain ⟨γ', hγ', e'⟩ := x.2
          exact ⟨γ⁻¹ * γ', (GamA σ J).mul_mem ((GamA σ J).inv_mem hγ) hγ', by rw [mul_smul, e']⟩⟩
        invFun := fun x => ⟨γ • (x : Fin a → Fin M → AF F ⊗[F] E), by
          obtain ⟨γ', hγ', e'⟩ := x.2
          exact ⟨γ * γ', (GamA σ J).mul_mem hγ hγ', by rw [mul_smul, e']⟩⟩
        left_inv := fun x => Subtype.ext (smul_inv_smul γ _)
        right_inv := fun x => Subtype.ext (inv_smul_smul γ _) }
    show ∑' x : orbS (GamA σ J) (ratTup (F := F) (AF F) X0), _ =
      ∑' x : orbS (GamA σ J) (ratTup (F := F) (AF F) X0), _
    rw [← T.tsum_eq (fun x => ENNReal.ofReal (φ (h⁻¹ • (x : Fin a → Fin M → AF F ⊗[F] E))))]
    refine tsum_congr fun x => ?_
    show _ = ENNReal.ofReal (φ (h⁻¹ • γ⁻¹ • (x : Fin a → Fin M → AF F ⊗[F] E)))
    rw [mul_inv_rev, mul_smul]

  let V : Set (HA (AF F) σ J) := Inv.inv ⁻¹' U
  have hVm : MeasurableSet V := hUo.measurableSet.preimage measurable_inv
  have hVpos : 0 < μ V := by
    show 0 < μ (Inv.inv ⁻¹' U)
    rw [Measure.measure_preimage_inv]
    exact hUo.measure_pos μ hUne
  have hθpos : ∀ h ∈ V, 0 < θp h := by
    intro h hV
    let x0 : orbS (GamA σ J) (ratTup (F := F) (AF F) X0) :=
      ⟨ratTup (F := F) (AF F) X0, ⟨1, (GamA σ J).one_mem, one_smul _ _⟩⟩
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum x0)
    exact ENNReal.ofReal_pos.2 (hUpos h⁻¹ hV)
  have h𝓕' : IsFundamentalDomain (GamA σ J) 𝓕 μ := h𝓕
  have hL0 : ∫⁻ h in 𝓕, θp h ∂μ ≠ 0 := by
    intro hL
    have hz : ∫⁻ g, V.indicator θp g ∂μ = 0 := by
      rw [h𝓕'.lintegral_eq_tsum'']
      refine ENNReal.tsum_eq_zero.2 fun γ => le_antisymm ?_ zero_le
      calc ∫⁻ h in 𝓕, V.indicator θp (γ • h) ∂μ ≤ ∫⁻ h in 𝓕, θp h ∂μ := by
            refine lintegral_mono fun h => ?_
            calc V.indicator θp (γ • h) ≤ θp (γ • h) := indicator_le_self _ _ _
              _ = θp h := hinv _ γ.2 h
        _ = 0 := hL
    rw [lintegral_eq_zero_iff (hθm.indicator hVm)] at hz
    have : μ V = 0 := by
      refine measure_mono_null (fun g hg => ?_) (ae_iff.1 hz)
      show V.indicator θp g ≠ (0 : HA (AF F) σ J → ℝ≥0∞) g
      rw [indicator_of_mem hg]
      exact (hθpos g hg).ne'
    exact hVpos.ne' this
  have hμ0 : (μ 𝓕).toReal ≠ 0 := by
    refine ENNReal.toReal_ne_zero.2 ⟨fun h0 => hL0 ?_, ((ha.2 μ hμ).2 𝓕 h𝓕).ne⟩
    rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]
  unfold meanC
  rw [hI1]
  refine smul_ne_zero (inv_ne_zero hμ0) ?_
  exact Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨hL0, hfinI⟩)
end PI.VolStabS
