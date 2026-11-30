-- Prove2me | solution 1 for GlobalTheory.SqIntSU.sqInt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:50:06.62873+00:00
-- url     : https://prove2.me/submissions/1a9000f0-dc3c-41c9-8344-5175ad1705d1

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Theorems.hex_c1.hex_b2.Thm_GlobalTheory_SqIntSU_lintegral_eq
import Theorems.hex_d5.hex_f1.Thm_GlobalTheory_SqIntSU_memLp_two_iff_lintegral
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ENNReal
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SqIntSU
attribute [local instance] circleBorelMS circleBorelSpace locallyCompact_special secondCountable_special sigmaCompact_special
namespace GlobalTheory.SqIntSU
theorem _root_.solution : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (m : ℤ) (π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)),
    Ext ε m π' π → IsURepOn (UJset ε) π → (IsSqIntOn ε π ↔ IsSqIntS ε π') := by
  intro n hn ε H _ _ m π' π hE hU
  have hn0 : 0 < n := hn
  have hcont : ∀ v w : H, Continuous (fun g : UJ ε => ⟪w, π (umat g) v⟫_ℂ) := by
    intro v w
    have h1 : Continuous (fun g : UJ ε => π (umat g) v) :=
      (hU.2.2 v).comp_continuous (Units.continuous_val.comp continuous_subtype_val) (fun g => g.2)
    exact continuous_const.inner h1
  have hone : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ SUset ε :=
    ⟨show (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ * Jm ε * 1 = Jm ε by simp, Matrix.det_one⟩
  have hsu : ∀ g : SUJ ε, π' (umat g.1) = π (umat g.1) := by
    intro g
    have h := hE 1 (by simp) (umat g.1) ⟨g.1.2, g.2⟩
    simpa using h.symm
  have hπ1 : π' 1 = 1 := by
    have h := hE 1 (by simp) 1 hone
    simp only [one_smul, _root_.one_zpow] at h
    rw [← h, hU.1.1]
  have hscal : ∀ (z : Circle) (g : UJ ε) (v w : H),
      ‖⟪w, π (umat (unitScalar ε z * g)) v⟫_ℂ‖ₑ ^ (2 : ℝ) = ‖⟪w, π (umat g) v⟫_ℂ‖ₑ ^ (2 : ℝ) := by
    intro z g v w
    have h1 : umat (unitScalar ε z * g) = umat (unitScalar ε z) * umat g := rfl
    have hz : π (umat (unitScalar ε z)) = ((z : ℂ) ^ m) • (1 : H →L[ℂ] H) := by
      have h := hE z (Circle.norm_coe z) 1 hone
      rw [umat_unitScalar, h, hπ1]
    rw [h1, hU.1.2 _ (unitScalar ε z).2 _ g.2, hz]
    congr 1
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
    congr 1
    simp [inner_smul_right, norm_zpow, Circle.norm_coe]
  have hmeas : ∀ v w : H, Measurable (fun g : UJ ε => ‖⟪w, π (umat g) v⟫_ℂ‖ₑ ^ (2 : ℝ)) :=
    fun v w => ((hcont v w).measurable.enorm).pow_const _
  have key : ∀ (μ : Measure (SUJ ε)), μ.IsHaarMeasure → ∀ v w : H,
      ((∫⁻ g, ‖⟪w, π (umat g) v⟫_ℂ‖ₑ ^ (2 : ℝ) ∂(muG ε)) < ∞ ↔
        (∫⁻ g, ‖⟪w, π (umat (g : UJ ε)) v⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ) < ∞) := by
    intro μ hμ v w
    obtain ⟨c, hc0, hct, hc⟩ := lintegral_eq ε hn0 μ hμ
    rw [hc _ (hmeas v w) (fun z g => hscal z g v w)]
    constructor
    · intro h
      exact ENNReal.lt_top_of_mul_ne_top_right h.ne hc0
    · intro h
      exact ENNReal.mul_lt_top hct.lt_top h
  have hS : ∀ v w : H, (fun g : SUJ ε => ⟪w, π' (umat g.1) v⟫_ℂ) = fun g : SUJ ε => ⟪w, π (umat (g : UJ ε)) v⟫_ℂ := by
    intro v w
    funext g
    rw [hsu g]
  constructor
  · intro h μ hμ v w
    rw [hS v w, memLp_two_iff_lintegral _ (fun g : SUJ ε => ⟪w, π (umat (g : UJ ε)) v⟫_ℂ) ((hcont v w).comp continuous_subtype_val)]
    have h' := (memLp_two_iff_lintegral _ _ (hcont v w)).1 (h v w)
    exact (key μ hμ v w).1 h'
  · intro h v w
    have hμ : (Measure.haar : Measure (SUJ ε)).IsHaarMeasure := inferInstance
    have h' := h Measure.haar hμ v w
    rw [hS v w, memLp_two_iff_lintegral _ (fun g : SUJ ε => ⟪w, π (umat (g : UJ ε)) v⟫_ℂ) ((hcont v w).comp continuous_subtype_val)] at h'
    show MemLp (fun g : UJ ε => ⟪w, π (umat g) v⟫_ℂ) 2 (muG ε)
    rw [memLp_two_iff_lintegral _ _ (hcont v w)]
    exact (key _ hμ v w).2 h'
end GlobalTheory.SqIntSU
