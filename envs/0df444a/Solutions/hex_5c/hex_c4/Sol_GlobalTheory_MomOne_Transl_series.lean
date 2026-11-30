-- Prove2me | solution 1 for GlobalTheory.MomOne.Transl.series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:07:52.167363+00:00
-- url     : https://prove2.me/submissions/dd1cb99a-a428-485d-830d-6ca7118e972b

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeries
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_26.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartHatCoeffBounds
import Theorems.hex_47.hex_f0.Thm_GlobalTheory_MomOne_Transl_C_mem
import Theorems.hex_fa.hex_6c.Thm_GlobalTheory_MomOne_Transl_X_mem
import Theorems.hex_86.hex_28.Thm_GlobalTheory_MomOne_Transl_bd_mono_unit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_83.hex_78.Thm_GlobalTheory_MomOne_sup_norm_laws
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Transl
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.Transl
theorem _root_.solution {F G U V v ys : ℂ_[q]⟦X⟧} {s t a₁ a₃ k p g : ℂ_[q]}
    (hv : v ∈ intSer q) (hys : ys ∈ intSer q) (hv0 : ‖constantCoeff v‖ = 1) (hys0 : ‖constantCoeff ys‖ = 1)
    (hU : U = X * v) (hV : V * ys = -X ^ 3)
    (hs : s ∈ intRing q) (ht : t ∈ intRing q) (h1 : a₁ ∈ intRing q) (h3 : a₃ ∈ intRing q)
    (hk : k ∈ intRing q) (hp : p ∈ intRing q) (hg : g ∈ intRing q)
    (E₁ : (F - C s) * (U - C s * V) ^ 2 = C k * (U * V) + C p * V + C g * V ^ 2)
    (E₂ : G * (U - C s * V) = (1 + C t * V) * (F - C s) - (C t + C a₁ * F + C a₃) * (U - C s * V)) :
    Bd 1 F ∧ Bd 1 G ∧ ∀ r : ℝ, Bd r (F - C s) → ‖k‖ ≤ r ∧ ‖p‖ ≤ r := by
  set e : ℂ_[q]⟦X⟧ := v * ys + C s * X ^ 2 with he
  have hX := X_mem (q := q)
  have hei : e ∈ intSer q := add_mem (mul_mem hv hys) (mul_mem (C_mem hs) (pow_mem hX _))
  have he0 : ‖constantCoeff e‖ = 1 := by simp [he, hv0, hys0]
  have hUe : (U - C s * V) * ys = X * e := by
    rw [he, hU]; linear_combination (-C s) * hV
  have A : (F - C s) * e ^ 2 = -(C k * (X ^ 2 * (v * ys))) - C p * (X * ys) + C g * X ^ 4 := by
    have hX2 : (X : ℂ_[q]⟦X⟧) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
    apply mul_left_cancel₀ hX2
    have : (F - C s) * ((U - C s * V) * ys) ^ 2 = C k * (U * ys * (V * ys)) + C p * ys * (V * ys) + C g * (V * ys) ^ 2 := by
      linear_combination ys ^ 2 * E₁
    rw [hUe, hV, hU] at this
    linear_combination this
  have hR : -(C k * (X ^ 2 * (v * ys))) - C p * (X * ys) + C g * X ^ 4 ∈ intSer q :=
    add_mem (sub_mem (neg_mem (mul_mem (C_mem hk) (mul_mem (pow_mem hX _) (mul_mem hv hys))))
      (mul_mem (C_mem hp) (mul_mem hX hys))) (mul_mem (C_mem hg) (pow_mem hX _))
  have hFs : F - C s ∈ intSer q := by
    refine (sup_norm_laws q).2.2.2.2.2 (F - C s) (e ^ 2) 0 1 (pow_mem hei 2) (by simp [he0]) ?_
    rw [pow_zero, one_mul, mul_comm, A]
    exact hR
  have hF : F ∈ intSer q := by simpa using add_mem hFs (C_mem hs)
  refine ⟨hF, ?_, fun r hr => ?_⟩
  · refine (sup_norm_laws q).2.2.2.2.2 G e 1 1 hei he0 ?_
    have : X ^ 1 * e * G = (ys - C t * X ^ 3) * (F - C s) - (C t + C a₁ * F + C a₃) * (X * e) := by
      rw [pow_one, ← hUe]
      linear_combination ys * E₂ + C t * (F - C s) * hV
    rw [this]
    exact sub_mem (mul_mem (sub_mem hys (mul_mem (C_mem ht) (pow_mem hX _))) hFs)
      (mul_mem (add_mem (add_mem (C_mem ht) (mul_mem (C_mem h1) hF)) (C_mem h3)) (mul_mem hX hei))
  · have hB := bd_mono_unit hr (pow_mem hei 2)
    rw [A] at hB
    have c1 := hB 1
    have c2 := hB 2
    have d1 : coeff 1 (-(C k * (X ^ 2 * (v * ys))) - C p * (X * ys) + C g * X ^ 4 : ℂ_[q]⟦X⟧) = -(p * constantCoeff ys) := by
      simp [coeff_X_pow_mul', coeff_X_pow, coeff_succ_X_mul]
    have d2 : coeff 2 (-(C k * (X ^ 2 * (v * ys))) - C p * (X * ys) + C g * X ^ 4 : ℂ_[q]⟦X⟧) =
        -(k * (constantCoeff v * constantCoeff ys)) - p * coeff 1 ys := by
      simp [coeff_X_pow_mul', coeff_X_pow, coeff_succ_X_mul]
    rw [d1, norm_neg, norm_mul, hys0, mul_one] at c1
    rw [d2] at c2
    refine ⟨?_, c1⟩
    have c3 : ‖p * coeff 1 ys‖ ≤ r := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hys 1)).trans c1
    have := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le c2 c3)
    simpa [hv0, hys0] using this
end GlobalTheory.MomOne.Transl
