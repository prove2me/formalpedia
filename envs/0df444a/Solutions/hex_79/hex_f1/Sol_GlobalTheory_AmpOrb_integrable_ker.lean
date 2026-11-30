-- Prove2me | solution 1 for GlobalTheory.AmpOrb.integrable_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:07:57.486725+00:00
-- url     : https://prove2.me/submissions/ec000768-2006-438e-a184-874f34225704

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_f3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GrowthUnitaryGroupRpowNegIntegrable
import Definitions.hex_67.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalProperties
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqEqTrace
import Definitions.hex_e3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplifierOfHypotheses
import Theorems.hex_8d.hex_be.Thm_GlobalTheory_AmpOrb_meas_mul
import Theorems.hex_97.hex_7c.Thm_GlobalTheory_AmpOrb_meas_inv
import Theorems.hex_fc.hex_fc.Thm_GlobalTheory_AmpOrb_lA_mem
import Theorems.hex_af.hex_6d.Thm_GlobalTheory_AmpOrb_lB_mem
import Theorems.hex_be.hex_b9.Thm_GlobalTheory_AmpOrb_lA_lB
import Theorems.hex_70.hex_90.Thm_GlobalTheory_AmpOrb_aesm_ker
import Theorems.hex_55.hex_fd.Thm_GlobalTheory_AmpOrb_rpow_bound
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_b1.hex_9f.Thm_Formalism_FourierDecayAlt_P_B6_gN_mul_le
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_87.hex_f8.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_gN_inv
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_4e.hex_ae.Thm_GlobalTheory_CellOrbInt_norm_intg_le
import Theorems.hex_ac.hex_1a.Thm_GlobalTheory_CellOrbInt_point_mem
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_SgInf_Decay_mono
import Theorems.hex_45.hex_26.Thm_GlobalTheory_ThA_FrobNorm_gN_inv
import Theorems.hex_8e.hex_0e.Thm_GlobalTheory_ThA_FrobNorm_gN_mul_le
import Theorems.hex_05.hex_30.Thm_GlobalTheory_gN_rpow_neg_integrable_haar
import Theorems.hex_dc.hex_bd.Thm_PI_PolynomialProperness_GN_gN_ge_one
import Theorems.hex_4f.hex_ff.Thm_PI_PolynomialProperness_GN_gN_inv
import Theorems.hex_6f.hex_c5.Thm_PI_PolynomialProperness_GN_gN_mul_le
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.AmpOrb
variable {k r : ℕ}
open GlobalTheory.CellOrbInt
namespace GlobalTheory.AmpOrb
theorem _root_.solution (L : LocBessel k r) {γ : MatKR k r} (hγ : γ ∈ UH (Hpk k r)) (w v v' : L.Hs) (ξ : L.Wp)
    (ξ' : L.Wq) {μG : Measure (Mt k r)} (hμ : IsHaarOn (UH (Hpk k r)) μG) {ν : Measure (PairSp k r)} [SFinite ν]
    (hν : ∀ᵐ p ∂ν, p ∈ pairSet L) {b e C C' : ℝ} (hb : 0 ≤ b) (he : Formalism.FourierDecayAlt.ThreeDimData.AG k r < e - b)
    (hint : Integrable (pairMaj γ b) ν)
    (hC : ∀ x ∈ UH (Hpk k r), ‖⟪v, L.σ x w⟫_ℂ‖ ≤ C * Formalism.FourierDecayAlt.B.gN x ^ (-e))
    (hC' : ∀ x ∈ UH (Hpk k r), ‖⟪v', L.σ x w⟫_ℂ‖ ≤ C' * Formalism.FourierDecayAlt.B.gN x ^ (-e)) :
    Integrable (ker L γ w v v' ξ ξ') (ν.prod μG) := by
  have hG := Formalism.FourierDecayAlt.P.unitary_group_closed k r
  haveI : SigmaFinite μG := hμ.1
  have aG : ∀ᵐ y ∂μG, Matrix.of y ∈ UH (Hpk k r) := by rw [ae_iff]; exact hμ.2.2.1
  have hAG : 0 ≤ Formalism.FourierDecayAlt.ThreeDimData.AG k r := by unfold Formalism.FourierDecayAlt.ThreeDimData.AG; positivity
  have i1 := hint.mul_prod (GlobalTheory.gN_rpow_neg_integrable_haar k r μG (e - b) hμ he)
  have sk : MeasurePreserving (fun q : PairSp k r × Mt k r => (id q.1, lmulM (lB q.1) q.2)) (ν.prod μG) (ν.prod μG) :=
    (MeasurePreserving.id ν).skew_product (g := fun p x => lmulM (lB p) x)
      (meas_mul (meas_mul (meas_inv measurable_fst.snd.fst) (meas_inv measurable_fst.snd.snd)) measurable_snd)
      (hν.mono fun p hp => hμ.2.2.2 _ (lB_mem L hp))
  have i2 := (sk.integrable_comp_of_integrable i1).const_mul (|C| * |C'| * ‖(innerSL ℂ ξ').smulRight ξ‖)
  refine i2.mono' (aesm_ker L hγ w v v' ξ ξ' ν μG hν aG) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν, Measure.quasiMeasurePreserving_snd.ae aG] with q hp hx
  have hA := hG.mul_mem _ (lA_mem L hγ hp) _ hx
  have hB := hG.mul_mem _ (lB_mem L hp) _ hx
  have hu := point_mem L hγ hp
  have e1 : (Matrix.of q.1.1.1)⁻¹ * (Matrix.of q.1.1.2)⁻¹ * γ * Matrix.of q.1.2.2 * Matrix.of q.1.2.1 =
      (lA γ q.1 * Matrix.of q.2) * (lB q.1 * Matrix.of q.2)⁻¹ := by
    rw [← lA_lB L γ hp, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (hG.unit _ hx)]
  have key := rpow_bound (PI.PolynomialProperness.GN.gN_ge_one hA) (PI.PolynomialProperness.GN.gN_ge_one hB) (PI.PolynomialProperness.GN.gN_ge_one hu)
    (b := b) (e := e) (by
      rw [e1]
      exact (GlobalTheory.ThA.FrobNorm.gN_mul_le _ _).trans (le_of_eq (by rw [GlobalTheory.ThA.FrobNorm.gN_inv hB]))) hb (by linarith)
  have p1 : 0 ≤ Formalism.FourierDecayAlt.B.gN (lA γ q.1 * Matrix.of q.2) ^ (-e) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have p2 : 0 ≤ Formalism.FourierDecayAlt.B.gN (lB q.1 * Matrix.of q.2) ^ (-e) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have b1 := (hC _ hA).trans (mul_le_mul_of_nonneg_right (le_abs_self C) p1)
  have b2 := (hC' _ hB).trans (mul_le_mul_of_nonneg_right (le_abs_self C') p2)
  have b3 : ‖opM L γ ξ ξ' q.1‖ ≤ ‖(innerSL ℂ ξ').smulRight ξ‖ := norm_intg_le L γ _ hp
  unfold ker
  rw [norm_smul, norm_mul, norm_star]
  have q1 := mul_nonneg (abs_nonneg C) p1
  have q2 := mul_nonneg (abs_nonneg C') p2
  refine (mul_le_mul (mul_le_mul b1 b2 (norm_nonneg _) q1) b3 (norm_nonneg _) (mul_nonneg q1 q2)).trans ?_
  rw [mul_mul_mul_comm, mul_right_comm]
  exact mul_le_mul_of_nonneg_left key (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _))
end GlobalTheory.AmpOrb
