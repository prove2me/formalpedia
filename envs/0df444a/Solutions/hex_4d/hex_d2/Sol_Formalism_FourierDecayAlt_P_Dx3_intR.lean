-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx3.intR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:40:16.594596+00:00
-- url     : https://prove2.me/submissions/06b1d330-a2b3-481b-9c18-bfcb093817ac

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Definitions.hex_36.hex_34.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialMapProper
import Definitions.hex_d7.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SectionDecomposition
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Theorems.hex_29.hex_a3.Thm_Formalism_FourierDecayAlt_P_Dx3_uMap_le
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_d8.hex_ca.Thm_Formalism_FourierDecayAlt_P_B6_gN_nonneg
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_4e.hex_60.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_low_coord
import Theorems.hex_ba.hex_a2.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_rhoF_meas
import Theorems.hex_15.hex_d4.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_rhoF_spec
import Theorems.hex_57.hex_64.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_gN_meas
import Theorems.hex_6b.hex_f1.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_gN_meas
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_dc.hex_bd.Thm_PI_PolynomialProperness_GN_gN_ge_one
import Theorems.hex_e0.hex_4e.Thm_PI_PolynomialProperness_GN_gN_nonneg
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx3
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.Dx3
theorem _root_.solution (D : B.RealPlaceData k r Wp Wq) {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
    {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0) (hG : P.Dx2.Rad.Good D γ w d)
    {M : ℝ} (hM : 2 * ((r : ℝ) + 1) ^ 2 < M) :
    Integrable (fun x : Mt k r => B.gN (Matrix.of x) ^ (-M)) (Formalism.FourierDecayAlt.D.muR D γ w) := by
  have hmu : Formalism.FourierDecayAlt.D.muR D γ w = (volume : Measure (C2.Lstidx w → ℂ)).map
      (fun x => (Matrix.of.symm (P.Dx2.Rad.rhoF D γ w x) : Mt k r)) := rfl
  have hm := P.Dx2.Rad.rhoF_meas D hγ hd hG
  have hgm : Measurable fun x : Mt k r => B.gN (Matrix.of x) ^ (-M) := (P.HaarUniquenessConjugation.gN_meas k r).pow_const _
  rw [hmu, integrable_map_measure hgm.aestronglyMeasurable hm.aemeasurable]
  obtain ⟨C, hC0, hC⟩ := uMap_le (k := k) (r := r) D.z
  have hM0 : 0 ≤ M := by nlinarith [sq_nonneg ((r : ℝ) + 1)]
  have hfin : (Module.finrank ℝ (C2.Lstidx w → ℂ) : ℝ) < M := by
    have h1 : Module.finrank ℝ (C2.Lstidx w → ℂ) = Fintype.card (C2.Lstidx w) * 2 := by
      rw [Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex]
    have h2 : Fintype.card (C2.Lstidx w) ≤ (r + 1) ^ 2 := by
      calc Fintype.card (C2.Lstidx w) ≤ Fintype.card (Fin (r + 1) × Fin (r + 1)) := Fintype.card_subtype_le _
        _ = (r + 1) ^ 2 := by simp [sq]
    rw [h1]
    have h3 : ((Fintype.card (C2.Lstidx w) * 2 : ℕ) : ℝ) ≤ 2 * ((r : ℝ) + 1) ^ 2 := by
      have : (Fintype.card (C2.Lstidx w) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by exact_mod_cast h2
      push_cast; linarith
    linarith
  have hint := (integrable_one_add_norm (μ := (volume : Measure (C2.Lstidx w → ℂ))) hfin).const_mul ((1 + C) ^ M)
  refine Integrable.mono' hint (hgm.comp hm).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  obtain ⟨hρR, hρu⟩ := P.Dx2.Rad.rhoF_spec D hγ hd hG y
  set ρ := P.Dx2.Rad.rhoF D γ w y with hρ
  have hρ1 : 1 ≤ B.gN ρ := P.BetaSesquilinearity.gN_ge_one hρR.1.1
  have hy : ‖y‖ ≤ C * B.gN ρ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => ?_
    have e : C2.uMap k r D.z ρ q.1.2 q.1.1 = star (y q) := by
      rw [hρu, Matrix.conjTranspose_apply, P.Dx2.Rad.low_coord]
    calc ‖y q‖ = ‖C2.uMap k r D.z ρ q.1.2 q.1.1‖ := by rw [e, norm_star]
      _ ≤ C * B.gN ρ := hC ρ _ _
  have hle : 1 + ‖y‖ ≤ (1 + C) * B.gN ρ := by nlinarith
  have hpos : 0 < (1 + ‖y‖) / (1 + C) := by positivity
  have hle' : (1 + ‖y‖) / (1 + C) ≤ B.gN ρ := by rw [div_le_iff₀ (by positivity)]; linarith
  simp only [Function.comp, Equiv.apply_symm_apply]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (P.B6.gN_nonneg _) _)]
  calc B.gN ρ ^ (-M) ≤ ((1 + ‖y‖) / (1 + C)) ^ (-M) := Real.rpow_le_rpow_of_nonpos hpos hle' (by linarith)
    _ = (1 + C) ^ M * (1 + ‖y‖) ^ (-M) := by
      rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + C)]
      field_simp
end Formalism.FourierDecayAlt.P.Dx3
