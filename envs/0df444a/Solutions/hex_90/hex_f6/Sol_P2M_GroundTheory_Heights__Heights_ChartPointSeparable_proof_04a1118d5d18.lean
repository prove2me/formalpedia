-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartPointSeparable_proof_04a1118d5d18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:30:11.042741+00:00
-- url     : https://prove2.me/submissions/0a2b42c3-2c02-425e-b392-98a673d5b2a8

import Mathlib
import Definitions.hex_7b.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_OfFreeParAlgIndep
import Definitions.hex_50.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartPointSeparable
import Definitions.hex_6f.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartPointSeparable
import Theorems.hex_de.hex_48.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_full_a1a443495caf
import Theorems.hex_b4.hex_42.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_full_170d305c33fb
import Theorems.hex_87.hex_07.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_full_3c77610d8bea
import Theorems.hex_98.hex_da.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_full_c041cab9ec81
import Theorems.hex_ba.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_full_e01f5bc142f0
import Theorems.hex_49.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_full_6783f27ff1f2
import Theorems.hex_45.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_full_2ed6f60b95ac
import Theorems.hex_50.hex_55.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_full_fd16d306f769
import Theorems.hex_80.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_full_c65cd628d2cf
import Theorems.hex_bf.hex_87.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_full_a5b1dec7ff9b
import Theorems.hex_9e.hex_51.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_full_95d9082050e7
import Theorems.hex_b6.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartDomain_full_63404e90a7dd
import Theorems.hex_09.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartPointTrdeg_full_8a979d6af9b6
import Theorems.hex_c8.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartTorsion_full_eff1c51b0103
import Theorems.hex_e5.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowFormHomog_full_65ad1b6457fc
import Theorems.hex_fe.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowSecDvd_full_b65f56a48535
import Theorems.hex_c4.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_CodimOnePrimeAvoid_full_4c3c2858927e
import Theorems.hex_53.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Vertical_DerivSpanTrdeg_full_591c58d6b949
import Theorems.hex_a3.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreClosedComponent_full_9b72a19dbb39
import Theorems.hex_ff.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCompDim_full_c1ccb373b3b3
import Theorems.hex_16.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCut_full_53bf62ae21fa
import Theorems.hex_c8.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FiniteOrd_full_de3687cec453
import Theorems.hex_b5.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GaussDVR_full_7bc826b94cd6
import Theorems.hex_37.hex_95.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_full_e2edc04f07c1
import Theorems.hex_90.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecDomain_full_aacdd22029c9
import Theorems.hex_47.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecKer_full_af1f18264478
import Theorems.hex_f0.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFibreDrop_full_959c0db1119a
import Theorems.hex_cd.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFormsKer_full_f082507b04ee
import Theorems.hex_1e.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_IncidenceNull_full_c0388e22a0dc
import Theorems.hex_82.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Vertical_LengthDecomp_full_8c462bc5a676
import Theorems.hex_c7.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormDvd_full_799e373b4e84
import Theorems.hex_e2.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormEval_full_81cff2ee7885
import Theorems.hex_b8.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormIrreducible_full_5caaa0159231
import Theorems.hex_72.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormLocalization_full_1e813d5473c2
import Theorems.hex_e7.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormLength_full_787411ed14ea
import Theorems.hex_35.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParAlgIndep_full_2806eb7d8526
import Theorems.hex_f8.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParDVRIsDVR_full_cba5bd2e1390
import Theorems.hex_3e.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParFracIsFractionRing_full_98a638335fb7
import Theorems.hex_52.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveScale_full_2b8f4f38918e
import Theorems.hex_f2.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveUnit_full_f1284a905258
import Theorems.hex_b2.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ResidueAlgIndep_full_bf95dcbe41bb
import Theorems.hex_f0.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFieldChange_full_f3233ff86989
import Theorems.hex_73.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgField_full_4fee2338bcc2
import Theorems.hex_f2.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFinite_full_935894b0c4a4
import Theorems.hex_b1.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBFinite_full_a62b2d10049c
import Theorems.hex_9d.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBGeneric_full_5970e19a3861
import Theorems.hex_aa.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBTorsionFree_full_e6d4f7fde531
import Theorems.hex_9d.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecIdealOfPrime_full_a1cfa439293b
import Theorems.hex_e7.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecPointSeparable_isSeparable_of_derivation_eq_zero_006ace4b1d9d
import Theorems.hex_c1.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_full_f332b6da53ed
import Theorems.hex_41.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecCompDim_full_3408a2e6d272
import Theorems.hex_47.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecFirstNeField_full_7383cad05322
import Theorems.hex_89.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecMax_full_884e12acb501
import Theorems.hex_db.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertSpec_full_3835caba40f9
import Theorems.hex_bf.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertTermEq_full_44bafdd0e674


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open Vertical.SecPointSeparable
namespace GroundTheory.Heights₂.Heights
namespace ChartPointSeparable
theorem _root_.solution (h : ChartFreeParAlgIndep.Statement) : ChartPointSeparable.Statement := by
  intro F _ _ n e K L _ _ _ _ _ _ u t η hu hK hη hrel hT htr
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, η j₀ ≠ 0 := by
    by_contra! h0
    simp [h0] at hT
  set z : Fin n → L := fun m => η m * (η j₀)⁻¹ with hz
  obtain ⟨hind, halg⟩ := h F n e K L u t η hu hK hη hrel hT j₀ hj₀ (htr j₀ hj₀)
  obtain ⟨r, hre, b, hb⟩ := Vertical.DerivSpanTrdeg.full F L (Fin n) z e (htr j₀ hj₀)
  have hfin : Module.Finite K L := by
    have h1 : FiniteDimensional K (IntermediateField.adjoin K (Set.range η)) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    rw [hη] at h1
    exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv
  have hadj : Algebra.adjoin K (Set.range η) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x), hη, IntermediateField.top_toSubalgebra]
  apply isSeparable_of_derivation_eq_zero
  intro D
  obtain ⟨c, hc⟩ := hb (D.restrictScalars F)
  have hc' : ∀ j, D (z j) = ∑ m, c m * (b m j : L) := hc
  have hlin : ∀ (a : K) (y : L), D (algebraMap K L a * y) = algebraMap K L a * D y := by
    intro a y
    rw [D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hDz₀ : D (z j₀) = 0 := by
    simp only [z, mul_inv_cancel₀ hj₀, Derivation.map_one_eq_zero]
  have hUDz : ∀ i : Fin e, ∑ j, algebraMap K L (u (i, j)) * D (z j) = 0 := by
    intro i
    have h0 : ∑ j, algebraMap K L (u (i, j)) * z j = 0 := by
      simp only [z, ← mul_assoc, ← Finset.sum_mul, hrel i, zero_mul]
    have := congrArg D h0
    rw [map_sum, map_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => (hlin _ _).symm
  have hDz : ∀ j, D (z j) = 0 := by
    have key := Vertical.GenericFormsKer.full (IntermediateField.adjoin F (Set.range z)) L
      {j : Fin n // j ≠ j₀} e r hre (fun p => algebraMap K L (u (p.1, p.2.1))) hind
      (fun m j => b m j.1) c (fun i => ?_)
    · intro j
      by_cases hj : j = j₀
      · rw [hj, hDz₀]
      · rw [hc' j]
        exact key ⟨j, hj⟩
    · have := hUDz i
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀, hDz₀, mul_zero, zero_add] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc' j.1]
      rfl
  have hη₀ : D (η j₀) = 0 := by
    have hs : ∑ m, algebraMap F L (t m) * z m = (η j₀)⁻¹ := by
      simp only [z, ← mul_assoc, ← Finset.sum_mul, hT, one_mul]
    have h1 := congrArg D hs
    rw [map_sum, Finset.sum_eq_zero fun m _ => by
        rw [IsScalarTower.algebraMap_apply F K L, hlin, hDz, mul_zero],
      Derivation.leibniz_inv, eq_comm, smul_eq_mul, neg_mul, neg_eq_zero, mul_eq_zero] at h1
    exact h1.resolve_left (pow_ne_zero _ (inv_ne_zero hj₀))
  have hηj : ∀ j, D (η j) = 0 := by
    intro j
    have hηz : η j = z j * η j₀ := by simp only [z, mul_assoc, inv_mul_cancel₀ hj₀, mul_one]
    rw [hηz, D.leibniz, hη₀, hDz, smul_zero, smul_zero, add_zero]
  exact Derivation.ext_of_adjoin_eq_top (Set.range η) hadj (by rintro _ ⟨j, rfl⟩; simpa using hηj j)
end ChartPointSeparable
end GroundTheory.Heights₂.Heights
