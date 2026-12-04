-- Prove2me | solution 1 for Formalism.L2.AlgTh.TorsionPointJets.core_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:31:51.832051+00:00
-- url     : https://prove2.me/submissions/8def8bcb-ca92-4dd9-8eaa-365f7364b763

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_ac.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSys
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_a6.hex_52.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtJets
import Theorems.hex_01.hex_8e.Thm_Formalism_L2_AlgTh_TorsionPointJets_jetsIn_derivative
import Theorems.hex_44.hex_82.Thm_P2M_Formalism_L2_AlgTh_TorsionPointJets_subst_one__574e4de9a664
import Theorems.hex_d1.hex_d8.Thm_P2M_Formalism_L2_AlgTh_TorsionPointJets_subst_neg__1e2ad3f30772
import Theorems.hex_39.hex_ea.Thm_Formalism_L2_AlgTh_TorsionPointJets_subst_e_l
import Theorems.hex_a0.hex_4e.Thm_Formalism_L2_AlgTh_TorsionPointJets_jetsIn_subst_int
import Theorems.hex_22.hex_0a.Thm_Formalism_L2_AlgTh_TorsionPointJets_jetsIn_subst_ph
import Theorems.hex_3a.hex_aa.Thm_Formalism_L2_AlgTh_TorsionPointJets_jetsIn_subst_fExp
import Theorems.hex_1c.hex_ea.Thm_Formalism_L2_AlgTh_TorsionPointJets_norm_jets
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_86.hex_64.Thm_Formalism_L2_Th1_B_ParO_fExp_mul_neg
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_80.hex_f1.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_intPS_of_mul_eq_one
import Theorems.hex_2e.hex_91.Thm_Formalism_L2_Th1_C_USideA_intPS_of_mul_eq_one
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_56.hex_d0.Thm_Formalism_L2_Th1_G_jetsIn_mul
import Theorems.hex_2f.hex_44.Thm_Formalism_L2_Th1_G_jetsIn_neg
import Theorems.hex_7d.hex_54.Thm_P2M_Formalism_L2_Th1_A_subst_neg__662fad9e4892
import Theorems.hex_68.hex_68.Thm_P2M_Formalism_L2_Th1_A_subst_one__7b65fa7ad290
import Theorems.hex_12.hex_6c.Thm_P2M_Formalism_L2_Th1_D_BiextensionSums_subst_neg__523ff3cbd5a4
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.AlgTh.TorsionPointJets
open PowerSeries
open Formalism.L2.Th1.G (JetsIn)
open Formalism.L2.Th1.C (IsLogPair IsOneUnit IntPS jet)
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
namespace Formalism.L2.AlgTh.TorsionPointJets
theorem _root_.solution (h2 : LogDerJets) (h3 : PowLogDer) {l e ph Fz G V : PowerSeries K} (h : IsLogPair l e)
    (hu : IsOneUnit (Formalism.G.unitBall K) (derivative K l)) (h0 : constantCoeff ph = 0)
    (hj : ∀ i, 1 ≤ i → jet l ph i ∈ Formalism.G.unitBall K)
    (hG : G = Formalism.L2.Th1.B.fExp ph * subst l Fz) (hF0 : ‖constantCoeff Fz‖ ≤ 1)
    (c : K) (hc : c ≠ 0) (M : ℕ) (hM : 0 < M) (hV0 : constantCoeff V = 1)
    (hVi : IntPS (Formalism.G.unitBall K) V) (hpow : G ^ M = C (c ^ M) * V) :
    ∀ n, ‖((n.factorial : ℕ) : K) * coeff n Fz‖ ≤ ‖(M : K)‖⁻¹ ^ n := by
  have hs : HasSubst e := Formalism.L2.Th1.C.JetSubstitutionLemmas.hs1 h.2.2.1
  have hMne : (M : K) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hMpos : 0 < ‖(M : K)‖ := norm_pos_iff.2 hMne
  have hM1 : ‖(M : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K M
  have hρ : 1 ≤ ‖(M : K)‖⁻¹ := one_le_inv₀ hMpos |>.2 hM1
  have hVne : constantCoeff V ≠ 0 := by rw [hV0]; exact one_ne_zero
  have hVinv : V * V⁻¹ = 1 := PowerSeries.mul_inv_cancel V hVne
  have hWi : IntPS (Formalism.G.unitBall K) V⁻¹ := Formalism.L2.Th1.C.JetSubstitutionLemmas.intPS_of_mul_eq_one hVi hV0 hVinv
  set E : PowerSeries K := subst e (Formalism.L2.Th1.B.fExp ph) with hEdef
  set Ei : PowerSeries K := subst e (Formalism.L2.Th1.B.fExp (-ph)) with hEidef
  set Vz : PowerSeries K := subst e V with hVzdef
  set Wz : PowerSeries K := subst e V⁻¹ with hWzdef
  set Gz : PowerSeries K := subst e G with hGzdef
  have hGz : Gz = E * Fz := by
    rw [hGzdef, hG, subst_mul hs, subst_e_l h]
  have hpz : Gz ^ M = C (c ^ M) * Vz := by
    rw [hGzdef, ← subst_pow hs, hpow, subst_mul hs, subst_C]
    rfl
  have hPL := h3 K Gz Vz c M hM hc hpz
  have hEE : E * Ei = 1 := by
    rw [hEdef, hEidef, ← subst_mul hs, Formalism.L2.Th1.B.ParO.fExp_mul_neg h0, subst_one' hs]
  have hWW : Vz * Wz = 1 := by
    rw [hVzdef, hWzdef, ← subst_mul hs, hVinv, subst_one' hs]
  have hd : derivative K Gz = derivative K E * Fz + E * derivative K Fz := by
    rw [hGz, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [hd, hGz] at hPL
  have hMM : C (M : K) * C ((M : K)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hMne, map_one]
  set a : PowerSeries K := C ((M : K)⁻¹) * (derivative K Vz * Wz) - derivative K E * Ei with hadef
  have hFa : derivative K Fz = a * Fz := by
    rw [hadef]
    linear_combination (C ((M : K)⁻¹) * Ei * Wz) * hPL
      - (derivative K Fz + derivative K E * Ei * Fz) * hMM
      - (derivative K Fz + derivative K E * Ei * Fz) * (C (M : K) * C ((M : K)⁻¹)) * hWW
      + (C ((M : K)⁻¹) * derivative K Vz * Wz * Fz
          - derivative K Fz * (C (M : K) * C ((M : K)⁻¹)) * (Vz * Wz)) * hEE
  have h0' : constantCoeff (-ph) = 0 := by rw [map_neg, h0, neg_zero]
  have hJE : JetsIn (Formalism.G.unitBall K) (E : MvPowerSeries Unit K) :=
    jetsIn_subst_fExp h h0 (jetsIn_subst_ph h h0 hj)
  have hJEi : JetsIn (Formalism.G.unitBall K) (Ei : MvPowerSeries Unit K) := by
    refine jetsIn_subst_fExp h h0' ?_
    rw [subst_neg' hs]
    exact Formalism.L2.Th1.G.jetsIn_neg (jetsIn_subst_ph h h0 hj)
  have hJ1 : JetsIn (Formalism.G.unitBall K) ((derivative K Vz * Wz : PowerSeries K) : MvPowerSeries Unit K) :=
    Formalism.L2.Th1.G.jetsIn_mul (jetsIn_derivative (jetsIn_subst_int h hu hVi)) (jetsIn_subst_int h hu hWi)
  have hJ2 : JetsIn (Formalism.G.unitBall K) ((derivative K E * Ei : PowerSeries K) : MvPowerSeries Unit K) :=
    Formalism.L2.Th1.G.jetsIn_mul (jetsIn_derivative hJE) hJEi
  have ha : ∀ n : ℕ, ‖((n.factorial : ℕ) : K) * coeff n a‖ ≤ ‖(M : K)‖⁻¹ := by
    intro n
    have e1 : ((n.factorial : ℕ) : K) * coeff n a =
        (M : K)⁻¹ * (((n.factorial : ℕ) : K) * coeff n (derivative K Vz * Wz)) -
          ((n.factorial : ℕ) : K) * coeff n (derivative K E * Ei) := by
      rw [hadef, map_sub, coeff_C_mul]
      ring
    rw [e1, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_inv]
      calc ‖(M : K)‖⁻¹ * _ ≤ ‖(M : K)‖⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (norm_jets hJ1 n) (inv_nonneg.2 (norm_nonneg _))
        _ = ‖(M : K)‖⁻¹ := mul_one _
    · rw [norm_neg]
      exact (norm_jets hJ2 n).trans hρ
  exact h2 K Fz a ‖(M : K)‖⁻¹ hρ hFa hF0 ha
end Formalism.L2.AlgTh.TorsionPointJets
