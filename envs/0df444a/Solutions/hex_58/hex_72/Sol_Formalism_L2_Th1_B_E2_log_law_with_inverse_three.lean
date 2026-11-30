-- Prove2me | solution 1 for Formalism.L2.Th1.B.E2.log_law_with_inverse_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T22:14:31.722863+00:00
-- url     : https://prove2.me/submissions/dc79a045-998b-4c04-9957-700ea657fcbc

import Mathlib
import Definitions.hex_91.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalB
import Definitions.hex_33.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementD
import Definitions.hex_8e.hex_e6.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_ConstantCoeffLawWithInverseThree
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX
import Theorems.hex_d0.hex_6c.Thm_Formalism_G_LogP_constantCoeff_subst_of_zero
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_76.hex_13.Thm_Formalism_G_LogP_hs3
import Theorems.hex_76.hex_5f.Thm_Formalism_G_LogP_psubst_subst
import Theorems.hex_07.hex_6a.Thm_Formalism_G_LogP_subst2_subst
import Theorems.hex_7b.hex_f7.Thm_Formalism_G_LogP_subst_XX
import Theorems.hex_3e.hex_62.Thm_Formalism_L2_Th1_B_ParE_subst_inVar
import Theorems.hex_50.hex_fb.Thm_Formalism_L2_Th1_B_ParO_subst_inVar
import Theorems.hex_19.hex_1f.Thm_P2M_Formalism_G_LogP_subst_zero__b4a287294211

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.L2.Th1.B.E2
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob in3)
open Formalism.G.LogP (hs2 hs3 subst2_subst psubst_subst subst_XX subst_zero')
section Div
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
end Div
section Alg
variable {K : Type} [Field K] [CharZero K]
end Alg
section Norm
variable {K : Type} [NormedField K] [CharZero K]
private theorem lawLog_subst_formal_sum_eq_add {F : MvPowerSeries (Fin 2) K} {l : PowerSeries K} (h : LawLog F l)
    {u v : MvPowerSeries (Fin 3) K} (hu : MvPowerSeries.constantCoeff u = 0)
    (hv : MvPowerSeries.constantCoeff v = 0) :
    PowerSeries.subst (MvPowerSeries.subst ![u, v] F) l =
      PowerSeries.subst u l + PowerSeries.subst v l := by
  obtain ⟨hF0, -, -, -, hc⟩ := h
  have hF : PowerSeries.subst F l = at1 0 l + at1 1 l := by
    unfold cob at hc
    linear_combination hc
  rw [← psubst_subst l hF0 (hs2 hu hv), hF, MvPowerSeries.subst_add (hs2 hu hv),
    ParO.subst_inVar _ _ (hs2 hu hv), ParO.subst_inVar _ _ (hs2 hu hv)]
  rfl
private theorem constantCoeff_at1_fin_eq_zero {n : ℕ} (k : Fin n) {f : PowerSeries K} (hf : PowerSeries.constantCoeff f = 0) :
    MvPowerSeries.constantCoeff (at1 k f : MvPowerSeries (Fin n) K) = 0 :=
  (Formalism.G.LogP.constantCoeff_subst_of_zero (σ := Unit) f
    (b := fun _ => (MvPowerSeries.X k : MvPowerSeries (Fin n) K)) (fun _ => by simp)).trans hf
end Norm
end Formalism.L2.Th1.B.E2
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.E2
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob in3)
open Formalism.G.LogP (hs2 hs3 subst2_subst psubst_subst subst_XX subst_zero')
variable {K : Type} [NormedField K] [CharZero K]
namespace Formalism.L2.Th1.B.E2
theorem _root_.solution {F : MvPowerSeries (Fin 2) K} {l i : PowerSeries K} (h : LawLog F l)
    (hi : IsInv l i) (j k : Fin 3) :
    PowerSeries.subst (lawDifferenceThree F i j k) l = at1 j l - at1 k l := by
  unfold lawDifferenceThree
  rw [lawLog_subst_formal_sum_eq_add h (cX j) (constantCoeff_at1_fin_eq_zero k hi.1), ← ParE.subst_inVar k l hi.1, hi.2.2,
    sub_eq_add_neg]
  congr 1
  unfold at1
  rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X k), map_neg]
end Formalism.L2.Th1.B.E2
