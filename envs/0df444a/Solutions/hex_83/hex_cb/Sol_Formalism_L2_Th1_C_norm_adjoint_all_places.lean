-- Prove2me | solution 1 for Formalism.L2.Th1.C.norm_adjoint_all_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:55:58.781396+00:00
-- url     : https://prove2.me/submissions/e8b13172-28f4-4378-b907-1ce00fc6c7ef

import Definitions.hex_4d.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_IsotropicVanish
import Definitions.hex_b1.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Points
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_f1.hex_f5.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ArithmeticFrobeniusAction
import Mathlib
import Definitions.hex_79.hex_62.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HyperbolicPlaneSplit
import Definitions.hex_e3.hex_fb.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FourFoldOrthogonalSum
import Definitions.hex_1c.hex_87.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FinsuppZmodOneEqSingle
import Definitions.hex_3e.hex_12.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BimultiplicativeDivisibleTorsion
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_2b.hex_ee.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_UnitaryInverseIdentity
import Theorems.hex_f0.hex_2a.Thm_Formalism_L2_Th1_C_adjoint_from_norm_form
import Theorems.hex_ad.hex_1d.Thm_Formalism_L2_Th1_C_adjoint_additive_alt
import Theorems.hex_91.hex_14.Thm_Formalism_L2_Th1_C_Calc_pt_toM
import Theorems.hex_04.hex_b7.Thm_Formalism_L2_Th1_C_Calc_pt_smul
import Theorems.hex_c9.hex_03.Thm_Formalism_L2_Th1_C_Calc_cls_eq
import Theorems.hex_b1.hex_51.Thm_Formalism_L2_Th1_C_Calc_cls_smul
import Theorems.hex_85.hex_8a.Thm_Formalism_L2_Th1_C_Calc_algebraMap_inj
import Theorems.hex_8b.hex_69.Thm_Formalism_L2_Th1_C_Calc_algebraMap_nm
import Theorems.hex_4b.hex_f4.Thm_Formalism_L2_Th1_C_Calc_algebraMap_tr
import Theorems.hex_17.hex_bf.Thm_Formalism_L2_Th1_C_Calc_cob_add
import Theorems.hex_d2.hex_06.Thm_Formalism_L2_Th1_C_Calc_cob_adj
import Theorems.hex_52.hex_a4.Thm_Formalism_L2_Th1_C_Calc_cob_zlin
import Theorems.hex_ae.hex_67.Thm_Formalism_L2_Th1_C_Calc_phi_norm
import Theorems.hex_c0.hex_4b.Thm_Formalism_L2_Th1_C_Calc_two_torsion_free
import Theorems.hex_56.hex_a5.Thm_Formalism_L2_Th1_C_Calc_nm_two
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_ba.hex_ef.Thm_Formalism_HermitianLattices_IntegralLatticeDensity_norm_for_all_alpha
import Theorems.hex_a3.hex_d0.Thm_Formalism_L2_Th1_C_Pts_isPt_X
import Theorems.hex_e7.hex_e4.Thm_Formalism_L2_Th1_C_Pts_mulBy_eq_fmul
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.C
open Pts Calc Formalism.HermitianLattices.IntegralLatticeDensity
namespace Formalism.L2.Th1.C
theorem _root_.solution : NormAdjAll := by
  intro K _ _ R l linv ph hFr O _ _ τ hE hB hZ hF1 h2 hu2 hsum hNu
  have D : Data R l linv τ := ⟨hFr.1, hFr.2.1, hE, hB⟩
  have hAu : ∀ u : Oˣ, AdjAt R l linv ph (τ u) (τ (star (u : O))) := by
    intro u
    have hne : τ (u : O) ≠ 0 := (u.isUnit.map τ).ne_zero
    have hinv : τ ((u⁻¹ : Oˣ) : O) = (τ (u : O))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, Units.inv_mul, map_one]
    refine adjoint_from_norm_form K R l linv ph _ _ hFr hne (hE _) (hinv ▸ hE _) (hE _) (hNu u) ?_
    rw [← map_mul]
    exact hZ _ (by rw [star_mul', star_star, mul_comm])
  have hA : ∀ α : O, AdjAt R l linv ph (τ α) (τ (star α)) := by
    intro α
    obtain ⟨u, v, rfl⟩ := hsum α
    rw [star_add, map_add, map_add]
    exact adjoint_additive_alt K R l linv ph _ _ _ _ hFr hF1 (hE _) (hE _) (hE _) (hE _) (hAu u) (hAu v)
  intro α
  refine ⟨?_, hA α⟩
  obtain ⟨u, v, rfl⟩ := hsum α
  obtain ⟨w, hw⟩ := hu2
  have htwo : phi D ph ((2 : O) • toM D PowerSeries.X isPt_X) =
      (4 : saRing O) • phi D ph (toM D PowerSeries.X isPt_X) := by
    rw [← nm_two, ← hw]
    exact phi_norm D (hNu w) _
  have key := norm_for_all_alpha (saRing O) O (ptsSub D Unit) (Ser τ Unit ⧸ lgSub D Unit)
    (phi D ph) nm tr algebraMap_inj algebraMap_nm algebraMap_tr (cob_add D hF1)
    (fun z a b => cob_zlin D z (hZ z z.2) a b) (fun α a b => cob_adj D (hA α) a b)
    (two_torsion_free D h2) (u : O) (v : O) (toM D PowerSeries.X isPt_X) htwo
    (phi_norm D (hNu u) _) (phi_norm D (hNu v) _)
  unfold phi at key
  rw [pt_smul, pt_toM, ← cls_smul, cls_eq, ← mulBy_eq_fmul, PowerSeries.X_subst] at key
  have e : τ ((nm ((u : O) + v) : saRing O) : O) = τ ((u : O) + v) * τ (star ((u : O) + v)) := by
    rw [← map_mul, mul_comm]
    rfl
  rw [e] at key
  exact key
end Formalism.L2.Th1.C
