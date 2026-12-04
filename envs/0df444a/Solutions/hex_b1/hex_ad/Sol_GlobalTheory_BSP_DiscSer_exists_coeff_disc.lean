-- Prove2me | solution 1 for GlobalTheory.BSP.DiscSer.exists_coeff_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:48:11.731763+00:00
-- url     : https://prove2.me/submissions/1df793a1-fe2f-41c4-acdd-4b11531e3d7b

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormCoeffWittDisc
import Theorems.hex_c4.hex_ee.Thm_GlobalTheory_BSP_DiscSer_phi_alg
import Theorems.hex_2f.hex_4d.Thm_GlobalTheory_BSP_DiscSer_aPre_apply
import Theorems.hex_d4.hex_62.Thm_GlobalTheory_BSP_DiscSer_norm_aPre_le
import Theorems.hex_43.hex_23.Thm_GlobalTheory_BSP_DiscSer_norm_le_of_aPre
import Theorems.hex_8f.hex_60.Thm_GlobalTheory_BSP_DiscSer_continuous_aPre
import Theorems.hex_0d.hex_bc.Thm_GlobalTheory_BSP_DiscSer_norm_aPre_le_const
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_7e.hex_f5.Thm_GlobalTheory_BSP_denseRange_ofPre
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscSer
variable (l : ℕ) {W : Type} [CommRing W] (ρ : ℝ≥0)
namespace GlobalTheory.BSP.DiscSer
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (ρ : ℝ≥0), 0 < ρ → ρ < 1 →
    ∃ a : ℕ → (bk.DS ρ →+ Disc l (0 : Wq l bk.a) 1),
      (∀ n x, a n (toDisc l (X : bk.S) ρ x) = toDisc l (0 : Wq l bk.a) 1 (coeff n x)) ∧
      (∀ n y, ‖a n y‖ * (ρ : ℝ) ^ n ≤ ‖y‖) ∧
      (∀ y (r : ℝ), 0 ≤ r → (∀ n, ‖a n y‖ * (ρ : ℝ) ^ n ≤ r) → ‖y‖ ≤ r) ∧
      ∀ y, Filter.Tendsto (fun n => ‖a n y‖ * (ρ : ℝ) ^ n) Filter.atTop (nhds 0) := by
  intro l _ K bk ρ hρ0 hρ1
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have hl' : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hc := fun n => continuous_aPre l (W := Wq l bk.a) ρ hl hρ0 hρ1.le n
  let A : ℕ → (bk.DS ρ →+ Disc l (0 : Wq l bk.a) 1) := fun n => (aPre l ρ n).completion (hc n)
  have hA : ∀ n y, A n (ofPre l (X : bk.S) ρ y) = ofPre l (0 : Wq l bk.a) 1 (aPre l ρ n y) := fun n y =>
    AddMonoidHom.completion_coe _ _ y
  have hAc : ∀ n, Continuous (A n) := fun n => AddMonoidHom.continuous_completion _ _
  have h2 : ∀ n y, ‖A n y‖ * (ρ : ℝ) ^ n ≤ ‖y‖ := by
    intro n y
    refine (denseRange_ofPre l (X : bk.S) ρ).induction_on y
      (isClosed_le (((hAc n).norm).mul continuous_const) continuous_norm) fun y => ?_
    rw [hA, norm_ofPre, norm_ofPre]
    exact norm_aPre_le l ρ hl hρ1.le y n
  refine ⟨A, fun n x => ?_, h2, fun y r hr h => ?_, fun y => ?_⟩
  · change A n (ofPre l (X : bk.S) ρ (algebraMap _ _ x)) = ofPre l (0 : Wq l bk.a) 1 (algebraMap _ _ (coeff n x))
    rw [hA, aPre_apply, phi_alg, coeff_map]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨z, hz⟩ := (denseRange_ofPre l (X : bk.S) ρ).exists_dist_lt y (half_pos hε)
    rw [dist_eq_norm] at hz
    have hz' : ‖z‖ ≤ r + ε / 2 := by
      refine norm_le_of_aPre l ρ hρ0 hρ1 z _ (by positivity) fun n => ?_
      rw [show ‖aPre l ρ n z‖ = ‖ofPre l (0 : Wq l bk.a) 1 (aPre l ρ n z)‖ from (norm_ofPre l (0 : Wq l bk.a) 1 _).symm, show ofPre l (0 : Wq l bk.a) 1 (aPre l ρ n z) =
        A n y - A n (y - ofPre l (X : bk.S) ρ z) by rw [map_sub, sub_sub_cancel, hA]]
      refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
      rw [add_mul]
      exact add_le_add (h n) ((h2 n _).trans hz.le)
    calc ‖y‖ ≤ ‖y - ofPre l (X : bk.S) ρ z‖ + ‖ofPre l (X : bk.S) ρ z‖ := norm_le_norm_sub_add _ _
      _ ≤ ε / 2 + (r + ε / 2) := add_le_add hz.le (by rw [norm_ofPre]; exact hz')
      _ = r + ε := by ring
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨z, hz⟩ := (denseRange_ofPre l (X : bk.S) ρ).exists_dist_lt y (half_pos hε)
    rw [dist_eq_norm] at hz
    obtain ⟨C, hC⟩ := norm_aPre_le_const l ρ hl z
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) (show (0 : ℝ) < C + 1 by linarith))
      (show (ρ : ℝ) < 1 by exact_mod_cast hρ1)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hρn : (ρ : ℝ) ^ n ≤ (ρ : ℝ) ^ N := pow_le_pow_of_le_one (by positivity) (by exact_mod_cast hρ1.le) hn
    rw [lt_div_iff₀ (by linarith)] at hN
    have e : A n y = A n (y - ofPre l (X : bk.S) ρ z) + ofPre l (0 : Wq l bk.a) 1 (aPre l ρ n z) := by
      rw [← hA, ← map_add, sub_add_cancel]
    rw [e]
    calc ‖A n (y - ofPre l (X : bk.S) ρ z) + ofPre l (0 : Wq l bk.a) 1 (aPre l ρ n z)‖ * (ρ : ℝ) ^ n
        ≤ (‖A n (y - ofPre l (X : bk.S) ρ z)‖ + ‖aPre l ρ n z‖) * (ρ : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [show ‖aPre l ρ n z‖ = ‖ofPre l (0 : Wq l bk.a) 1 (aPre l ρ n z)‖ from (norm_ofPre l (0 : Wq l bk.a) 1 _).symm]
          exact norm_add_le _ _
      _ = ‖A n (y - ofPre l (X : bk.S) ρ z)‖ * (ρ : ℝ) ^ n + ‖aPre l ρ n z‖ * (ρ : ℝ) ^ n := add_mul _ _ _
      _ ≤ ‖y - ofPre l (X : bk.S) ρ z‖ + C * (ρ : ℝ) ^ N :=
          add_le_add (h2 n _) (mul_le_mul (hC n) hρn (by positivity) hC0)
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add_of_lt_of_le hz ?_
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ ρ by positivity) N]
      _ = ε := add_halves ε
end GlobalTheory.BSP.DiscSer
