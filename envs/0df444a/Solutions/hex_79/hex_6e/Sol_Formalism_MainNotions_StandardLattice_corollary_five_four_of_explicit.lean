-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.corollary_five_four_of_explicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:16:36.494359+00:00
-- url     : https://prove2.me/submissions/bb5b3b14-0703-4a1d-8582-35f64db8669b

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Theorems.hex_a4.hex_1d.Thm_Formalism_MainNotions_StandardLattice_weighted_log_sum_lower_bound
import Theorems.hex_b3.hex_cc.Thm_Formalism_MainNotions_StandardLattice_weights_ge_one_section_B
import Theorems.hex_20.hex_3c.Thm_Formalism_MainNotions_StandardLattice_eight_L_le_log_g
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_45.hex_e9.Thm_Formalism_HermitianLattices_GenusMassVolumes_mass_corollary
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_87.hex_12.Thm_Formalism_MainNotions_StandardLattice_dual_degree_pos
import Theorems.hex_22.hex_f1.Thm_Formalism_MainNotions_StandardLattice_dual_degree_word_pos
import Theorems.hex_0d.hex_6f.Thm_Formalism_MainNotions_StandardLattice_massI_pos
import Theorems.hex_2d.hex_1b.Thm_Formalism_MainNotions_StandardLattice_scale_one_le_L
import Theorems.hex_0b.hex_8d.Thm_Formalism_MainNotions_StandardLattice_three_le_level_of_section_B
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (sc : Scale) (C0 CY : ℝ) (h5 : Conclusion5Sharp D sc C0 CY) : VandermondeCountExplicit D sc C0 CY := by
  intro Δ w hA Γ hΓ u hT2 hf2 hT1 hT3
  have hB := hA.1
  have hg := three_le_level_of_section_B D sc C0 Δ w hB
  have hD := dual_degree_pos D hg
  have hd := dual_degree_word_pos D hg (massI_pos D D.R.k) u
  have hk := D.R.k_ge
  have hf : 1 ≤ D.R.f := le_trans one_le_two (le_trans D.R.two_le_m D.R.m_le_f)
  have hfk : 2 * D.R.f ≤ 2 ^ D.R.k := by
    have h3 : 2 ^ D.R.k = 2 * 2 ^ (D.R.k - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have hX : Real.exp (logXuD D u) ^ (D.R.f * D.R.k) = DstarD D / duStarU D u := by
    have hfR : (0 : ℝ) < D.R.f := by exact_mod_cast hf
    have hkR : (0 : ℝ) < D.R.k := by exact_mod_cast (by omega : 0 < D.R.k)
    rw [← Real.exp_nat_mul]
    unfold logXuD logXu
    push_cast
    rw [show (D.R.f : ℝ) * D.R.k * (1 / ((D.R.f : ℝ) * D.R.k) * Real.log (DstarD D / duStarU D u)) =
      Real.log (DstarD D / duStarU D u) by field_simp]
    exact Real.exp_log (div_pos hD hd)
  have hT : (2 : ℝ) ≤ ((D.mem u).A.T : ℝ) := by exact_mod_cast hT2
  obtain ⟨c1, c2, c3, c4⟩ := Formalism.HermitianLattices.GenusMassVolumes.mass_corollary D.R.f D.R.k ((D.mem u).A.T : ℝ) (Real.exp (logXuD D u)) Γ
    (DstarD D) (duStarU D u) _ (logXuD D u) (logXuD D u) hf (by omega) hfk hT (Real.exp_pos _) hΓ hD hd hX
    hT1 hT3 rfl (by rw [Real.log_exp]) (by rw [Real.log_exp])
  have hL := scale_one_le_L sc
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hΓ0 : 0 < Γ := by linarith
  have eΓ : Γ ^ (-(2 : ℝ)) = (Γ⁻¹) ^ 2 := by
    rw [Real.rpow_neg hΓ0.le, Real.rpow_two, inv_pow]
  have l1 := (h5 Δ w hA u).1
  refine ⟨⟨by rw [eΓ]; exact c1, by rw [eΓ]; exact c2⟩, by linarith, by linarith, fun hG => ⟨c4, by linarith, ?_⟩⟩
  have hm : (44 : ℝ) ≤ D.R.m := by exact_mod_cast hA.2.2.2.1
  have s1 := weighted_log_sum_lower_bound D w 1 one_pos hB.1 (fun ρ j hj => weights_ge_one_section_B D sc C0 Δ w hB ρ j hj)
  rw [Real.log_one, mul_zero] at s1
  have s2 : 16 * sc.L ≤ ∑ i : Fin 2, Real.log (D.host.g i : ℝ) := by
    rw [Fin.sum_univ_two]
    have := eight_L_le_log_g D sc C0 Δ w hB 0
    have := eight_L_le_log_g D sc C0 Δ w hB 1
    linarith
  unfold lowS at l1
  have s3 : (D.R.m : ℝ) * (16 * sc.L) ≤ (D.R.m : ℝ) * ∑ i : Fin 2, Real.log (D.host.g i : ℝ) :=
    mul_le_mul_of_nonneg_left s2 (by linarith)
  nlinarith
end Formalism.MainNotions.StandardLattice
