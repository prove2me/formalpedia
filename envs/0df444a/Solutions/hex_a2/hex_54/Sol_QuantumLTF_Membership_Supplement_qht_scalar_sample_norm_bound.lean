-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_scalar_sample_norm_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T12:21:30.190228+00:00
-- url     : https://prove2.me/submissions/c768c8f5-aee0-434b-aebd-09ebce5e631d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma


import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Theorems.hex_46.hex_1c.Thm_QuantumLTF_Membership_Supplement_qht_scalar_reciprocal_norm

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement
set_option autoImplicit false
theorem solution :
    ∃ Cg : ℝ, 0 < Cg ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∀ k : Fin D, ‖discreteHermiteKet q k‖^2 ≤ 1 + δ^2/16 := by
  obtain ⟨B,hB,hquad⟩ := qht_scalar_reciprocal_norm
  let Cg : ℝ := max 1 (16*B)
  have hc : 1 ≤ Cg := le_max_left _ _
  refine ⟨Cg,lt_of_lt_of_le zero_lt_one hc,?_⟩
  intro D q hD hDq δ hδ hδ' hlog hgrid k
  let M : ℝ := (2:ℝ)^q
  have hM : 0 < M := by dsimp [M]; positivity
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hδbase : 1 ≤ 1/δ := (le_div_iff₀ hδ).2 (by linarith)
  have ha : 1 ≤ (D:ℝ)^(9/4:ℝ) := Real.one_le_rpow hd (by norm_num)
  have hb : 1 ≤ (1/δ)^(13/4:ℝ) := Real.one_le_rpow hδbase (by norm_num)
  have hdM : (D:ℝ)^(9/4:ℝ) ≤ M := by
    calc
      _ = 1*(D:ℝ)^(9/4:ℝ)*1 := by ring
      _ ≤ Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) := by gcongr
      _ ≤ _ := hgrid
  have hdRoot : (D:ℝ) ≤ M^(4/9:ℝ) := by
    convert Real.rpow_le_rpow (by positivity) hdM (by norm_num : (0:ℝ) ≤ 4/9) using 1
    rw [← Real.rpow_mul (by positivity : 0 ≤ (D:ℝ)), show (9/4:ℝ)*(4/9)=1 by norm_num,
      Real.rpow_one]
  have hk : (k.val:ℝ) ≤ M^(4/9:ℝ) :=
    (by exact_mod_cast k.isLt.le : (k.val:ℝ) ≤ (D:ℝ)).trans hdRoot
  have hδpow : (δ^2)⁻¹ ≤ (1/δ)^(13/4:ℝ) := by
    rw [← inv_pow, ← one_div, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hδbase (by norm_num)
  have hBM : 16*B*(δ^2)⁻¹ ≤ M := by
    calc
      _ = 16*B*1*(δ^2)⁻¹ := by ring
      _ ≤ Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) := by
        have h : 16*B ≤ Cg := le_max_right _ _
        gcongr
      _ ≤ _ := hgrid
  have hfin : B/M ≤ δ^2/16 := by
    apply (div_le_iff₀ hM).2
    have hn : δ^2 ≠ 0 := by positivity
    have he := mul_le_mul_of_nonneg_right hBM (show 0 ≤ δ^2 by positivity)
    rw [mul_assoc, inv_mul_cancel₀ hn, mul_one] at he
    linarith
  exact (hquad q k hk).trans (add_le_add (le_refl 1) hfin)
