-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.HilbertPairing.upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:23:55.556513+00:00
-- url     : https://prove2.me/submissions/3775fbd8-7328-44e3-8884-e492cbd2399d

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_97.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_ClosureBound
import Theorems.hex_77.hex_51.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_q_add
import Theorems.hex_3d.hex_42.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_q_smul
import Theorems.hex_25.hex_1b.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_q_of_mem
import Theorems.hex_c7.hex_cb.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_norm_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.HilbertPairing
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PositivityTheory.KB.SpectralGap.HilbertPairing
theorem _root_.solution (W₁ W₂ W₃ : Submodule ℝ H) [W₁.HasOrthogonalProjection] [W₂.HasOrthogonalProjection]
    [W₃.HasOrthogonalProjection]
    (hcl : ∀ z ∈ (W₁ ⊓ W₂ ⊓ W₃)ᗮ, 3 / 5 * ‖z‖ ^ 2 ≤ ‖q W₁ z‖ ^ 2 + ‖q W₂ z‖ ^ 2 + ‖q W₃ z‖ ^ 2)
    (v w : H) (hv : v ∈ W₁ ⊓ W₂) (hvp : v ∈ (W₁ ⊓ W₂ ⊓ W₃)ᗮ) (hw : w ∈ W₁ ⊓ W₃)
    (hwp : w ∈ (W₁ ⊓ W₂ ⊓ W₃)ᗮ) : ⟪v, w⟫_ℝ ≤ 2 / 5 * (‖v‖ * ‖w‖) := by
  have hv1 : v ∈ W₁ := (Submodule.mem_inf.1 hv).1
  have hv2 : v ∈ W₂ := (Submodule.mem_inf.1 hv).2
  have hw1 : w ∈ W₁ := (Submodule.mem_inf.1 hw).1
  have hw3 : w ∈ W₃ := (Submodule.mem_inf.1 hw).2
  have hxp : ‖w‖ • v + ‖v‖ • w ∈ (W₁ ⊓ W₂ ⊓ W₃)ᗮ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hvp) (Submodule.smul_mem _ _ hwp)
  have e1 : q W₁ (‖w‖ • v + ‖v‖ • w) = 0 :=
    q_of_mem W₁ (W₁.add_mem (W₁.smul_mem _ hv1) (W₁.smul_mem _ hw1))
  have e2 : q W₂ (‖w‖ • v + ‖v‖ • w) = ‖v‖ • q W₂ w := by
    rw [q_add, q_smul, q_smul, q_of_mem W₂ hv2, smul_zero, zero_add]
  have e3 : q W₃ (‖w‖ • v + ‖v‖ • w) = ‖w‖ • q W₃ v := by
    rw [q_add, q_smul, q_smul, q_of_mem W₃ hw3, smul_zero, add_zero]
  have h := hcl _ hxp
  rw [e1, e2, e3, norm_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm,
    abs_norm] at h
  have hxn : ‖‖w‖ • v + ‖v‖ • w‖ ^ 2 = 2 * (‖v‖ * ‖w‖) ^ 2 + 2 * (‖v‖ * ‖w‖) * ⟪v, w⟫_ℝ := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_norm, abs_norm]
    ring
  rw [hxn] at h
  have n2 := norm_split W₂ w
  have n3 := norm_split W₃ v
  have c2 : |⟪v, w⟫_ℝ| ≤ ‖W₂.starProjection w‖ * ‖v‖ := by
    have : ⟪W₂.starProjection w, v⟫_ℝ = ⟪w, v⟫_ℝ := by
      rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hv2]
    rw [real_inner_comm, ← this]
    exact abs_real_inner_le_norm _ _
  have c3 : |⟪v, w⟫_ℝ| ≤ ‖W₃.starProjection v‖ * ‖w‖ := by
    have : ⟪W₃.starProjection v, w⟫_ℝ = ⟪v, w⟫_ℝ := by
      rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hw3]
    rw [← this]
    exact abs_real_inner_le_norm _ _
  have s2 : ⟪v, w⟫_ℝ ^ 2 ≤ (‖W₂.starProjection w‖ * ‖v‖) ^ 2 :=
    sq_le_sq.2 (c2.trans (le_abs_self _))
  have s3 : ⟪v, w⟫_ℝ ^ 2 ≤ (‖W₃.starProjection v‖ * ‖w‖) ^ 2 :=
    sq_le_sq.2 (c3.trans (le_abs_self _))
  have m2 : ‖v‖ ^ 2 * ‖w‖ ^ 2 = ‖v‖ ^ 2 * ‖W₂.starProjection w‖ ^ 2 + ‖v‖ ^ 2 * ‖q W₂ w‖ ^ 2 := by
    rw [n2]; ring
  have m3 : ‖w‖ ^ 2 * ‖v‖ ^ 2 = ‖w‖ ^ 2 * ‖W₃.starProjection v‖ ^ 2 + ‖w‖ ^ 2 * ‖q W₃ v‖ ^ 2 := by
    rw [n3]; ring
  have key : 3 / 5 * (2 * (‖v‖ * ‖w‖) ^ 2 + 2 * (‖v‖ * ‖w‖) * ⟪v, w⟫_ℝ) ≤
      2 * (‖v‖ * ‖w‖) ^ 2 - 2 * ⟪v, w⟫_ℝ ^ 2 := by
    nlinarith [h, s2, s3, m2, m3]
  have hcs : -(‖v‖ * ‖w‖) ≤ ⟪v, w⟫_ℝ := (abs_le.1 (abs_real_inner_le_norm v w)).1
  have hA : 0 ≤ ‖v‖ * ‖w‖ := by positivity
  nlinarith [key, hcs, hA]
end PositivityTheory.KB.SpectralGap.HilbertPairing
