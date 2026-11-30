-- Prove2me | solution 1 for NCPSeqOpt.AugLag.Supplement.remark_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:13.913825+00:00
-- url     : https://prove2.me/submissions/fb6073eb-b1e2-4d0b-8f40-79304d93ba64

import Mathlib
import Definitions.hex_4f.hex_b4.Def_MoreauProx_Decomposition_Cones
import Definitions.hex_2b.hex_af.Def_NCPSeqOpt_AugLag_Setting
import Definitions.hex_24.hex_c2.Def_StrictCQ_CAKKT_Setting
import Definitions.hex_5f.hex_ee.Def_NCPSeqOpt_AugLag_Supplement_Setting

open NCPSeqOpt
open NCPSeqOpt.AugLag
open NCPSeqOpt.AugLag.Supplement

open MoreauProx.Decomposition NCPSeqOpt.AugLag
open scoped InnerProductSpace
open Filter Topology

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → E) (hG : ContDiff ℝ 1 G)
    (K : Set E) (hK : IsClosedConvexCone K)
    (xbar : EuclideanSpace ℝ (Fin n)) (hfeas : G xbar ∈ K) :
    (KA G K xbar 0 = {w | ∃ Λ ∈ polarCone K, ⟪Λ, G xbar⟫_ℝ = 0 ∧ adjD G xbar Λ = w} ∧
      KT G K xbar 0 = {w | ∃ Λ ∈ polarCone K, ⟪Λ, G xbar⟫_ℝ = 0 ∧ adjD G xbar Λ = w} ∧
      KAGP G K xbar 0 = {w | ∃ Λ ∈ polarCone K, ⟪Λ, G xbar⟫_ℝ = 0 ∧ adjD G xbar Λ = w} ∧
      KC G K xbar 0 = {w | ∃ Λ ∈ polarCone K, ⟪Λ, G xbar⟫_ℝ = 0 ∧ adjD G xbar Λ = w}) ∧
    ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f →
      (IsKKT f G K xbar ↔ -gradient f xbar ∈ KA G K xbar 0) ∧
      (IsKKT f G K xbar ↔ -gradient f xbar ∈ KT G K xbar 0) ∧
      (IsKKT f G K xbar ↔ -gradient f xbar ∈ KAGP G K xbar 0) ∧
      (IsKKT f G K xbar ↔ -gradient f xbar ∈ KC G K xbar 0) := by
        set z := G xbar with hz
        have hpK : proj K z = z := by
          have hex : ∃ v, IsProj K z v := ⟨z, hfeas, fun u _ => by simp⟩
          unfold proj
          rw [dif_pos hex]
          have h := hex.choose_spec.2 z hfeas
          simp only [sub_self, norm_zero] at h
          have : z - hex.choose = 0 := norm_le_zero_iff.mp h
          exact (sub_eq_zero.mp this).symm
        have hpKo : proj (polarCone K) z = 0 := by
          have hex : ∃ v, IsProj (polarCone K) z v := by
            refine ⟨0, fun x _ => by simp, fun u hu => ?_⟩
            have h1 : ⟪z, u⟫_ℝ ≤ 0 := hu z hfeas
            rw [sub_zero]
            have h2 : ‖z - u‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, u⟫_ℝ + ‖u‖ ^ 2 := norm_sub_sq_real z u
            have h3 : ‖z‖ ^ 2 ≤ ‖z - u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
            exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h3
          unfold proj
          rw [dif_pos hex]
          obtain ⟨hv, h⟩ := hex.choose_spec
          have h0 := h 0 (fun x _ => by simp)
          set v := hex.choose
          have h1 : ⟪z, v⟫_ℝ ≤ 0 := hv z hfeas
          rw [sub_zero] at h0
          have h2 : ‖z - v‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real z v
          have h3 : ‖z - v‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
          have h4 : ‖v‖ ^ 2 ≤ 0 := by nlinarith
          have h5 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
          exact norm_eq_zero.mp h5
        have hA : KA G K xbar 0 = {w | ∃ Λ ∈ polarCone K, ⟪Λ, G xbar⟫_ℝ = 0 ∧ adjD G xbar Λ = w} := by
          ext w
          constructor
          · rintro ⟨Λ, hΛ, y, hy, _, h2, h3⟩
            have : y = 0 := norm_le_zero_iff.mp hy
            subst this
            exact ⟨Λ, hΛ, by simpa using h2, h3⟩
          · rintro ⟨Λ, hΛ, h2, h3⟩
            exact ⟨Λ, hΛ, 0, by simp, by simpa using hfeas, by simpa using h2, h3⟩
        have hT : KT G K xbar 0 = {w | ∃ Λ ∈ polarCone K, ⟪Λ, G xbar⟫_ℝ = 0 ∧ adjD G xbar Λ = w} := by
          ext w
          constructor
          · rintro ⟨Λ, hΛ, h2, h3⟩
            exact ⟨Λ, hΛ, abs_nonpos_iff.mp h2, h3⟩
          · rintro ⟨Λ, hΛ, h2, h3⟩
            exact ⟨Λ, hΛ, by rw [h2]; simp, h3⟩
        have hAGP : KAGP G K xbar 0 = {w | ∃ Λ ∈ polarCone K, ⟪Λ, G xbar⟫_ℝ = 0 ∧ adjD G xbar Λ = w} := by
          ext w
          constructor
          · rintro ⟨Λ, hΛ, h2, h3⟩
            rw [hpK] at h2
            exact ⟨Λ, hΛ, abs_nonpos_iff.mp h2, h3⟩
          · rintro ⟨Λ, hΛ, h2, h3⟩
            exact ⟨Λ, hΛ, by rw [hpK, hz, h2]; simp, h3⟩
        have hC : KC G K xbar 0 = {w | ∃ Λ ∈ polarCone K, ⟪Λ, G xbar⟫_ℝ = 0 ∧ adjD G xbar Λ = w} := by
          ext w
          constructor
          · rintro ⟨Λ, hΛ, h2, h3⟩
            rw [hpK] at h2
            exact ⟨Λ, hΛ, abs_nonpos_iff.mp (le_trans (le_max_left _ _) h2), h3⟩
          · rintro ⟨Λ, hΛ, h2, h3⟩
            refine ⟨Λ, hΛ, ?_, h3⟩
            rw [hpK, hpKo, hz, h2]; simp
        have key : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, (IsKKT f G K xbar ↔
            -gradient f xbar ∈ {w | ∃ Λ ∈ polarCone K, ⟪Λ, G xbar⟫_ℝ = 0 ∧ adjD G xbar Λ = w}) := by
          intro f
          constructor
          · rintro ⟨_, Λ, hΛ, h1, h2⟩
            exact ⟨Λ, hΛ, h2, by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1⟩
          · rintro ⟨Λ, hΛ, h2, h3⟩
            exact ⟨hfeas, Λ, hΛ, by rw [h3]; simp, h2⟩
        refine ⟨⟨hA, hT, hAGP, hC⟩, fun f _ => ?_⟩
        rw [hA, hT, hAGP, hC]
        exact ⟨key f, key f, key f, key f⟩
