-- Prove2me | solution 1 for LipStableCA.claim_4_16
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:41:44.222188+00:00
-- url     : https://prove2.me/submissions/6b9f5ba7-2a7d-4e1d-aa7b-e8a59fa304ab

import Definitions.hex_e0.hex_c9.Def_LipStableCA_hardProfile
import Definitions.hex_10.hex_9b.Def_LipStableCA_profileDist

open LipStableCA

private theorem ham_le {m : ℕ} (b σ : Code m) : (hammingDist b σ : ℝ) ≤ (codeLength m : ℝ) := by
  exact_mod_cast (show hammingDist b σ ≤ codeLength m by
    simpa using (hammingDist_le_card_fintype (x := b) (y := σ)))

private theorem bonus_nn {m : ℕ} {ϵ : ℝ} (h0 : 0 < ϵ) (σ b : Code m) : 0 ≤ bonus ϵ σ b :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (ham_le b σ))

private theorem ld_same {x : ℝ} (hx : 0 ≤ x) : ld x x = 0 := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, ld]
  · simp [ld, h.ne', h]

private theorem ld_bound {x y d : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hd : 0 ≤ d) (hxy : x - y ≤ d) (hyx : y - x ≤ d) : ld x y ≤ ENNReal.ofReal d := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  simp only [ld, xp.ne', false_and, xp, yp, and_self, if_false, if_true]
  apply ENNReal.ofReal_le_ofReal
  have h : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → a - b ≤ d → Real.log (a / b) ≤ d := by
    intro a b ha hb hab
    have hap : 0 < a := by linarith
    have hbp : 0 < b := by linarith
    apply (Real.log_le_sub_one_of_pos (div_pos hap hbp)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hbp]
    nlinarith
  apply abs_le.mpr
  refine ⟨?_, h x y hx hy hxy⟩
  have ht := h y x hy hx hyx
  rw [Real.log_div yp.ne' xp.ne'] at ht
  rw [Real.log_div xp.ne' yp.ne']
  linarith

theorem solution {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16) (σ σ' : Code m) (l : Fin (codeLength m))
    (hne : σ l ≠ σ' l) (heq : ∀ j, j ≠ l → σ j = σ' j) :
    profileDist (hardProfile z ϵ σ) (hardProfile z ϵ σ') ≤
      ENNReal.ofReal (16 * ϵ / (codeLength m : ℝ)) := by
  have hpos : 0 ≤ 16 * ϵ / (codeLength m : ℝ) := by positivity
  have hham : hammingDist σ σ' = 1 := by
    unfold hammingDist
    have h : (Finset.univ.filter fun j => σ j ≠ σ' j) = {l} := by
      ext j
      by_cases hj : j = l
      · simp [hj, hne]
      · simp [hj, heq j hj]
    rw [h, Finset.card_singleton]
  have hz2 : deltaI (hardProfile z ϵ σ) (hardProfile z ϵ σ') 1 ≤ 0 := by
    apply iSup_le; intro B; apply iSup_le; intro _
    change ld (hardValuation₂ z B) (hardValuation₂ z B) ≤ 0
    exact (ld_same (by unfold hardValuation₂; split <;> norm_num)).le
  rw [profileDist, Fin.sum_univ_two, le_antisymm hz2 bot_le, add_zero]
  apply iSup_le; intro B; apply iSup_le; intro _
  change ld (hardValuation₁ z ϵ σ B) (hardValuation₁ z ϵ σ' B) ≤ _
  unfold hardValuation₁
  split
  · rw [ld_same le_rfl]; exact bot_le
  split
  · rw [ld_same (by positivity)]; exact bot_le
  split
  · next h =>
      let b := h.choose
      have h1' : (hammingDist b σ : ℝ) ≤ hammingDist b σ' + (1 : ℝ) := by
        exact_mod_cast (show hammingDist b σ ≤ hammingDist b σ' + 1 by
          simpa only [hammingDist_comm σ' σ, hham] using hammingDist_triangle b σ' σ)
      have h2' : (hammingDist b σ' : ℝ) ≤ hammingDist b σ + (1 : ℝ) := by
        exact_mod_cast (show hammingDist b σ' ≤ hammingDist b σ + 1 by
          simpa only [hham] using hammingDist_triangle b σ σ')
      apply ld_bound (le_add_of_nonneg_right (bonus_nn h0 σ b))
        (le_add_of_nonneg_right (bonus_nn h0 σ' b)) hpos
      · unfold bonus; nlinarith [mul_le_mul_of_nonneg_left h2' hpos]
      · unfold bonus; nlinarith [mul_le_mul_of_nonneg_left h1' hpos]
  · rw [ld_same zero_le_one]; exact bot_le
