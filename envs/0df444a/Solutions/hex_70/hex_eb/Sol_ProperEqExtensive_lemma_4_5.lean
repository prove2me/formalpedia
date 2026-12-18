-- Prove2me | solution 1 for ProperEqExtensive.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T04:51:36.740609+00:00
-- url     : https://prove2.me/submissions/36b6b871-3ed3-4310-a2e1-8f3d3b6d7ea8

import Theorems.hex_dc.hex_5c.Thm_ProperEqExtensive_lemma_4_3

open ProperEqExtensive

theorem solution (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (xs : Fin T.m → ℝ)
    (sel : Fin T.m → (Fin T.m → ℝ)) (hctx : T.IsSec4Ctx u ε xs sel)
    (hε1 : T.epsHat ε ≤ 1 / (2 * (T.nPure : ℝ) ^ 2 * T.m))
    (s : Fin T.m → ℝ) (hs : s ∈ T.pure) (hlt : ∀ b ∈ T.basisB sel s, ip u s < ip u b) :
    T.behav xs s ≤ T.lamBar xs sel s := by
  classical
  have hN : 0 < (T.nPure : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hs⟩)
  have hm : (1 : ℝ) ≤ T.m := by exact_mod_cast Nat.zero_lt_of_lt T.root.isLt
  have hm0 : (0 : ℝ) < T.m := zero_lt_one.trans_le hm
  have hε2 : T.epsHat ε < 1 / (T.nPure : ℝ) ^ 2 := by
    apply hε1.trans_lt
    apply one_div_lt_one_div_of_lt (by positivity)
    apply lt_of_lt_of_le _ (le_mul_of_one_le_right (by positivity) hm)
    exact lt_two_mul_self (by positivity)
  have hp : s T.root = 1 ∧ ∀ σ, s σ = 0 ∨ s σ = 1 := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨(Finset.mem_filter.mp hb).2.1, fun σ => by simp [TFDP.toReal]⟩
  unfold TFDP.lamBar
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_csInf
  · have hr : T.root ∈ T.suppSeq s := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hp.1.symm ▸ one_ne_zero⟩
    exact ⟨_, sel T.root, Finset.mem_image_of_mem sel hr, rfl⟩
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hb
  have hsσ : s ∈ T.pureThrough σ := Finset.mem_filter.mpr
    ⟨hs, (hp.2 σ).resolve_left (Finset.mem_filter.mp hσ).2⟩
  obtain ⟨⟨_, hmass⟩, hsmall, hbest, _⟩ := lemma_4_3 T u ε xs sel hctx σ
  have hu : ip u s < T.ustar u σ := (hlt _ hb).trans_eq (hbest hε2)
  calc
    T.behav xs s * (2 * T.nPure * T.m)
        ≤ (1 / (2 * (T.nPure : ℝ) ^ 2 * T.m) * xs σ) * (2 * T.nPure * T.m) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (hsmall s hsσ hu).trans (mul_le_mul_of_nonneg_right hε1 (hctx.2.1.2.1 σ).le)
    _ = xs σ / T.nPure := by field_simp
    _ ≤ T.behav xs (sel σ) := hmass
