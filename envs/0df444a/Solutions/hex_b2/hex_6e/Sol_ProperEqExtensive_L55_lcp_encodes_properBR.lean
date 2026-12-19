-- Prove2me | solution 1 for ProperEqExtensive.L55.lcp_encodes_properBR
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:09:35.45288+00:00
-- url     : https://prove2.me/submissions/7311e6f5-80e2-4c89-91ca-52bed9f117a5

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_30.hex_9c.Thm_ProperEqExtensive_L55_ustar_system

namespace ProperEqExtensive.L55

open ProperEqExtensive

lemma pos_part_mul_eq_zero (a b : ℝ) : max a 0 * max b 0 = 0 ↔ (0 < b → a ≤ 0) := by
  constructor
  · intro h hb
    rw [max_eq_left hb.le] at h
    rcases mul_eq_zero.1 h with h | h
    · by_contra ha; push_neg at ha; rw [max_eq_left ha.le] at h; linarith
    · linarith
  · intro h
    rcases le_or_gt b 0 with hb | hb
    · rw [max_eq_right hb, mul_zero]
    · rw [max_eq_right (h hb), zero_mul]

theorem lcp_encodes_properBR' (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (x : Fin T.m → ℝ)
    (Ws : Fin T.m → Fin T.m → ℝ) (Wd : Fin T.m → Fin T.k → ℝ)
    (h1 : ∀ σ σ', Ws σ σ' = u σ' + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = σ'), Wd σ j)
    (h2 : ∀ σ j a, a ∈ T.acts j → T.Anc a σ → Wd σ j = Ws σ a)
    (h3 : ∀ σ j, (∀ a ∈ T.acts j, ¬ T.Anc a σ) →
      (∀ a ∈ T.acts j, Ws σ a ≤ Wd σ j) ∧ ∃ a ∈ T.acts j, Wd σ j = Ws σ a) :
    (x ∈ T.seqPoly ∧ (∀ σ, (ε / 2) ^ T.m ≤ x σ) ∧
      ∀ σ σ', max (x σ - ε * x σ') 0 * max (Ws σ' T.root - Ws σ T.root) 0 = 0) ↔
    T.IsSeqProperBRFloor u ε x := by
  have hW : ∀ σ, Ws σ T.root = T.ustar u σ := ustar_system T u Ws Wd h1 h2 h3
  have key : ∀ σ σ', max (x σ - ε * x σ') 0 * max (Ws σ' T.root - Ws σ T.root) 0 = 0 ↔
      (T.ustar u σ < T.ustar u σ' → x σ ≤ ε * x σ') := by
    intro σ σ'
    rw [pos_part_mul_eq_zero, hW, hW, sub_pos, sub_nonpos]
  unfold TFDP.IsSeqProperBRFloor
  simp only [key]

end ProperEqExtensive.L55

open ProperEqExtensive in
theorem solution (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (x : Fin T.m → ℝ)
    (Ws : Fin T.m → Fin T.m → ℝ) (Wd : Fin T.m → Fin T.k → ℝ)
    (h1 : ∀ σ σ', Ws σ σ' = u σ' + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = σ'), Wd σ j)
    (h2 : ∀ σ j a, a ∈ T.acts j → T.Anc a σ → Wd σ j = Ws σ a)
    (h3 : ∀ σ j, (∀ a ∈ T.acts j, ¬ T.Anc a σ) →
      (∀ a ∈ T.acts j, Ws σ a ≤ Wd σ j) ∧ ∃ a ∈ T.acts j, Wd σ j = Ws σ a) :
    (x ∈ T.seqPoly ∧ (∀ σ, (ε / 2) ^ T.m ≤ x σ) ∧
      ∀ σ σ', max (x σ - ε * x σ') 0 * max (Ws σ' T.root - Ws σ T.root) 0 = 0) ↔
    T.IsSeqProperBRFloor u ε x :=
  ProperEqExtensive.L55.lcp_encodes_properBR' T u ε x Ws Wd h1 h2 h3
