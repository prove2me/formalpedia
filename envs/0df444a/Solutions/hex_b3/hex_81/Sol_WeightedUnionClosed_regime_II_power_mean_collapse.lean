-- Prove2me | solution 1 for WeightedUnionClosed.regime_II_power_mean_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:43:33.684037+00:00
-- url     : https://prove2.me/submissions/05c0734d-de13-4098-8259-ed04e56b0e75

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution
    {α W : Type} (J : JoinSemilattice α)
    (leW ltW : W → W → Prop) (zeroW : W)
    (hnonneg : ∀ x, leW zeroW x)
    (htotal : ∀ x y, leW x y ∨ ltW y x)
    (hzero_or_pos : ∀ x, x = zeroW ∨ ltW zeroW x)
    (M : PowerMeanRel W leW ltW zeroW)
    (w : α → W) :
    (∀ a b, M.meanLe (w a) (w b) (w (J.join a b))) ↔
      (IsUnionClosed J (fun a => ltW zeroW (w a)) ∧
       ∀ a b, ltW zeroW (w a) → ltW zeroW (w b) → leJ J a b → leW (w a) (w b)) := by
  constructor
  · intro hM
    refine ⟨?_, ?_⟩
    · intro a b ha hb
      exact M.pos_closure (w a) (w b) (w (J.join a b)) ha hb (hM a b)
    · intro a b ha hb hab
      have hjoin : w (J.join a b) = w b := by rw [hab]
      have hMb : M.meanLe (w a) (w b) (w b) := by
        have h0 := hM a b
        rw [hjoin] at h0
        exact h0
      cases htotal (w a) (w b) with
      | inl hle => exact hle
      | inr hlt => exact False.elim (M.strict_gt_right (w a) (w b) hb hlt hMb)
  · rintro ⟨huc, hmon⟩ a b
    cases hzero_or_pos (w a) with
    | inl ha0 =>
      rw [ha0]
      exact M.zero_left_meanLe (w b) (w (J.join a b)) (hnonneg _)
    | inr hapos =>
      cases hzero_or_pos (w b) with
      | inl hb0 =>
        rw [hb0]
        exact M.zero_right_meanLe (w a) (w (J.join a b)) (hnonneg _)
      | inr hbpos =>
        have hub : ltW zeroW (w (J.join a b)) := huc a b hapos hbpos
        have ha_le_ab : leJ J a (J.join a b) := by
          unfold leJ
          rw [← J.join_assoc, J.join_idem]
        have hb_le_ab : leJ J b (J.join a b) := by
          unfold leJ
          rw [J.join_comm b (J.join a b), J.join_assoc, J.join_idem]
        exact M.max_implies_meanLe (w a) (w b) (w (J.join a b))
          (hmon a (J.join a b) hapos hub ha_le_ab)
          (hmon b (J.join a b) hbpos hub hb_le_ab)
