-- Prove2me | solution 2 for HeisenbergSU3Chasms.cb_pencil_sufficiency_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:08:33.76714+00:00
-- url     : https://prove2.me/submissions/b0ae835e-cf42-4a2f-bc78-892d1ce3df85

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_29.hex_18.Thm_HeisenbergSU3Chasms_rat_sq_nonneg
import Theorems.hex_ac.hex_76.Thm_HeisenbergSU3Chasms_sumN_mul_left
import Theorems.hex_85.hex_19.Thm_HeisenbergSU3Chasms_sumN_nonneg
import Theorems.hex_14.hex_98.Thm_HeisenbergSU3Chasms_sumN_rect_swap

open HeisenbergSU3Chasms

theorem solution (N Q_rank R_anc : Nat)
    (L : Nat → Nat → Rat) (v : Nat → Nat → Rat) :
    let lhs := sumN R_anc (fun r => sumN N (fun a => sumN N (fun b =>
                  sumN Q_rank (fun q => L q a * L q b) * v a r * v b r)))
    let rhs := sumN R_anc (fun r => sumN Q_rank (fun q =>
                  let s := sumN N (fun a => L q a * v a r)
                  s * s))
    lhs = rhs ∧ 0 ≤ lhs := by
  intro lhs rhs
  have hinner : ∀ r, sumN N (fun a => sumN N (fun b =>
      sumN Q_rank (fun q => L q a * L q b) * v a r * v b r)) =
      sumN Q_rank (fun q => (sumN N (fun a => L q a * v a r)) * (sumN N (fun a => L q a * v a r))) := by
    intro r
    have h1 : ∀ a b, sumN Q_rank (fun q => L q a * L q b) * v a r * v b r =
                     sumN Q_rank (fun q => (L q a * v a r) * (L q b * v b r)) := by
      intro a b
      induction Q_rank with
      | zero => simp only [sumN]; grind
      | succ k ih => simp only [sumN]; rw [← ih]; grind
    have h2 : sumN N (fun a => sumN N (fun b => sumN Q_rank (fun q => (L q a * v a r) * (L q b * v b r)))) =
              sumN Q_rank (fun q => sumN N (fun a => sumN N (fun b => (L q a * v a r) * (L q b * v b r)))) := by
      have ha : ∀ a, sumN N (fun b => sumN Q_rank (fun q => (L q a * v a r) * (L q b * v b r))) =
                     sumN Q_rank (fun q => sumN N (fun b => (L q a * v a r) * (L q b * v b r))) :=
        fun a => sumN_rect_swap N Q_rank (fun b q => (L q a * v a r) * (L q b * v b r))
      calc sumN N (fun a => sumN N (fun b => sumN Q_rank (fun q => (L q a * v a r) * (L q b * v b r))))
          = sumN N (fun a => sumN Q_rank (fun q => sumN N (fun b => (L q a * v a r) * (L q b * v b r)))) := by
              congr 1; funext a; exact ha a
        _ = sumN Q_rank (fun q => sumN N (fun a => sumN N (fun b => (L q a * v a r) * (L q b * v b r)))) :=
              sumN_rect_swap N Q_rank (fun a q => sumN N (fun b => (L q a * v a r) * (L q b * v b r)))
    have h3 : ∀ q, sumN N (fun a => sumN N (fun b => (L q a * v a r) * (L q b * v b r))) =
                   (sumN N (fun a => L q a * v a r)) * (sumN N (fun a => L q a * v a r)) := by
      intro q
      have h3a : ∀ a, sumN N (fun b => (L q a * v a r) * (L q b * v b r)) =
                      (L q a * v a r) * sumN N (fun b => L q b * v b r) :=
        fun a => sumN_mul_left N (L q a * v a r) (fun b => L q b * v b r)
      have h3b : sumN N (fun a => sumN N (fun b => (L q a * v a r) * (L q b * v b r))) =
                 sumN N (fun a => (sumN N (fun b => L q b * v b r)) * (L q a * v a r)) := by
        congr 1; funext a; rw [h3a a]; grind
      rw [h3b, sumN_mul_left]
    calc sumN N (fun a => sumN N (fun b => sumN Q_rank (fun q => L q a * L q b) * v a r * v b r))
        = sumN N (fun a => sumN N (fun b => sumN Q_rank (fun q => (L q a * v a r) * (L q b * v b r)))) := by
            congr 1; funext a; congr 1; funext b; exact h1 a b
      _ = sumN Q_rank (fun q => sumN N (fun a => sumN N (fun b => (L q a * v a r) * (L q b * v b r)))) := h2
      _ = sumN Q_rank (fun q => (sumN N (fun a => L q a * v a r)) * (sumN N (fun a => L q a * v a r))) := by
            congr 1; funext q; exact h3 q
  have heq : lhs = rhs := by
    dsimp only [lhs, rhs]; congr 1; funext r; exact hinner r
  refine ⟨heq, ?_⟩
  rw [heq]
  exact sumN_nonneg R_anc _ (fun r _ => sumN_nonneg Q_rank _ (fun q _ => rat_sq_nonneg _))
