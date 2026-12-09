-- Prove2me | solution 1 for ChamberDagSignCore.sign_flip_strict_ascent
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:53:05.006593+00:00
-- url     : https://prove2.me/submissions/58e02198-da20-4a70-859d-e635d6884aa2

import Definitions.hex_59.hex_a2.Def_ChamberDagSignCore_96DTVT

open ChamberDagSignCore

theorem solution {d : Nat} (w s : Fin d → Int) (M : Fin d → Bool)
    (hw : ∀ i : Fin d, 0 < w i) (hs : ∀ i : Fin d, s i < 0)
    (hne : ∃ i : Fin d, M i = true) :
    dotFin w s < dotFin w (flipSigns s M) := by
  -- Prove general helper: dotFin w (flipSigns s M) >= dotFin w s always, and > if some M i = true
  have hge : ∀ {n : Nat} (w s : Fin n → Int) (M : Fin n → Bool),
      (∀ i, 0 < w i) → (∀ i, s i < 0) → dotFin w s ≤ dotFin w (flipSigns s M) := by
    intro n
    induction n with
    | zero => intros; unfold dotFin; omega
    | succ n ih =>
      intro w s M hw hs
      unfold dotFin
      have hpre := ih (fun i => w i.castSucc) (fun i => s i.castSucc) (fun i => M i.castSucc)
        (fun i => hw i.castSucc) (fun i => hs i.castSucc)
      have hcast : (fun i : Fin n => flipSigns s M i.castSucc) =
          flipSigns (fun i => s i.castSucc) (fun i => M i.castSucc) := rfl
      rw [hcast]
      have hlast : w (Fin.last n) * s (Fin.last n) ≤ w (Fin.last n) * flipSigns s M (Fin.last n) := by
        unfold flipSigns
        cases M (Fin.last n)
        · simp
        · simp
          have hwi := hw (Fin.last n)
          have hsi := hs (Fin.last n)
          have hneg : s (Fin.last n) ≤ -s (Fin.last n) := by omega
          exact Int.mul_le_mul_of_nonneg_left hneg (by omega)
      omega
  induction d with
  | zero =>
    rcases hne with ⟨i, _⟩
    exact Fin.elim0 i
  | succ d ih =>
    unfold dotFin
    have hcast : (fun i : Fin d => flipSigns s M i.castSucc) =
        flipSigns (fun i => s i.castSucc) (fun i => M i.castSucc) := rfl
    rw [hcast]
    by_cases hlastM : M (Fin.last d) = true
    · have hpre := hge (fun i => w i.castSucc) (fun i => s i.castSucc) (fun i => M i.castSucc)
        (fun i => hw i.castSucc) (fun i => hs i.castSucc)
      have hlast : w (Fin.last d) * s (Fin.last d) < w (Fin.last d) * flipSigns s M (Fin.last d) := by
        unfold flipSigns
        rw [hlastM]; simp
        have hwi := hw (Fin.last d)
        have hsi := hs (Fin.last d)
        have hlt : s (Fin.last d) < -s (Fin.last d) := by omega
        exact Int.mul_lt_mul_of_pos_left hlt hwi
      omega
    · have hpre_ne : ∃ i : Fin d, M i.castSucc = true := by
        rcases hne with ⟨j, hj⟩
        by_cases hjeq : j.val < d
        · exact ⟨⟨j.val, hjeq⟩, hj⟩
        · have hjlast : j = Fin.last d := by
            apply Fin.ext; dsimp [Fin.last]; omega
          rw [hjlast] at hj
          exact absurd hj hlastM
      have hpre := ih (fun i => w i.castSucc) (fun i => s i.castSucc) (fun i => M i.castSucc)
        (fun i => hw i.castSucc) (fun i => hs i.castSucc) hpre_ne
      have hlast : w (Fin.last d) * s (Fin.last d) ≤ w (Fin.last d) * flipSigns s M (Fin.last d) := by
        unfold flipSigns
        cases hM : M (Fin.last d)
        · simp
        · exact absurd hM hlastM
      omega
