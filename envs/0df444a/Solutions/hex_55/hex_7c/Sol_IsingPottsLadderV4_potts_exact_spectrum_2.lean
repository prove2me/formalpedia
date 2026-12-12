-- Prove2me | solution 2 for IsingPottsLadderV4.potts_exact_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:46:39.972549+00:00
-- url     : https://prove2.me/submissions/6a64da90-57e0-42f4-9ee7-a499ec1c139a

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (q : Nat) (a b : Int) :
    (∀ i, i < q → pottsApply q a b (fun _ => 1) i = a + ((q : Int) - 1) * b) ∧
    (∀ v : Nat → Int, sumFin v q = 0 → ∀ i, i < q → pottsApply q a b v i = (a - b) * v i) := by
  have hdecomp : ∀ (v : Nat → Int) (i : Nat), i < q →
      pottsApply q a b v i = (a - b) * v i + b * sumFin v q := by
    intro v i hi
    unfold pottsApply
    have haux : ∀ m, m ≤ q →
        sumFin (fun j => pottsMat a b i j * v j) m =
        (if i < m then (a - b) * v i else 0) + b * sumFin v m := by
      intro m hm
      induction m with
      | zero => simp [sumFin]
      | succ m ih =>
        rw [sumFin, ih (by omega), sumFin]
        dsimp only [pottsMat]
        by_cases him : i = m
        · subst him
          have h1 : ¬ (i < i) := by omega
          have h2 : i < i + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
          grind
        · by_cases hlt : i < m
          · have hlt' : i < m + 1 := by omega
            simp only [him, hlt, hlt', ↓reduceIte]
            grind
          · have hlt' : ¬ (i < m + 1) := by omega
            simp only [him, hlt, hlt', ↓reduceIte]
            grind
    rw [haux q (Nat.le_refl q)]
    simp only [hi, ↓reduceIte]
  constructor
  · intro i hi
    rw [hdecomp (fun _ => 1) i hi]
    have hsum1 : sumFin (fun _ => (1 : Int)) q = (q : Int) := by
      clear hi hdecomp
      induction q with
      | zero => simp [sumFin]
      | succ m ih => simp only [sumFin, ih]; omega
    rw [hsum1]; grind
  · intro v hv i hi
    rw [hdecomp v i hi, hv]; grind
