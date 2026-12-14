-- Prove2me | solution 1 for QuadExt.Main.lemma_8_6
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T09:35:52.137316+00:00
-- url     : https://prove2.me/submissions/1b455175-9f9b-4630-a801-11a377ded630

import Mathlib
import Definitions.hex_89.hex_d9.Def_QuadExt_Main_RankCombiner

open QuadExt QuadExt.Main

open Polynomial Classical in
theorem solution : ¬ (∀ {F : Type} [inst : Field F] (n k d : ℕ) (hk : 0 < k)
    (G : Fin n → Matrix (Fin k) (Fin k) F)
    (hG : ∀ y : Fin k → F, y ≠ 0 →
      d ≤ Module.finrank F (Submodule.span F (Set.range fun i => Matrix.mulVec (G i) y)))
    (w : Fin n → ℕ) (hw_inj : Function.Injective w) (hw_pos : ∀ i, 0 < w i)
    (hw_sidon : IsSidon (Finset.univ.image w))
    (p : ℕ) (b : Fin n → F[X])
    (hb : (n : ℤ) - p ≤ ((Finset.univ.filter fun i => (b i).eval 0 ≠ 0).card : ℤ)),
    ∃ r : ℕ, (Real.sqrt d ≤ r ∨ d ≤ 2 * p * r) ∧
      ∃ rows cols : Fin r → Fin k,
        ((∑ i, (b i * X ^ w i) • (G i).map C).submatrix rows cols).det ≠ 0) := by
  intro h
  have hG : ∀ y : Fin 1 → ℚ, y ≠ 0 →
      1 ≤ Module.finrank ℚ (Submodule.span ℚ
        (Set.range fun i : Fin 1 => Matrix.mulVec ((fun _ => 1 : Fin 1 → Matrix (Fin 1) (Fin 1) ℚ) i) y)) := by
    intro y hy
    have hset : (Set.range fun i : Fin 1 =>
        Matrix.mulVec ((fun _ => 1 : Fin 1 → Matrix (Fin 1) (Fin 1) ℚ) i) y) = {y} := by
      ext z; simp [eq_comm]
    rw [hset, finrank_span_singleton hy]
  have hinj : Function.Injective (fun _ : Fin 1 => (1 : ℕ)) := fun a b _ => Subsingleton.elim a b
  have hpos : ∀ i : Fin 1, 0 < (fun _ : Fin 1 => (1 : ℕ)) i := fun _ => one_pos
  have hsid : IsSidon (Finset.univ.image (fun _ : Fin 1 => (1 : ℕ))) := by
    simp [IsSidon]
  obtain ⟨r, hr, rows, cols, hdet⟩ := @h ℚ _ 1 1 1 one_pos (fun _ => 1) hG (fun _ => 1)
    hinj hpos hsid 1 (fun _ => 0) (by simp)
  rcases r with _ | r
  · norm_num at hr
  · apply hdet
    simp
