-- Prove2me | solution 1 for CongruencyTU.lemma_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-12-13T08:35:11.385899+00:00
-- url     : https://prove2.me/submissions/72568eae-bbde-462c-b544-f8b2b50f1206
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_c0.hex_a5.Def_CongruencyTU_Appendable

import Theorems.hex_02.hex_bc.Thm_CongruencyTU_lemma_7_reference
import Theorems.hex_bf.hex_38.Thm_CongruencyTU_lemma_7_ram

open Matrix CongruencyTU

theorem solution :
    ∃ (P : Program) (p q : Polynomial ℕ), ∀ {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ)
      (b : Fin k → ℤ) (x₀ y : Fin n → ℤ), T.IsTotallyUnimodular → T *ᵥ x₀ ≤ b → T *ᵥ y ≤ b →
      DetRunOK P ([(k : ℤ), (n : ℤ)] ++ encMat T ++ encVec b ++ encVec x₀ ++ encVec y) p q ∧
      ∃ (ys : Fin n → Fin n → ℤ) (lam : Fin n → ℕ),
        detOut P ([(k : ℤ), (n : ℤ)] ++ encMat T ++ encVec b ++ encVec x₀ ++ encVec y) p =
          (List.ofFn fun i => encVec (ys i)).flatten ++ List.ofFn (fun i => (lam i : ℤ)) ∧
        y - x₀ = ∑ i, (lam i : ℤ) • ys i ∧
        (∀ i, IsElementary T (ys i)) ∧
        ∀ μ : Fin n → ℕ, (∀ i, μ i ≤ lam i) → T *ᵥ (x₀ + ∑ i, (μ i : ℤ) • ys i) ≤ b :=
  Exists.elim lemma_7_ram fun P hp =>
    Exists.elim hp fun p hq =>
      Exists.elim hq fun q run =>
        ⟨P, p, q, fun T b x₀ y hT h₀ hy =>
          let ref := lemma_7_reference T b x₀ y hT h₀ hy
          let hr := run T b x₀ y hT h₀ hy ref.1
          ⟨hr.1, Exists.elim ref.2 fun ys hys =>
            Exists.elim hys fun lam h =>
              ⟨ys, lam, hr.2.trans h.1, h.2⟩⟩⟩
