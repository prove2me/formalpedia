-- Prove2me | solution 1 for KellyKolmogorov.detailedBalance_kolmogorovCycle
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T05:02:38.182136+00:00
-- url     : https://prove2.me/submissions/67b75d7d-7758-4297-895e-8feef907d8e9

import Mathlib
import Definitions.hex_b4.hex_a8.Def_KellyKolmogorov_DetailedBalance
import Definitions.hex_9e.hex_fc.Def_KellyKolmogorov_KolmogorovCycle

open scoped NNReal
open KellyKolmogorov

theorem solution {𝒮 : Type*} (w : 𝒮 → 𝒮 → ℝ≥0) (π : 𝒮 → ℝ)
    (hπ : ∀ j, 0 < π j) (h : DetailedBalance π w) : KolmogorovCycle w := by
  intro n j
  let r := finRotate (n + 1)
  have hrotate : (∏ i, π (j (r i))) = ∏ i, π (j i) :=
    Fintype.prod_equiv r _ _ (fun _ => rfl)
  have hprod : (∏ i, π (j i) * (w (j i) (j (r i)) : ℝ)) =
      ∏ i, π (j (r i)) * (w (j (r i)) (j i) : ℝ) :=
    Finset.prod_congr rfl (fun i _ => h (j i) (j (r i)))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hrotate] at hprod
  have hmass : (∏ i, π (j i)) ≠ 0 :=
    (Finset.prod_pos (fun i _ => hπ (j i))).ne'
  have hw := mul_left_cancel₀ hmass hprod
  exact_mod_cast hw
