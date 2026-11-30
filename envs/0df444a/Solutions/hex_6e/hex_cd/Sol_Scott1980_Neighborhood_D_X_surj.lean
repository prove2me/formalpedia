-- Prove2me | solution 1 for Scott1980.Neighborhood.D_X_surj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:45:47.78641+00:00
-- url     : https://prove2.me/submissions/7dc389ef-13b4-4d46-abd5-8666ba74887d

import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
import Definitions.hex_e2.hex_71.Def_Scott1980_Neighborhood_Theorem88j
import Theorems.hex_3e.hex_92.Thm_Scott1980_Neighborhood_D_X_of_diagFixed

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}
namespace Scott1980.Neighborhood
theorem _root_.solution {a : ApproximableMap V V}
    (hqChar : ∀ n, DiagFixed P a n ↔ ∃ i, qChar (Nat.pair i n) = 1)
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m)
    {Y : Set α} (hY : (fixedNbhd a).mem Y) : ∃ c, D_X P qChar cons c = Y := by
  obtain ⟨hYV, hYa⟩ := hY
  obtain ⟨n₀, hn₀⟩ := P.surj hYV
  have hdiag : DiagFixed P a n₀ := by unfold DiagFixed; rw [hn₀]; exact hYa
  obtain ⟨c, hc⟩ := D_X_of_diagFixed hqChar hcons hdiag
  exact ⟨c, by rw [hc, hn₀]⟩
end Scott1980.Neighborhood
