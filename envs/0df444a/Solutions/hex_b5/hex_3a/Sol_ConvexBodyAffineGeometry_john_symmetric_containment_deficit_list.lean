-- Prove2me | solution 1 for ConvexBodyAffineGeometry.john_symmetric_containment_deficit_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:44:12.886973+00:00
-- url     : https://prove2.me/submissions/81426ada-8fc3-4179-bb19-ab62f0e50bd5

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution
    (S : Int) (pts : List (Int × Int))
    (hpts : ∀ p ∈ pts, 0 ≤ p.1 ∧ -S ≤ p.2 ∧ p.2 ≤ S) :
    S ^ 2 * wsum pts (fun _ => 1) - wsum pts (fun p => p.2 ^ 2)
      = wsum pts (fun p => S ^ 2 - p.2 ^ 2) ∧
    0 ≤ wsum pts (fun p => S ^ 2 - p.2 ^ 2) := by
  induction pts with
  | nil => simp [wsum]
  | cons hd tl ih =>
    simp only [wsum]
    have hhd := hpts hd (List.mem_cons_self ..)
    have htl := ih (fun p hp => hpts p (List.mem_cons_of_mem hd hp))
    have hdiff_nonneg : 0 ≤ S ^ 2 - hd.2 ^ 2 := by
      have hid : S ^ 2 - hd.2 ^ 2 = (S - hd.2) * (S + hd.2) := by grind
      rw [hid]; exact Int.mul_nonneg (by omega) (by omega)
    have hterm : 0 ≤ hd.1 * (S ^ 2 - hd.2 ^ 2) := Int.mul_nonneg hhd.1 hdiff_nonneg
    have h1 : S ^ 2 * (hd.1 * 1 + wsum tl (fun _ => 1))
                = hd.1 * S ^ 2 + S ^ 2 * wsum tl (fun _ => 1) := by grind
    have h2 : hd.1 * (S ^ 2 - hd.2 ^ 2) = hd.1 * S ^ 2 - hd.1 * hd.2 ^ 2 := by grind
    exact ⟨by omega, by omega⟩
