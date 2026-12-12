-- Prove2me | solution 1 for QuantumMetrologyGeometry.gill_massar_cauchy_schwarz_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:28:21.269675+00:00
-- url     : https://prove2.me/submissions/1317b9df-9f87-474a-8bc2-3a8e906c8e1a

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
import Theorems.hex_e1.hex_d3.Thm_QuantumMetrologyGeometry_prod_cross_step

open QuantumMetrologyGeometry

theorem solution (c : Int) (hc : 0 ≤ c) :
    ∀ l : List (Int × Int), allPairsProdGe c l →
      (Int.ofNat l.length * c) * (Int.ofNat l.length * c) ≤ sumFst l * sumSnd l
  | [], _ => by simp [sumFst, sumSnd]
  | (a, b) :: rest, ⟨ha, hb, hab, hrest⟩ => by
      simp only [List.length_cons, sumFst, sumSnd]
      have ih := solution c hc rest hrest
      have hcross := prod_cross_step a b c ha hb hc hab rest hrest
      have hlen : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := rfl
      rw [hlen]
      have hL :
          ((Int.ofNat rest.length + 1) * c) * ((Int.ofNat rest.length + 1) * c) =
          (Int.ofNat rest.length * c) * (Int.ofNat rest.length * c) +
          2 * Int.ofNat rest.length * (c * c) + c * c := by grind
      have hR :
          (a + sumFst rest) * (b + sumSnd rest) =
          sumFst rest * sumSnd rest + (a * sumSnd rest + b * sumFst rest) + a * b := by grind
      omega
