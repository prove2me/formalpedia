-- Prove2me | solution 1 for QuantumMetrologyGeometry.spectral_incompatibility_weighted_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:26:58.257013+00:00
-- url     : https://prove2.me/submissions/f214cd8e-55a6-4d31-a102-9f099fe1b060

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
import Theorems.hex_0e.hex_6f.Thm_QuantumMetrologyGeometry_intAbs_add_le
import Theorems.hex_87.hex_de.Thm_QuantumMetrologyGeometry_intAbs_mul_nonneg_left
import Theorems.hex_c9.hex_56.Thm_QuantumMetrologyGeometry_spectral_asymmetry_monotone_bound

open QuantumMetrologyGeometry

theorem solution
    (pmin pmax : Int) (hp0 : 0 ≤ pmin) :
    ∀ l : List (Int × Int × Int), allSpectralValid pmin pmax l →
      intAbs (sumWeightedDiff l) * (pmax + pmin) ≤ (pmax - pmin) * sumWeightedSum l
  | [], _ => by simp [sumWeightedDiff, sumWeightedSum, intAbs]
  | (w, pj, pk) :: rest, ⟨hw, h1, h2, h3, h4, hrest⟩ => by
      simp only [sumWeightedDiff, sumWeightedSum]
      have ih := solution pmin pmax hp0 rest hrest
      have hterm := spectral_asymmetry_monotone_bound pmin pmax pj pk hp0 h1 h2 h3 h4
      have hwterm :
          w * (intAbs (pj - pk) * (pmax + pmin)) ≤ w * ((pmax - pmin) * (pj + pk)) :=
        Int.mul_le_mul_of_nonneg_left hterm hw
      have htri : intAbs (w * (pj - pk) + sumWeightedDiff rest) ≤
          intAbs (w * (pj - pk)) + intAbs (sumWeightedDiff rest) :=
        intAbs_add_le (w * (pj - pk)) (sumWeightedDiff rest)
      have hmul_tri :
          intAbs (w * (pj - pk) + sumWeightedDiff rest) * (pmax + pmin) ≤
          (intAbs (w * (pj - pk)) + intAbs (sumWeightedDiff rest)) * (pmax + pmin) :=
        Int.mul_le_mul_of_nonneg_right htri (by omega)
      have habsw : intAbs (w * (pj - pk)) = w * intAbs (pj - pk) :=
        intAbs_mul_nonneg_left hw
      rw [habsw] at hmul_tri
      grind
