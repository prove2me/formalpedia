-- Prove2me | solution 1 for QuantumThermomajorization.renyi_alpha2_thermal_ceiling_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:30:30.986661+00:00
-- url     : https://prove2.me/submissions/14d3584d-7418-4d57-92b0-3765765cf97a

import Theorems.hex_58.hex_cf.Thm_QuantumThermomajorization_mul_pos_int

open QuantumThermomajorization

theorem solution (Pnum Pden Fp Fq Fc : Int)
    (hFc : 0 < Fc) (hPden : 0 < Pden)
    (hbound : (Pnum * Pnum) * (Fq * Fc) ≤ (Pden * Pden) * (Fp * Fc)) :
    (Pnum * Pnum) * Fq ≤ (Pden * Pden) * Fp ∧
    (0 < Fq → Fp < Fq → Pnum * Pnum < Pden * Pden) := by
  have hcancel : (Pnum * Pnum) * Fq ≤ (Pden * Pden) * Fp := by
    by_cases hle : (Pnum * Pnum) * Fq ≤ (Pden * Pden) * Fp
    · exact hle
    · have hpos : 0 < Fc * ((Pnum * Pnum) * Fq - (Pden * Pden) * Fp) := mul_pos_int hFc (by omega)
      have hrew : (Pnum * Pnum) * (Fq * Fc) - (Pden * Pden) * (Fp * Fc)
          = Fc * ((Pnum * Pnum) * Fq - (Pden * Pden) * Fp) := by grind
      omega
  refine ⟨hcancel, ?_⟩
  intro hFq hlt
  have hPd2 : 0 < Pden * Pden := mul_pos_int hPden hPden
  by_cases hsub : Pnum * Pnum < Pden * Pden
  · exact hsub
  · have h1 : (Pden * Pden) * Fq ≤ (Pnum * Pnum) * Fq := by
      have : 0 ≤ (Pnum * Pnum - Pden * Pden) * Fq := Int.mul_nonneg (by omega) (by omega)
      have hrew : (Pnum * Pnum) * Fq - (Pden * Pden) * Fq = (Pnum * Pnum - Pden * Pden) * Fq := by grind
      omega
    have h2 : (Pden * Pden) * Fp < (Pden * Pden) * Fq := by
      have : 0 < (Pden * Pden) * (Fq - Fp) := mul_pos_int hPd2 (by omega)
      have hrew : (Pden * Pden) * Fq - (Pden * Pden) * Fp = (Pden * Pden) * (Fq - Fp) := by grind
      omega
    omega
