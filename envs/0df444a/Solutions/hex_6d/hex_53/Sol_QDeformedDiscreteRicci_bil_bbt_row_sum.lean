-- Prove2me | solution 1 for QDeformedDiscreteRicci.bil_bbt_row_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:08:50.887853+00:00
-- url     : https://prove2.me/submissions/aee12476-3383-4806-9cfb-fbfee8442a9d

theorem solution (q D E : Int) :
    (D - q) * (E - q)
      + (q - 1) * (E - q) * (D - q)
      + (q - 1) * (D - q) * (E - q)
      + (D - q) * (E - q) * (q * q - q + 1)
    = (D - q) * (E - q) * (q * (q + 1)) := by
  have hL :
      (D - q) * (E - q)
        + (q - 1) * (E - q) * (D - q)
        + (q - 1) * (D - q) * (E - q)
        + (D - q) * (E - q) * (q * q - q + 1)
      = (D - q) * (E - q) * (1 + (q - 1) + (q - 1) + (q * q - q + 1)) := by
    have c1 : (q - 1) * (E - q) * (D - q) = (D - q) * (E - q) * (q - 1) := by
      calc
        (q - 1) * (E - q) * (D - q) = ((q - 1) * ((E - q) * (D - q))) := Int.mul_assoc _ _ _
        _ = ((E - q) * (D - q)) * (q - 1) := Int.mul_comm _ _
        _ = (D - q) * (E - q) * (q - 1) := by rw [Int.mul_comm (E - q) (D - q)]
    have c2 : (q - 1) * (D - q) * (E - q) = (D - q) * (E - q) * (q - 1) := by
      calc
        (q - 1) * (D - q) * (E - q) = (q - 1) * ((D - q) * (E - q)) := Int.mul_assoc _ _ _
        _ = (D - q) * (E - q) * (q - 1) := Int.mul_comm _ _
    rw [c1, c2]
    have h0 : (D - q) * (E - q) = (D - q) * (E - q) * 1 := (Int.mul_one _).symm
    calc
      (D - q) * (E - q)
        + (D - q) * (E - q) * (q - 1)
        + (D - q) * (E - q) * (q - 1)
        + (D - q) * (E - q) * (q * q - q + 1)
        = (D - q) * (E - q) * 1
          + (D - q) * (E - q) * (q - 1)
          + (D - q) * (E - q) * (q - 1)
          + (D - q) * (E - q) * (q * q - q + 1) := by rw [← h0]
      _ = (D - q) * (E - q) * (1 + (q - 1))
          + (D - q) * (E - q) * (q - 1)
          + (D - q) * (E - q) * (q * q - q + 1) := by rw [← Int.mul_add]
      _ = (D - q) * (E - q) * (1 + (q - 1) + (q - 1))
          + (D - q) * (E - q) * (q * q - q + 1) := by rw [← Int.mul_add]
      _ = (D - q) * (E - q) * (1 + (q - 1) + (q - 1) + (q * q - q + 1)) := by rw [← Int.mul_add]
  rw [hL]
  congr 1
  have hq : 1 + (q - 1) + (q - 1) + (q * q - q + 1) = q * q + q := by omega
  rw [hq, Int.mul_add, Int.mul_one]
