-- Prove2me | solution 1 for RGraphMycielskianSNFCore.mycielskian_bip_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:54:56.379437+00:00
-- url     : https://prove2.me/submissions/c6f5c6b9-3e89-4923-8148-14be3c0c2faa

theorem solution (p q r : Nat) (hpq : 2 <= p + q) :
    2 * r + 1 + r * (p + q - 2) = r * (p + q) + 1 := by
  have h1 : 2 * r + r * (p + q - 2) = r * (p + q) := by
    calc
      2 * r + r * (p + q - 2) = r * 2 + r * (p + q - 2) := by rw [Nat.mul_comm 2 r]
      _ = r * (2 + (p + q - 2)) := by rw [← Nat.mul_add]
      _ = r * (p + q) := by
          have : 2 + (p + q - 2) = p + q := by omega
          rw [this]
  omega
