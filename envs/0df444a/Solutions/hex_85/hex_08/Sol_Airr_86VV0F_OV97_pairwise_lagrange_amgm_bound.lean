-- Prove2me | solution 1 for Airr_86VV0F.OV97.pairwise_lagrange_amgm_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:38:34.498296+00:00
-- url     : https://prove2.me/submissions/226cae34-5544-46ef-9fd4-133ac87ca18d

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F
import Theorems.hex_3b.hex_bf.Thm_Airr_86VV0F_OV97_le_of_sq_le_sq
import Theorems.hex_02.hex_b9.Thm_Airr_86VV0F_OV97_pairwise_lagrange_sos_identity
import Theorems.hex_1d.hex_b1.Thm_Airr_86VV0F_OV97_sq_nonneg

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (M S S' T T' a b r : Int)
    (hM : 0 ≤ M) (hS0 : 0 ≤ S) (hS'0 : 0 ≤ S') (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hr0 : 0 ≤ r)
    (hS : S + S' = M) (hT : T + T' = M) (ha : a + r = S * T) (hb : b + r = S' * T') :
    4 * a * b ≤ M * (S' * a + S * b) := by
  have h1 : 0 ≤ 4 * a * b := Int.mul_nonneg (Int.mul_nonneg (by decide) ha0) hb0
  have h2 : 0 ≤ M * (S' * a + S * b) :=
    Int.mul_nonneg hM (Int.add_nonneg (Int.mul_nonneg hS'0 ha0) (Int.mul_nonneg hS0 hb0))
  have hid := pairwise_lagrange_sos_identity M S S' T T' a b r hS hT ha hb
  have hs1 : 0 ≤ (M * (S' * a - S * b)) * (M * (S' * a - S * b)) := sq_nonneg _
  have hs2 : 0 ≤ S * S' * ((T' - T) * (T' - T)) :=
    Int.mul_nonneg (Int.mul_nonneg hS0 hS'0) (sq_nonneg _)
  have hs3 : 0 ≤ 4 * r * (a + b + r) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hr0) (by omega)
  have hs4 : 0 ≤ 4 * a * b * (S * S' * ((T' - T) * (T' - T)) + 4 * r * (a + b + r)) :=
    Int.mul_nonneg h1 (Int.add_nonneg hs2 hs3)
  have hsq : (4 * a * b) * (4 * a * b) ≤ (M * (S' * a + S * b)) * (M * (S' * a + S * b)) := by omega
  exact le_of_sq_le_sq h1 h2 hsq
