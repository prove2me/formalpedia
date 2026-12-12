-- Prove2me | solution 3 for DrgBannaiItoQuantumRicci.nonneg_prod4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:06:13.935198+00:00
-- url     : https://prove2.me/submissions/77825e73-3bc2-42c0-bca5-d1aa53dd8b9d

import Theorems.hex_bf.hex_1d.Thm_DrgBannaiItoQuantumRicci_nonneg_prod3

open DrgBannaiItoQuantumRicci

theorem solution {a b c d : Int} (ha : a ≥ 0) (hb : b ≥ 0) (hc : c ≥ 0) (hd : d ≥ 0) :
    a * b * c * d ≥ 0 :=
  Int.mul_nonneg (nonneg_prod3 ha hb hc) hd
