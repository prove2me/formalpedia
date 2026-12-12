-- Prove2me | solution 1 for ConjectureCSharpExt.exact_order_degree_and_min_primes_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:29:49.162134+00:00
-- url     : https://prove2.me/submissions/1e0683df-114b-4fe2-98fb-208af83ddf0c

import Definitions.hex_28.hex_b3.Def_ConjectureCSharpExt_94DRKF

open ConjectureCSharpExt

theorem solution :
    ((G_riad == 24024018365307903996616487269711275) &&
     (G_min  == 11086309765822174351713554400) &&
     (D_riad == 15598479159081) &&
     (D_min  == 45576272196) &&
     (32 * G_riad == 37^5 * G_min) &&
     (4 * D_riad == 37^2 * D_min) &&
     (firstSixOrd5Primes == [2, 3, 7, 13, 17, 23])) = true := rfl
