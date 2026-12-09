-- Prove2me | solution 1 for SignedHermitianBN.cert_odd_antihole_and_cubic_trace_constants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:36:15.404847+00:00
-- url     : https://prove2.me/submissions/1197d749-8d41-4085-ac27-e83979634d28

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5

theorem solution :
    ((4 : Int) * 1 + 1) % 5 = 0 ∧
    ((4 : Int) * 5 + 1) % 7 = 0 ∧
    ((4 : Int) * 2 + 1) % 9 = 0 ∧
    ((4 : Int) * 8 + 1) % 11 = 0 ∧
    ((4 : Int) * 3 + 1) % 13 = 0 ∧
    (2236067 * 2236067 : Int) < 5 * 1000000 * 1000000 ∧
    (5 * 1000000 * 1000000 : Int) < 2236068 * 2236068 ∧
    (125992 * 125992 * 125992 : Int) < 2 * 100000 * 100000 * 100000 ∧
    (2 * 100000 * 100000 * 100000 : Int) < 125993 * 125993 * 125993 ∧
    (200000 * 125993 : Int) < 111503 * (125992 + 100000) := by
  decide
