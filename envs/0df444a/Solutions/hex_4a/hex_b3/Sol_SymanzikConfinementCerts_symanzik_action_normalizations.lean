-- Prove2me | solution 1 for SymanzikConfinementCerts.symanzik_action_normalizations
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:23:40.18446+00:00
-- url     : https://prove2.me/submissions/811aa58e-8e53-4cf2-8816-094d29e7c427

import Definitions.hex_f8.hex_b4.Def_SymanzikConfinementCerts_8SYSQ0

open SymanzikConfinementCerts

theorem solution :
    -- Luscher-Weisz: 5/3 - 8/12 = 1
    (5 * 12 - 8 * 1 * 3 == 3 * 12) &&
    -- Iwasaki: 456/125 - 8 * 331/1000 = 1
    (456 * 1000 - 8 * 331 * 125 == 125 * 1000) &&
    -- DBW2: 7668/625 - 8 * 7043/5000 = 1
    (7668 * 5000 - 8 * 7043 * 625 == 625 * 5000) = true := rfl
