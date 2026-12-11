-- Prove2me | solution 1 for VariationalFreeEnergyCerts.all_21_variational_certs_valid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:38:41.864062+00:00
-- url     : https://prove2.me/submissions/2af3c59f-bc58-4742-aace-3fef5f6678fb

import Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z

open VariationalFreeEnergyCerts

theorem solution :
    allCerts.length = 21 ∧ allCerts.all certValid = true := by
  decide
