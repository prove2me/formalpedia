-- Prove2me | solution 1 for Noncomputability.sharing_construction
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:16:42.954393+00:00
-- url     : https://prove2.me/submissions/8201e162-bcb6-428c-8646-6c75e023ef87

import Definitions.hex_b4.hex_45.Def_NCSharing04
import Definitions.hex_e2.hex_6b.Def_NCModel



open Noncomputability

theorem solution : SharingConstruction :=
  Sharing.sharing_of_family Sharing.family_compiler
