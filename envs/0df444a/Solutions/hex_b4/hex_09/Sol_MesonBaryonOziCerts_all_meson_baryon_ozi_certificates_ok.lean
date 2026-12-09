-- Prove2me | solution 1 for MesonBaryonOziCerts.all_meson_baryon_ozi_certificates_ok
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:34:20.646483+00:00
-- url     : https://prove2.me/submissions/77894a5d-32ea-4784-a5e3-de1ead7d0264

import Definitions.hex_3e.hex_d3.Def_MesonBaryonOziCerts_83795P
import Theorems.hex_b8.hex_37.Thm_MesonBaryonOziCerts_be4d_ozi_mixing_ok
import Theorems.hex_e4.hex_63.Thm_MesonBaryonOziCerts_exact_1d_correlators_ok
import Theorems.hex_5e.hex_a5.Thm_MesonBaryonOziCerts_hadron_mass_floors_ok
import Theorems.hex_db.hex_dc.Thm_MesonBaryonOziCerts_ozi_identities_ok

open MesonBaryonOziCerts

theorem solution :
    check_hadron_mass_floors = true ∧
    check_1d_correlators = true ∧
    check_4d_ozi_mixing = true ∧
    check_ozi_identities = true := by
  exact ⟨hadron_mass_floors_ok, exact_1d_correlators_ok, be4d_ozi_mixing_ok, ozi_identities_ok⟩
