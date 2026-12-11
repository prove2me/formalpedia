-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_6
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-11T05:24:16.062296+00:00
-- url     : https://prove2.me/submissions/184b996b-ad38-4e54-9583-2b5d67a51529

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_a0.hex_54.Thm_Kyprianou_Ch10_Draft_result_10_6_refuted

set_option autoImplicit false

/-- DISPROOF of the card `Kyprianou.Ch10.Draft.result_10_6`
(`46222adb-68d7-45e2-b844-5f657c3e3577`, TITLE "Corollary 10.6: Characterisation of
strictly subunit extinction probability by supercriticality").

The card's proposition is
`Kyprianou.Ch10.StageD1Certificates.certCorollary10_6`
(defined at `local/Definitions/Def_Kyprianou_Ch10_Core04.lean:435-440`), the faithful
formalisation of Corollary 10.6.  Its negation is already Proved on the platform as the
separate card `Kyprianou.Ch10.Draft.result_10_6_refuted`
(`a05461ab-ebc4-5ad5-871c-d0bff955c9e4`), published as the module
`Theorems.Thm_Kyprianou_Ch10_Draft_result_10_6_refuted`
(mirror: `local/Theorems/Thm_Kyprianou_Ch10_Draft_result_10_6_refuted.lean:41`, whose proof
body is `exact Kyprianou.Ch10.Round33.printed_corollary_10_6_is_false`, line 17 of the same
file).  The witness -- a supercritical mechanism with `psi T theta = theta^2/2 - theta`, the
CSBP model built from the Lamperti driver pair and the product killing bridge -- lives inside
that Proved module.

No new mathematics.  The imported module is NOT the target of this card, so the
"never import your own target theorem" rule is respected. -/
theorem solution : ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_6 := by
  exact Kyprianou.Ch10.Draft.result_10_6_refuted
