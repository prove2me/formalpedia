-- Prove2me | solution 1 for GlobalTheory.Proof.LetterConjugation.finrank_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:07:09.466803+00:00
-- url     : https://prove2.me/submissions/bc5ab870-e828-456e-9ac0-ab6ba07e7051

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Theorems.hex_d2.hex_d6.Thm_P2M_Formalism_BasicNotions_Host_finrank_E__2a7c74e41420


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LetterConjugation
namespace GlobalTheory.Proof.LetterConjugation
theorem _root_.solution (D : D7) : Module.finrank ℚ D.host.E = 2 * D.R.f := D.host.finrank_E'
end GlobalTheory.Proof.LetterConjugation
