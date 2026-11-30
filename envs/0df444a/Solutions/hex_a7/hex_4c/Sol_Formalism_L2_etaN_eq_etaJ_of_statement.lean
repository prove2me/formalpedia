-- Prove2me | solution 1 for Formalism.L2.etaN_eq_etaJ_of_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:34:57.948854+00:00
-- url     : https://prove2.me/submissions/53625dc6-9bf8-4d43-9103-85acd3e2300c

import Definitions.hex_a0.hex_12.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverFP
import Definitions.hex_3c.hex_ef.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_HeckeStdStatement
import Definitions.hex_7a.hex_98.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdL
import Theorems.hex_d6.hex_ce.Thm_Formalism_L2_heckeStdPlain_of_statement
import Theorems.hex_56.hex_03.Thm_Formalism_L2_etaN_eq_etaJ_of_plain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.BasicNotions
open Formalism Formalism.L2
namespace Formalism.L2
theorem _root_.solution {D : D7} {M : MtFam D} (T : NormalizedLocalCompatibility D M)
    (h : ReciprocityTheory.ChartRestriction.L3H.HeckeStdStatement) (HT : HeckeTied D M) (hex : SplitEx D) {j : ℕ}
    {w : D.what₂.places.Pl} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hw : D.what₂.muAt w ≠ D.what₂.mu0) :
    etaN T j w = D.what₂.etaJ j w :=
  etaN_eq_etaJ_of_plain T (heckeStdPlain_of_statement h) HT hex h1 h2 hw
end Formalism.L2
