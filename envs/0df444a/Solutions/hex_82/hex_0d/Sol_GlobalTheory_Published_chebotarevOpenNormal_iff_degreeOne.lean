-- Prove2me | solution 1 for GlobalTheory.Published.chebotarevOpenNormal_iff_degreeOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:39:10.56326+00:00
-- url     : https://prove2.me/submissions/dbaf4d9e-3290-44ab-a7fd-a630393cdc1a

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_73.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevOpenNormalIffDegreeOne_e5bb70bc307b329d
import Theorems.hex_6c.hex_d6.Thm_GlobalTheory_Published_chebotarevDegreeOne_iff_cheb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution : ChebotarevOpenNormal ↔ ChebotarevDegreeOne :=
  chebotarevDegreeOne_iff_cheb.symm
end GlobalTheory.Published
