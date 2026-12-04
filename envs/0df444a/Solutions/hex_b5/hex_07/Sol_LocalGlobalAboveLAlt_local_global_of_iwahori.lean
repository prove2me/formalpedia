-- Prove2me | solution 1 for LocalGlobalAboveLAlt.local_global_of_iwahori
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:16:40.243934+00:00
-- url     : https://prove2.me/submissions/c86a5adc-c5e1-47fd-b12d-b7ff935d4c39

import Mathlib
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open LocalGlobalAboveLAlt
namespace LocalGlobalAboveLAlt
theorem _root_.solution (h1 : RelOfMain) (h2 : IwahoriBaseChange) : LocalGlobalSubnormal :=
  fun E Ω _ _ _ _ _ _ l _ ι a ha π hc hr r wt HT hG P AI hT w hw A hA O _ _ _ Bw hj σ hσ rc hrc =>
    h1 E Ω A w hA _ _ (h2 E Ω l ι a ha π hc hr r wt HT hG P AI hT w hw A hA O Bw hj σ hσ rc hrc)
end LocalGlobalAboveLAlt
