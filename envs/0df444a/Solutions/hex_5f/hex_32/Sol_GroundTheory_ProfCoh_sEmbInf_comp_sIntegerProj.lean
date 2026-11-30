-- Prove2me | solution 1 for GroundTheory.ProfCoh.sEmbInf_comp_sIntegerProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:27:48.351717+00:00
-- url     : https://prove2.me/submissions/b840f3cf-7caf-4188-b56f-ae74198e8977

import Mathlib
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_f4.hex_24.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Infinite
import Definitions.hex_af.hex_40.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Integral
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
import Theorems.hex_32.hex_cd.Thm_GroundTheory_ProfCoh_sEmbInf_comp_subtype
import Theorems.hex_0f.hex_97.Thm_GroundTheory_ProfCoh_sIntegerProj_comp_integerInclRep
import Theorems.hex_22.hex_7f.Thm_GroundTheory_ProfCoh_eq_zero_of_comp_integerInclRep
import Theorems.hex_76.hex_ca.Thm_GroundTheory_ProfCoh_infiniteEmbedAboveRep_comp_finiteProjAboveRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
universe u
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))
namespace GroundTheory.ProfCoh
theorem _root_.solution (v : InfinitePlace K)
    (v' : ↥(S : Set (HeightOneSpectrum (𝓞 K)))ᶜ) : sEmbInf (L := L) S v ≫ sIntegerProj S v' = 0 := by
  refine eq_zero_of_comp_integerInclRep _ ?_
  rw [Category.assoc, sIntegerProj_comp_integerInclRep, ← Category.assoc, sEmbInf_comp_subtype]
  exact infiniteEmbedAboveRep_comp_finiteProjAboveRep v v'.1
end GroundTheory.ProfCoh
