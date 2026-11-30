-- Prove2me | solution 1 for GroundTheory.ProfCoh.toSIdele_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:04:18.331618+00:00
-- url     : https://prove2.me/submissions/85734f81-370d-44f8-bc70-da3cb5d36cdc

import Mathlib
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_f4.hex_24.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Infinite
import Definitions.hex_af.hex_40.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Integral
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
import Theorems.hex_28.hex_58.Thm_GroundTheory_ProfCoh_mem_sIdelesSubmodule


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
omit [NumberField K]
namespace GroundTheory.ProfCoh
theorem _root_.solution : Function.Bijective (toSIdele (L := L) S) :=
  ⟨fun a b h => Subtype.ext (by
      have := congrArg (fun x : sIdeles (placesAbove L (S : Set (HeightOneSpectrum (𝓞 K)))) =>
        Additive.ofMul (x : IdeleGroup L)) h
      exact this),
    fun x => ⟨⟨Additive.ofMul (x : IdeleGroup L), mem_sIdelesSubmodule.2 x.2⟩, rfl⟩⟩
end GroundTheory.ProfCoh
