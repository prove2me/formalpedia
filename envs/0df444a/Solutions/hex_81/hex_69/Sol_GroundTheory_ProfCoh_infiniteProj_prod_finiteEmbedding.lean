-- Prove2me | solution 1 for GroundTheory.ProfCoh.infiniteProj_prod_finiteEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:52:10.952779+00:00
-- url     : https://prove2.me/submissions/7a9f93a5-2640-4b43-9f96-06a55ef9ef4a

import Mathlib
import Definitions.hex_9e.hex_c1.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSDefs
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_63.hex_53.Def_GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Global.SemiLocal Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
namespace GroundTheory.ProfCoh
theorem _root_.solution (T : Finset (HeightOneSpectrum (𝓞 K)))
    (b : ∀ u : HeightOneSpectrum (𝓞 K), (u.adicCompletion K)ˣ) (w : InfinitePlace K) :
    infiniteProj w (∏ u ∈ T, finiteEmbedding u (b u)) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun u _ ↦ infiniteProj_finiteEmbedding w u _
end GroundTheory.ProfCoh
