-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JT.baerFrac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:13:26.685861+00:00
-- url     : https://prove2.me/submissions/011e590e-763a-4061-92be-d86bcd0a203a

import Definitions.hex_a1.hex_76.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_StatPropLocContBK
import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_6d.hex_dd.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_PropLocContBK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open Formalism.NG (KO annih)
open ReciprocityTheory.Gal
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.RepresentationBoundsCohomology.LOC
namespace Formalism.RepresentationBoundsCohomology.JT
theorem _root_.solution (O : Type u) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] :
    Module.Baer O (FractionRing O) := fun I g => by
  rcases IsPrincipalIdealRing.principal I with ⟨m, rfl⟩
  obtain rfl | h0 := eq_or_ne m 0
  · refine ⟨0, fun n hn => ?_⟩
    rw [Submodule.span_zero_singleton] at hn
    subst hn
    exact (map_zero g).symm
  have hm : algebraMap O (FractionRing O) m ≠ 0 := by
    simpa using h0
  let gm := g ⟨m, Submodule.subset_span (Set.mem_singleton _)⟩
  refine ⟨LinearMap.toSpanSingleton O (FractionRing O) (gm / algebraMap O (FractionRing O) m),
    fun n hn => ?_⟩
  rcases Submodule.mem_span_singleton.mp hn with ⟨n, rfl⟩
  have h1 : g ⟨n • m, hn⟩ = n • gm := by
    rw [← map_smul g, SetLike.mk_smul_mk]
  rw [h1, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_smul, Algebra.smul_def m,
    mul_div_cancel₀ _ hm]
end Formalism.RepresentationBoundsCohomology.JT
