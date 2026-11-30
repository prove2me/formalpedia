-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.famOK_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:44:44.369832+00:00
-- url     : https://prove2.me/submissions/c65c0263-7d6c-42dd-b115-2e9cc371d1d1

import Definitions.hex_33.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FTDefs
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {C0 CE1 CE2 Cm : ℝ} {X : Loc}
    [NeZero X.m] {β : GlobalTheory X} {u : Vecs O C0 CE1 CE2 X} (hβ : KeptAll C0 CE1 CE2 X β) (hu : FamOK O C0 CE1 CE2 Cm X β u)
    (j : Fin (numSeg X.TT)) :
    u j (β j) ∈ blockLat O X.p X.m (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) (X.m0 Cm) (β j) := by
  have h := (Submodule.mem_pi.1 (hu j).1) (β j) (Set.mem_univ _)
  rwa [if_pos (hβ j)] at h
end Formalism.MainNotions.ColumnSystems.Pf
