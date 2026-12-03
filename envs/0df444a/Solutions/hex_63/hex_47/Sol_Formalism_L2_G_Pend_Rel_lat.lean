-- Prove2me | solution 1 for Formalism.L2.G.Pend.Rel_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:26.768076+00:00
-- url     : https://prove2.me/submissions/06d26a7c-d1d0-48e5-b370-1bc8e4ec6b66

import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Classical
open Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {P : Places p O Kf} (C : Level P) (v : Fin P.nV) (i : ℕ)
namespace Formalism.L2.G.Pend
theorem _root_.solution (L L1 : P.Tup) (h : Rel v i L L1) : P.IsLatTup L ↔ P.IsLatTup L1 := by
  constructor
  · intro hL u
    by_cases hu : u = v
    · subst hu
      exact h.1.2.1
    · rw [← h.2 u hu]
      exact hL u
  · intro hL u
    by_cases hu : u = v
    · subst hu
      exact h.1.1
    · rw [h.2 u hu]
      exact hL u
end Formalism.L2.G.Pend
