-- Prove2me | solution 2 for Formalism.MainNotions.V.Pf.V2.Calc.E2.koszul_homology_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:00:54.638659+00:00
-- url     : https://prove2.me/submissions/086dad70-1b09-4629-b3c1-47cdccfbc691

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9b.hex_14.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerIndependenceOfOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E2
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
theorem solution (F : GMod B R k) (s t : R) (d d' : Deg k) :
    H1 F s t d d' = ((gprod (F.shift d) (F.shift d')).sub (Z1 (M := F.M) s t)).quo
      (B1 (M := F.M) s t) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
