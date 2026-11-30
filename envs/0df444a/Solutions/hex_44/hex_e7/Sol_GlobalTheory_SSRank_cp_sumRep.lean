-- Prove2me | solution 1 for GlobalTheory.SSRank.cp_sumRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:00:46.309177+00:00
-- url     : https://prove2.me/submissions/6bb131a9-1b35-4f74-9465-05d69077e197

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Theorems.hex_8e.hex_a2.Thm_GlobalTheory_SSRank_cpL_cons
import Theorems.hex_c6.hex_45.Thm_GlobalTheory_SSRank_charpoly_fin_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
variable {K : Type} [Field K] {Γ : Type} [Group Γ]
namespace GlobalTheory.SSRank
theorem _root_.solution : ∀ (L : List (Σ m : ℕ, Γ →* GL (Fin m) K)) (g : Γ),
    ((sumRep L).ρ g).charpoly = cpL L g
  | [], g => charpoly_fin_zero _
  | p :: L, g => by
    rw [cpL_cons, ← solution L g]
    show (((glRep p.2) g).prodMap ((sumRep L).ρ g)).charpoly = _
    rw [LinearMap.charpoly_prodMap]
    congr 1
    exact Matrix.charpoly_toLin' _
end GlobalTheory.SSRank
