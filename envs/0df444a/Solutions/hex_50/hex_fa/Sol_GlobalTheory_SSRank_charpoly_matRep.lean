-- Prove2me | solution 1 for GlobalTheory.SSRank.charpoly_matRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:46:19.695927+00:00
-- url     : https://prove2.me/submissions/c31b1150-3bd8-4496-bd07-f6a46b8a4de3

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Theorems.hex_83.hex_cc.Thm_GlobalTheory_SSRank_matRep_coe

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
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
namespace GlobalTheory.SSRank
theorem _root_.solution {n : ℕ} (b : Module.Basis (Fin n) K V) (ρ : Representation K Γ V) (g : Γ) :
    ((matRep b ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).charpoly = (ρ g).charpoly := by
  rw [matRep_coe, LinearMap.charpoly_toMatrix]
end GlobalTheory.SSRank
