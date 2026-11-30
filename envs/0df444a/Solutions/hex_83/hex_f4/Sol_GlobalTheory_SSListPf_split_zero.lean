-- Prove2me | solution 1 for GlobalTheory.SSListPf.split_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:54:10.819967+00:00
-- url     : https://prove2.me/submissions/a778cdc7-be06-441e-9457-0ffb01b9da89

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleConstituentsCharpolyProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSListPf
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial GlobalTheory.StringRepresentationDecomposition
open scoped Matrix
variable {Γ : Type} [Group Γ] {K : Type} [Field K]
namespace GlobalTheory.SSListPf
theorem _root_.solution {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Γ →* Module.End K V) (hV : Module.finrank K V = 0) : Split ρ := by
  refine ⟨[], fun p hp => absurd hp List.not_mem_nil, fun g => ?_⟩
  rw [List.map_nil, List.prod_nil]
  exact Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
    (by rw [LinearMap.charpoly_natDegree, hV])
end GlobalTheory.SSListPf
