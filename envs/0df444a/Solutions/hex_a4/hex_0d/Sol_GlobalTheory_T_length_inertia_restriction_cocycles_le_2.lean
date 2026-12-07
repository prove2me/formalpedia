-- Prove2me | solution 2 for GlobalTheory.T.length_inertia_restriction_cocycles_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:13:18.20523+00:00
-- url     : https://prove2.me/submissions/26fd13e9-49a2-4d50-a18d-072b07894b73

import Mathlib
import Definitions.hex_b2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthInertiaRestrictionCocyclesLe
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthInertiaRestrictionCocyclesLeStatement
import Theorems.hex_54.hex_05.Thm_GlobalTheory_Cut_Coc_main
import Theorems.hex_e5.hex_24.Thm_GlobalTheory_Cut_Quad_main
import Theorems.hex_8d.hex_1b.Thm_GlobalTheory_CycUnram_main
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_93.hex_a2.Thm_GlobalTheory_WildAdditive_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (Xs : Set (D.nd.X i)) (S : IdempotentChoiceData D.nd i), GoodR D.nd i r → GoodCongruenceObjects D.nd r ρ π S → π ∈ Xs → ∀ v, v ∈ D.nd.S i ∨ v ∈ D.nd.Q i → QuadAt i r Xs v → ∀ c : Fin D.R.t, Module.length (D.nd.O i) ↥(resIne i (cocChi i r S Xs c) v) ≤ lenQ i (D.nd.zeta i v - 1) := by
  first | exact @GlobalTheory.Cut.Quad.main | exact GlobalTheory.Cut.Quad.main | (intros; apply GlobalTheory.Cut.Quad.main <;> assumption)
end _root_.GlobalTheory.T
