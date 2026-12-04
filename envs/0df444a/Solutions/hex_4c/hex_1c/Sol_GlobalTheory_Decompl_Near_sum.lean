-- Prove2me | solution 1 for GlobalTheory.Decompl.Near.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:35:39.429182+00:00
-- url     : https://prove2.me/submissions/1b4648d0-b02c-4d36-93c7-167a30c6105f

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_00.hex_16.Thm_GlobalTheory_Decompl_Near_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {A R : Type} [CommRing A] [CommRing R] (ι : A →+* R) (p : ℕ) (t : R)
variable {ι p t}
namespace GlobalTheory.Decompl
namespace Near
theorem _root_.solution {I : Type} {m : ℕ} (s : Finset I) {f : I → R} (h : ∀ i ∈ s, Near ι p t m (f i)) :
    Near ι p t m (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => Near.add) (Near.zero m) h
end Near
end GlobalTheory.Decompl
