-- Prove2me | solution 1 for GlobalTheory.AdmLoc.SameSS.piRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:22:51.886271+00:00
-- url     : https://prove2.me/submissions/3b26b1ad-6382-4555-9f7e-0aac4505c44c

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_0e.hex_6b.Thm_GlobalTheory_AdmLoc_SameSS_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc
variable {O G : Type} [CommRing O] [Group G]
variable {M M' A A' C C' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O A']
  [AddCommGroup C] [Module O C] [AddCommGroup C'] [Module O C']
variable {π : Representation O G M} {π' : Representation O G M'} {α : Representation O G A}
  {α' : Representation O G A'} {γ : Representation O G C} {γ' : Representation O G C'}
namespace GlobalTheory.AdmLoc
namespace SameSS
theorem _root_.solution {ι : Type} [Finite ι] {N N' : ι → Type} [∀ j, AddCommGroup (N j)] [∀ j, Module O (N j)]
    [∀ j, AddCommGroup (N' j)] [∀ j, Module O (N' j)] {σ : ∀ j, Representation O G (N j)}
    {σ' : ∀ j, Representation O G (N' j)} (h : ∀ j, SameSS (σ j) (σ' j)) : SameSS (piRep σ) (piRep σ') :=
  (SameFactors.pi (N := fun j => (σ j).asModule) (N' := fun j => (σ' j).asModule) h).congr
    (piAsModule σ).symm (piAsModule σ').symm
end SameSS
end GlobalTheory.AdmLoc
