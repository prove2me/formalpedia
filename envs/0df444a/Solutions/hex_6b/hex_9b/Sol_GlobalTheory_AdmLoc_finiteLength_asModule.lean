-- Prove2me | solution 1 for GlobalTheory.AdmLoc.finiteLength_asModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:46:18.562728+00:00
-- url     : https://prove2.me/submissions/26651152-9c50-4a0f-8442-fa127c25a7f6

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact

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
namespace GlobalTheory.AdmLoc
theorem _root_.solution (π : Representation O G M) (h : IsFiniteLength O M) :
    IsFiniteLength (MonoidAlgebra O G) π.asModule := by
  have h' : IsFiniteLength O π.asModule := h.of_injective (f := π.asModuleEquiv.toLinearMap) π.asModuleEquiv.injective
  rw [isFiniteLength_iff_isNoetherian_isArtinian] at h' ⊢
  exact ⟨isNoetherian_of_tower O h'.1, isArtinian_of_tower O h'.2⟩
end GlobalTheory.AdmLoc
