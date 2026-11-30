-- Prove2me | solution 1 for GlobalTheory.LocDualInt.finite_of_finite_quotient_submodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:03:29.032649+00:00
-- url     : https://prove2.me/submissions/cbf6e4d1-ed42-4ef6-ae42-aeed12535ba9

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_3b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1H2Local
import Definitions.hex_69.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCocyclesQuotientPowSmulModule
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_e8.hex_a3.Thm_GlobalTheory_LocDualInt_mk_qlift
import Theorems.hex_e1.hex_1c.Thm_GlobalTheory_LocDualInt_quotRep_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] GlobalTheory.LocDualInt.mk_qlift
attribute [local simp] GlobalTheory.LocDualInt.quotRep_mk



set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.Gal GlobalTheory.LocDualInt
open Formalism.NG (KO)
noncomputable section
open GlobalTheory GlobalTheory.LocDualInt
namespace GlobalTheory.LocDualInt
theorem _root_.solution {R N : Type*} [Ring R] [AddCommGroup N] [Module R N]
    (S : Submodule R N) [Finite (N ⧸ S)] [Finite S] : Finite N := by
  classical
  let s := Function.surjInv (Submodule.Quotient.mk_surjective S)
  have hs : ∀ x : N, x - s (Submodule.Quotient.mk x) ∈ S := fun x =>
    (Submodule.Quotient.eq S).1 (Function.surjInv_eq (Submodule.Quotient.mk_surjective S) _).symm
  refine Finite.of_injective (fun x : N => ((Submodule.Quotient.mk x : N ⧸ S), (⟨_, hs x⟩ : S))) ?_
  intro x y h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  simpa using h2
end GlobalTheory.LocDualInt
