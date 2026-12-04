-- Prove2me | solution 1 for GlobalTheory.PerfdLat.quot_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:34:36.813367+00:00
-- url     : https://prove2.me/submissions/8adc7cb1-9035-4efd-bd4e-eb80ef81d446

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
attribute [instance] PrismData.projective PrismData.finite
open scoped Pointwise
variable {R X : Type} [CommRing R] [AddCommGroup X] [Module R X]
namespace GlobalTheory.PerfdLat
theorem _root_.solution {N P Q : Submodule R X} (h : N ≤ P) (h' : P ≤ Q) : Function.Injective (quotIncl N h') ∧
    Function.Exact (quotIncl N h') (quotProj h Q) ∧ Function.Surjective (quotProj h Q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h1 : Submodule.inclusion h' x ∈ N.comap Q.subtype := (Submodule.Quotient.mk_eq_zero _).1 hx
    exact (Submodule.Quotient.mk_eq_zero _).2 h1
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨fun hx => ?_, ?_⟩
    · have h1 : x ∈ P.comap Q.subtype := (Submodule.Quotient.mk_eq_zero _).1 hx
      exact ⟨Submodule.Quotient.mk ⟨x.1, h1⟩, rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← hy]
      exact (Submodule.Quotient.mk_eq_zero (P.comap Q.subtype) (x := Submodule.inclusion h' y)).2 y.2
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk x, rfl⟩
end GlobalTheory.PerfdLat
