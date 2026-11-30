-- Prove2me | solution 1 for GlobalTheory.isField_of_spec_singleton_stalk_isField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:25:52.940291+00:00
-- url     : https://prove2.me/submissions/076de89e-25f1-4b43-bf1c-84b0d6f65679

import Mathlib
import Definitions.hex_b0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldOfUniquePrimeStalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (R : CommRingCat.{0}) (q : Spec R), (∀ q' : Spec R, q' = q) →
      IsField ((Spec R).presheaf.stalk q) → IsField R := by
  intro R q huniq hfield
  letI : Algebra R ((Spec R).presheaf.stalk q) := StructureSheaf.stalkAlgebra R q
  haveI : q.asIdeal.IsPrime := PrimeSpectrum.isPrime (R := R) q
  haveI hloc : IsLocalization.AtPrime ((Spec R).presheaf.stalk q) q.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R q
  have hunit : ∀ x : R, x ∉ q.asIdeal → IsUnit x := by
    intro x hx
    by_contra hxu
    obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits hxu
    have h1 : ((⟨m, hm.isPrime⟩ : PrimeSpectrum R) : Spec R) = q := huniq _
    have hmq : m = q.asIdeal := by
      rw [← h1]
    exact hx (hmq ▸ hxm)
  let e : R ≃ₐ[R] ((Spec R).presheaf.stalk q) :=
    IsLocalization.atUnits R q.asIdeal.primeCompl (S := (Spec R).presheaf.stalk q)
      (fun y hy => (IsUnit.mem_submonoid_iff y).2 (hunit y hy))
  exact MulEquiv.isField hfield e.toMulEquiv
end GlobalTheory
