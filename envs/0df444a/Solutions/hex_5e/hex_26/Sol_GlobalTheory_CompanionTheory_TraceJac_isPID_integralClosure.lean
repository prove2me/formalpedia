-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TraceJac.isPID_integralClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:44:17.543193+00:00
-- url     : https://prove2.me/submissions/a0dd5697-ad7c-4d4b-b38d-c513a26efff8

import Mathlib
import Definitions.hex_be.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGoodPoly
import Definitions.hex_92.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FaithfulIntegralClosure
import Theorems.hex_96.hex_c5.Thm_GlobalTheory_CompanionTheory_TraceJac_faithful_integralClosure
import Theorems.hex_cf.hex_48.Thm_GlobalTheory_CompanionTheory_TraceJac_mem_prime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceJac
variable {R F L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F] [Field L]
  [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]
include F
namespace GlobalTheory.CompanionTheory.TraceJac
theorem _root_.solution : IsPrincipalIdealRing (integralClosure R L) := by
  classical
  haveI : IsDedekindDomain (integralClosure R L) :=
    IsIntegralClosure.isDedekindDomain R F L (integralClosure R L)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  haveI := faithful_integralClosure (R := R) (F := F) (L := L)
  have hπ0 : algebraMap R (integralClosure R L) π ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R (integralClosure R L))).mpr hπ.ne_zero
  apply IsPrincipalIdealRing.of_finite_primes
  have hfin := Ideal.finite_factors (R := integralClosure R L)
    (I := Ideal.span {algebraMap R (integralClosure R L) π}) (Ideal.span_singleton_eq_bot.not.mpr hπ0)
  refine ((hfin.image (fun v => v.asIdeal)).insert ⊥).subset ?_
  intro P hP
  by_cases hb : P = ⊥
  · exact Set.mem_insert_iff.mpr (Or.inl hb)
  · refine Set.mem_insert_iff.mpr (Or.inr ?_)
    haveI : P.IsPrime := hP
    refine ⟨⟨P, hP, hb⟩, ?_, rfl⟩
    show P ∣ Ideal.span {algebraMap R (integralClosure R L) π}
    rw [Ideal.dvd_span_singleton]
    exact mem_prime π hπ P hb
end GlobalTheory.CompanionTheory.TraceJac
