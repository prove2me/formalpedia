-- Prove2me | solution 1 for UpperTheory.V.Win.disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:37:18.643135+00:00
-- url     : https://prove2.me/submissions/6d2ab2b6-48a0-4f3d-aa0b-b375eead488a

import Mathlib
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_53.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Imports

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.GaloisCohomology UpperTheory.Top UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Win
namespace UpperTheory.V.Win
theorem _root_.solution :
    ∀ (L : Type) [Field L] [NumberField L] (N : ℕ), 0 < N → Nonempty (L →ₐ[ℚ] CyclotomicField N ℚ) →
      Real.log ((discr L).natAbs : ℝ) ≤ (Module.finrank ℚ L : ℝ) * Real.log (N : ℝ) := by
  intro L _ _ N hN hφ
  obtain ⟨φ⟩ := hφ
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : NeZero (N : ℚ) := ⟨by exact_mod_cast hN.ne'⟩
  haveI : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  letI : Algebra L (CyclotomicField N ℚ) := φ.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ L (CyclotomicField N ℚ) :=
    IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  have key := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow L (𝓞 L)
    (CyclotomicField N ℚ) (𝓞 (CyclotomicField N ℚ))
  have hdC := IsCyclotomicExtension.Rat.natAbs_discr N (CyclotomicField N ℚ)
  have hfin : Module.finrank ℚ (CyclotomicField N ℚ) = N.totient :=
    IsCyclotomicExtension.finrank (CyclotomicField N ℚ) (Polynomial.cyclotomic.irreducible_rat hN)
  have htow := Module.finrank_mul_finrank ℚ L (CyclotomicField N ℚ)
  have hm : 0 < Module.finrank L (CyclotomicField N ℚ) := Module.finrank_pos
  have hne := NumberField.discr_ne_zero (CyclotomicField N ℚ)
  have hdL := NumberField.discr_ne_zero L
  have h1 : (discr L).natAbs ^ Module.finrank L (CyclotomicField N ℚ)
      ≤ (discr (CyclotomicField N ℚ)).natAbs := by
    rw [key]
    have h0 : Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 (CyclotomicField N ℚ))) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at key
      exact hne (Int.natAbs_eq_zero.mp key)
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
  have h2 : (discr (CyclotomicField N ℚ)).natAbs
      ≤ (N ^ Module.finrank ℚ L) ^ Module.finrank L (CyclotomicField N ℚ) := by
    rw [hdC, ← pow_mul, htow, hfin]
    exact Nat.div_le_self _ _
  have h3 : (discr L).natAbs ≤ N ^ Module.finrank ℚ L :=
    (Nat.pow_le_pow_iff_left hm.ne').mp (h1.trans h2)
  have hd0 : 0 < (discr L).natAbs := Int.natAbs_pos.mpr hdL
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast hd0)
  exact_mod_cast h3
end UpperTheory.V.Win
