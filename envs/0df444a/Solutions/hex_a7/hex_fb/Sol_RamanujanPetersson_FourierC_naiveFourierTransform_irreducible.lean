-- Prove2me | solution 1 for RamanujanPetersson.FourierC.naiveFourierTransform_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T16:25:01.385253+00:00
-- url     : https://prove2.me/submissions/e32301d3-8537-49c6-abc9-a9e551f6a7e7

import Mathlib
import Definitions.hex_01.hex_ac.Def_RPLib_FX_FourC_008
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.FourierA RamanujanPetersson.FourierB RamanujanPetersson.FourierC

theorem solution
    (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field K] [IsAlgClosed K]
    [Algebra Fq K] [Algebra.IsAlgebraic Fq K] (l : ℕ) [Fact l.Prime] (hlp : l ≠ p)
    (Λ : Type) [Field Λ] [Finite Λ] [CharP Λ l] (ψ : AddChar Fq Λ) (hψ : ψ ≠ 1)
    (G : EtSh Λ (A1 K)) (hG : IsLisse Λ G) (hGb : RamanujanPetersson.EtH2W.UpperNoFix K G 1)
    (hM : IsLisse Λ (NFT Fq K Λ ψ 1 G)) (hG0 : ¬ IsZero G)
    (hirr : ∀ (H : EtSh Λ (A1 K)) (i : H ⟶ G), Mono i → IsLisse Λ H → IsZero H ∨ IsIso i) :
    ¬ IsZero (NFT Fq K Λ ψ 1 G) ∧
      ∀ (H : EtSh Λ (A1 K)) (i : H ⟶ NFT Fq K Λ ψ 1 G), Mono i → IsLisse Λ H → IsZero H ∨ IsIso i := by
  have hcK : CharP K p := charP_of_injective_algebraMap (algebraMap Fq K).injective p
  have : ExpChar K p := ExpChar.prime Fact.out
  have : PerfectRing K p := PerfectField.toPerfectRing p
  have hl : (l : K) ≠ 0 := fun h0 =>
    hlp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : l.Prime)).1 ((CharP.cast_eq_zero_iff K p l).1 h0)).symm
  have hψ' : ∃ a, IsUnit (ψ a - 1) := by
    by_contra hcon
    push Not at hcon
    refine hψ (DFunLike.ext _ _ fun a => ?_)
    have h1 : ψ a - 1 = 0 := by
      by_contra h2
      exact hcon a (isUnit_iff_ne_zero.2 h2)
    simpa [sub_eq_zero] using h1
  have hΛ : ∀ x : Λ, (l ^ 1) • x = 0 := fun x => by
    rw [pow_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hfree : ∀ H : EtSh Λ (A1 K), IsLisse Λ H → C4.FreeClosedStalks Λ H := fun H hH y _ =>
    ⟨Module.Free.of_divisionRing Λ _, hH.finite_stalkF (geomPtAt y)⟩
  have hmax : IsLocalRing.maximalIdeal Λ = Ideal.span {(0 : Λ)} := by
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.span_singleton_eq_bot.2 rfl]
  have hI := isIrrFree_nft Fq K ψ p l hl 1 (ϖ := (0 : Λ)) hmax (n := 1) (pow_one _)
    (fun m hm => by rw [Nat.lt_one_iff.1 hm, pow_zero]; exact one_ne_zero) hΛ hψ' G
    ⟨hG, hG0, fun H i hi hH _ _ => hirr H i hi hH⟩ (hfree G hG) hGb hM (hfree _ hM)
  refine ⟨hI.2.1, fun H i hi hH => ?_⟩
  have hc : IsLisse Λ (cokernel i) := isLisse_cokernel K K[X] hH hM i
  exact hI.2.2 H i hi hH hc (hfree _ hc)
