-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.GenChar.exists_generating_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:52:04.212024+00:00
-- url     : https://prove2.me/submissions/3970cc7d-a46a-45a8-a8a6-afec8bfaeade

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCardAddMonoidHomZmodLe
import Definitions.hex_a3.hex_89.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsPerfectCharacterQuotient
import Theorems.hex_07.hex_d8.Thm_GlobalTheory_CompanionTheory_LocDual_GenChar_exists_addHom_zmod_ne_zero
import Theorems.hex_36.hex_f1.Thm_GlobalTheory_CompanionTheory_LocDual_GenChar_exists_mul_eq_socle
import Theorems.hex_27.hex_13.Thm_GlobalTheory_CompanionTheory_LocDual_GenChar_socle_ne_zero
import Theorems.hex_98.hex_00.Thm_GlobalTheory_natCard_addMonoidHom_zmod_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.GenChar
namespace GlobalTheory.CompanionTheory.LocDual.GenChar
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ → ∀ (r N : ℕ), 0 < N → Finite (O ⧸ Ideal.span {ϖ ^ r}) → ((N : O) ∈ Ideal.span {ϖ ^ r}) → ∃ ψ₀ : (O ⧸ Ideal.span {ϖ ^ r}) →+ ZMod N, (∀ x, (∀ o, ψ₀ (o * x) = 0) → x = 0) ∧ ∀ ψ : (O ⧸ Ideal.span {ϖ ^ r}) →+ ZMod N, ∃ o, ∀ x, ψ x = ψ₀ (o * x) := by
  intro O _ _ _ ϖ hϖ r N hN hfin hNmem
  haveI : NeZero N := ⟨by omega⟩
  have htors : ∀ a : O ⧸ Ideal.span {ϖ ^ r}, N • a = 0 := by
    intro a
    have hN0 : ((N : O ⧸ Ideal.span {ϖ ^ r})) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {ϖ ^ r}))]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hNmem
    rw [nsmul_eq_mul, hN0, zero_mul]
  have key : ∃ ψ₀ : (O ⧸ Ideal.span {ϖ ^ r}) →+ ZMod N,
      ∀ x, (∀ o, ψ₀ (o * x) = 0) → x = 0 := by
    cases r with
    | zero =>
      refine ⟨0, fun x _ => ?_⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.span_singleton_one]
      exact Submodule.mem_top
    | succ s =>
      obtain ⟨ψ₀, hψ₀⟩ := exists_addHom_zmod_ne_zero htors (socle_ne_zero hϖ s)
      refine ⟨ψ₀, fun x hx => ?_⟩
      by_contra hne
      obtain ⟨o, ho⟩ := exists_mul_eq_socle hϖ s hne
      have h5 := hx o
      rw [ho] at h5
      exact hψ₀ h5
  obtain ⟨ψ₀, hψ₀⟩ := key
  refine ⟨ψ₀, hψ₀, ?_⟩
  let Φ : (O ⧸ Ideal.span {ϖ ^ r}) → ((O ⧸ Ideal.span {ϖ ^ r}) →+ ZMod N) :=
    fun o => ψ₀.comp (AddMonoidHom.mulLeft o)
  have hinj : Function.Injective Φ := by
    intro a b hab
    have h0 : ∀ x, ψ₀ ((a - b) * x) = 0 := by
      intro x
      have h6 : ψ₀ (a * x) = ψ₀ (b * x) := DFunLike.congr_fun hab x
      rw [sub_mul, map_sub, h6, sub_self]
    have h7 : a - b = 0 := hψ₀ (a - b) (fun o => by rw [mul_comm]; exact h0 o)
    exact sub_eq_zero.1 h7
  haveI : Finite ((O ⧸ Ideal.span {ϖ ^ r}) →+ ZMod N) :=
    Finite.of_injective (fun f : (O ⧸ Ideal.span {ϖ ^ r}) →+ ZMod N =>
      (f : (O ⧸ Ideal.span {ϖ ^ r}) → ZMod N)) DFunLike.coe_injective
  have hbij := hinj.bijective_of_nat_card_le (GlobalTheory.natCard_addMonoidHom_zmod_le N _)
  intro ψ
  obtain ⟨o, ho⟩ := hbij.2 ψ
  exact ⟨o, fun x => by rw [← ho]; rfl⟩
end GlobalTheory.CompanionTheory.LocDual.GenChar
