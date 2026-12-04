-- Prove2me | solution 1 for Formalism.L2.Ker.KapChoice.nonempty_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T19:05:24.989586+00:00
-- url     : https://prove2.me/submissions/8bdf2c76-9cbd-4c56-9950-b480e8bb274e

import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_f7.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlockFirstBlockEmb
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Theorems.hex_ff.hex_df.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_mem_stdL
import Theorems.hex_04.hex_58.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_single_mem_stdL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H
open Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.Inhab (mem_stdL single_mem_stdL)
variable {D : D7}
theorem solution (γ₀ : IsoK D)
    (h : ∀ p : ℕ, p.Prime → SplitK D p → ∃ γ : IsoK D, γ.AtP p) : Nonempty (KapChoice γ₀) := by
  have h_exists_prime_over : (D : D7) → (p : ℕ) → (hp : p.Prime) → ∃ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.K), ((p : ℕ) : 𝓞 D.host.K) ∈ 𝔭.asIdeal :=
    fun D p hp => by
      have : Fact p.Prime := ⟨hp⟩
      have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
      obtain ⟨P, hP, hO⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (Ideal.span {(p : ℤ)}) (S := 𝓞 D.host.K)
      have hmem : ((p : ℕ) : 𝓞 D.host.K) ∈ P := by
        have h1 : (p : ℤ) ∈ P.under ℤ := by rw [← hO.over]; exact Ideal.mem_span_singleton_self _
        have h2 := Ideal.mem_comap.1 h1
        simpa using h2
      have hne : P ≠ ⊥ := by
        intro h
        rw [h, Ideal.mem_bot] at hmem
        exact hp.ne_zero (by exact_mod_cast hmem)
      exact ⟨⟨P, hP.isPrime, hne⟩, hmem⟩
  have h_exists_gen : (D : D7) → (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.K)) → ∃ π : 𝓞 D.host.K, 𝔭.asIdeal ^ classNumber D.host.K = Ideal.span {π} :=
    fun D 𝔭 => by
      have hmem : 𝔭.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 D.host.K)) := mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot
      have h1 : ClassGroup.mk0 (⟨𝔭.asIdeal, hmem⟩ ^ classNumber D.host.K : nonZeroDivisors (Ideal (𝓞 D.host.K))) = 1 := by
        rw [map_pow]; exact pow_card_eq_one
      have h2 := (ClassGroup.mk0_eq_one_iff (Submonoid.pow_mem _ hmem _)).1 (by simpa using h1)
      obtain ⟨π, hπ⟩ := h2.principal
      exact ⟨π, hπ⟩
  have h_classNumber_ne : (D : D7) → classNumber D.host.K ≠ 0 :=
    fun D => Fintype.card_ne_zero
  obtain ⟨𝔮, -⟩ := h_exists_prime_over D 2 Nat.prime_two
  have a1 : ∀ p : ℕ, ∃ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 D.host.K),
      p.Prime → SplitK D p → ((p : ℕ) : 𝓞 D.host.K) ∈ 𝔭.asIdeal := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨𝔭, h𝔭⟩ := h_exists_prime_over D p hp; exact ⟨𝔭, fun _ _ => h𝔭⟩
    · exact ⟨𝔮, fun h' => absurd h' hp⟩
  choose pp hpp using a1
  choose pi hpi using fun p : ℕ => h_exists_gen D (pp p)
  have a3 : ∀ p : ℕ, ∃ γ : IsoK D, p.Prime → SplitK D p → γ.AtP p := by
    intro p
    by_cases hp : p.Prime ∧ SplitK D p
    · obtain ⟨γ, hγ⟩ := h p hp.1 hp.2; exact ⟨γ, fun _ _ => hγ⟩
    · exact ⟨γ₀, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose gaP hgaP using a3
  choose rt hrt using fun p : ℕ => IsAlgClosed.exists_pow_nat_eq
    (D.host.φ₀ (((pi p : 𝓞 D.host.K) : D.host.K) : D.host.E)
      / D.host.φ₀ (D.host.conj (((pi p : 𝓞 D.host.K) : D.host.K) : D.host.E)))
    (Nat.pos_of_ne_zero (mul_ne_zero two_ne_zero (h_classNumber_ne D)))
  exact ⟨⟨pp, hpp, pi, fun p _ _ => hpi p, gaP, hgaP, rt, fun p _ _ => hrt p⟩⟩
