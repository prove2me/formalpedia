-- Prove2me | solution 1 for GlobalTheory.PicDiv.FormalDeformHasse.not_mem_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:40:32.460103+00:00
-- url     : https://prove2.me/submissions/1d5c0b8d-2068-4850-b817-82aa7867e476

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQuotBijective
import Definitions.hex_13.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompletionEmbedding
import Definitions.hex_44.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeCountGenerates
import Definitions.hex_eb.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupNthPowerOfCodimOneMod
import Definitions.hex_55.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalBoundedIn
import Definitions.hex_3e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetsMemSubalgebraOfFiniteType
import Definitions.hex_9f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CcSubst
import Definitions.hex_77.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroForallPointExtendSubalgebra
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseDerivativePowerSeriesMulSubstLeibnizStatement
import Definitions.hex_ed.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseJetVanishingMemPowStatement
import Definitions.hex_0d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinrankQuotientSpanModEqOneStatement
import Definitions.hex_43.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparableNormalisationReducedFibresStatement
import Definitions.hex_49.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicDivisibleDedekindFiniteTypeAlgClosed
import Theorems.hex_4b.hex_4d.Thm_GroundTheory_FunctionField_Place_eq_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.PicDiv GlobalTheory.PicDiv.FormalDeformHasse
namespace GlobalTheory.PicDiv.FormalDeformHasse
theorem _root_.solution {A : Type} [CommRing A] [IsDedekindDomain A] {N : ℕ} {I : Type}
    [Fintype I] {D P₀ : Ideal A} {Q : I → Ideal A} {f₀ : A} (hP₀ : P₀.IsMaximal)
    (hQmax : ∀ i, (Q i).IsMaximal) (hQinj : Function.Injective Q) (hQP : ∀ i, Q i ≠ P₀)
    (hDQ : ∀ i, ¬ D ≤ Q i) (hf₀ : f₀ ≠ 0)
    (hspan : Ideal.span {f₀} = P₀ * D * ∏ i, Q i ^ N) (i : I) : f₀ ∉ Q i ^ (N + 1) := by
  classical
  intro hmem
  have hQne : Q i ≠ ⊥ := by
    intro h
    rw [h, Ideal.bot_pow (Nat.succ_ne_zero N), Ideal.mem_bot] at hmem
    exact hf₀ hmem
  have hp : Prime (Q i) := Ideal.prime_of_isPrime hQne (hQmax i).isPrime
  have hdvd : Q i ^ (N + 1) ∣ Ideal.span {f₀} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  have hsplit : Ideal.span {f₀} = Q i ^ N * (P₀ * D * ∏ j ∈ Finset.univ.erase i, Q j ^ N) := by
    rw [hspan, ← Finset.mul_prod_erase Finset.univ (fun j => Q j ^ N) (Finset.mem_univ i)]
    ring
  rw [hsplit, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero N hQne)] at hdvd
  rcases hp.dvd_or_dvd hdvd with h | h
  · rcases hp.dvd_or_dvd h with h | h
    · exact hQP i (hP₀.eq_of_le (hQmax i).ne_top (Ideal.le_of_dvd h)).symm
    · exact hDQ i (Ideal.le_of_dvd h)
  · obtain ⟨j, hj, hji⟩ := (hp.dvd_finset_prod_iff _).mp h
    have hle : Q j ≤ Q i := Ideal.le_of_dvd (hp.dvd_of_dvd_pow hji)
    exact (Finset.mem_erase.mp hj).1 (hQinj ((hQmax j).eq_of_le (hQmax i).ne_top hle))
end GlobalTheory.PicDiv.FormalDeformHasse
