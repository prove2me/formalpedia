-- Prove2me | solution 1 for GlobalTheory.CharVal.eq_or_eq_conjP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:39:16.598794+00:00
-- url     : https://prove2.me/submissions/700da87a-b26d-43cf-a6df-1a106962cc5a

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSupportedIdele
import Definitions.hex_2b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowLocKMulInf
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RingHomEqOfComapEqUnramifiedDegreeOne
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
import Definitions.hex_67.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVDetLat
import Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowPrincipal
import Definitions.hex_d3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocCharEqZpowMul
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjPConjP
import Definitions.hex_a2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsComapPrime
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WithZero
noncomputable section
open GlobalTheory GlobalTheory.CharVal
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
variable {D : D7} {Z : Dat} {s : Seam D Z.X} {χ : TaylorLogMetric.IdE D → ℂ}
  {sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)} {S : Set ℕ}
  {mu : Tup Z.X.F Z.X.E Z.X.K S} {cst : LocCst Z.X (rowSG Z.Pr sel mu)}
  {m0 : Fin Z.R.m → Formalism.L2.Host.HChar Z.X.E} {eta : Formalism.L2.Host.HChar Z.X.E}
namespace GlobalTheory.CharVal
theorem _root_.solution (hX : Z.X.Ok) {P Q : HeightOneSpectrum (𝓞 Z.X.E)} (hP : P ≠ conjPrime₂ P)
    (h : Q.asIdeal.under (𝓞 Z.X.F) = P.asIdeal.under (𝓞 Z.X.F)) : Q = P ∨ Q = conjPrime₂ P := by
  let c : Z.X.E →ₐ[Z.X.F] Z.X.E := { starRingEnd Z.X.E with commutes' := hX.star_F }
  let M : IntermediateField Z.X.F Z.X.E :=
    (AlgHom.equalizer c (AlgHom.id _ _)).toIntermediateField fun x hx => by
      have hx' : star x = x := hx
      change star x⁻¹ = x⁻¹
      rw [star_inv₀, hx']
  have hM : M = ⊥ := by
    have := IntermediateField.isSimpleOrder_of_finrank_prime Z.X.F Z.X.E (by rw [hX.rankE]; exact Nat.prime_two)
    refine (eq_bot_or_eq_top M).resolve_right fun e => hP ?_
    ext r
    have h1 : (r : Z.X.E) ∈ M := e ▸ IntermediateField.mem_top
    have h2 : cO Z.X.E r = r := RingOfIntegers.ext h1
    rw [mem_conjP, h2]
  by_contra H
  push Not at H
  have h1 : ¬ ((P.asIdeal : Set (𝓞 Z.X.E)) ⊆ Q.asIdeal ∪ (conjPrime₂ Q).asIdeal) := by
    rw [Ideal.subset_union]
    rintro (h1 | h1)
    · exact H.1 (HeightOneSpectrum.ext (P.isMaximal.eq_of_le Q.isPrime.ne_top h1)).symm
    · have : P = conjPrime₂ Q := HeightOneSpectrum.ext (P.isMaximal.eq_of_le (conjPrime₂ Q).isPrime.ne_top h1)
      exact H.2 (by rw [this, conjP_conjP'])
  obtain ⟨a, ha, hna⟩ := Set.not_subset.1 h1
  have h2 : ((a * cO Z.X.E a : 𝓞 Z.X.E) : Z.X.E) ∈ M := by
    change star ((a : Z.X.E) * star (a : Z.X.E)) = (a : Z.X.E) * star (a : Z.X.E)
    rw [star_mul, star_star]
  rw [hM, IntermediateField.mem_bot] at h2
  obtain ⟨x, hx⟩ := h2
  have h3 : IsIntegral ℤ x := by
    rw [← isIntegral_algebraMap_iff (algebraMap Z.X.F Z.X.E).injective, hx]
    exact RingOfIntegers.isIntegral_coe _
  obtain ⟨r, h4⟩ : ∃ r : 𝓞 Z.X.F, algebraMap (𝓞 Z.X.F) (𝓞 Z.X.E) r = a * cO Z.X.E a := ⟨⟨x, h3⟩, RingOfIntegers.ext hx⟩
  have h5 : r ∈ P.asIdeal.under (𝓞 Z.X.F) := by
    rw [Ideal.under_def, Ideal.mem_comap, h4]
    exact Ideal.mul_mem_right _ _ ha
  rw [← h, Ideal.under_def, Ideal.mem_comap, h4] at h5
  rcases Q.isPrime.mem_or_mem h5 with h6 | h6
  · exact hna (Or.inl h6)
  · exact hna (Or.inr h6)
end GlobalTheory.CharVal
