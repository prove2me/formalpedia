-- Prove2me | solution 1 for GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate.isSplitPl_of_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:19:45.881861+00:00
-- url     : https://prove2.me/submissions/9b90f1fc-0422-43a1-b4d6-6775bcece4c3

import Mathlib
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsComplDescCompl
import Definitions.hex_c0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarizedGaloisRep
import Theorems.hex_fe.hex_e9.Thm_Formalism_BasicNotions_Host_conj_sqrtMinusD
import Theorems.hex_44.hex_56.Thm_Formalism_BasicNotions_Host_sqrtMinusD_sq
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.DeterminantInTorus
open scoped Pointwise Matrix
namespace GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate
theorem _root_.solution {R : Ranks} (H : Host R) (v : PlE H) (hf : v.asIdeal.inertiaDeg ℤ = 1)
    (he : v.asIdeal.ramificationIdx ℤ = 1) : IsSplitPl H v := by
  have hG : IsGalois ℚ H.E := H.hostE_isGalois
  have := v.isPrime
  have := v.isMaximal
  have h3 := Ideal.card_stabilizer_eq (G := H.E ≃ₐ[ℚ] H.E) (v.asIdeal.under ℤ) v.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ v.asIdeal (H.E ≃ₐ[ℚ] H.E),
    Ideal.inertiaDegIn_eq_inertiaDeg _ v.asIdeal (H.E ≃ₐ[ℚ] H.E), he, hf] at h3
  have hbot : MulAction.stabilizer (H.E ≃ₐ[ℚ] H.E) v.asIdeal = ⊥ := Subgroup.card_eq_one.1 h3
  by_contra hn
  unfold IsSplitPl at hn
  push Not at hn
  have hle : H.conj • v.asIdeal ≤ v.asIdeal := by
    intro y hy
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
    obtain ⟨z, hz, hzv⟩ := hn _ hy
    have e : z = y := RingOfIntegers.ext (hz.trans (H.conj.apply_symm_apply (y : H.E)))
    exact e ▸ hzv
  have hmax : (H.conj • v.asIdeal).IsMaximal := by
    refine Ideal.IsPrime.isMaximal inferInstance fun h0 => v.ne_bot ?_
    rw [← inv_smul_smul H.conj v.asIdeal, h0, Ideal.smul_bot]
  have heq : H.conj • v.asIdeal = v.asIdeal := hmax.eq_of_le v.isPrime.ne_top hle
  have h1 : H.conj = 1 := Subgroup.mem_bot.1 (hbot ▸ heq)
  have hsq := H.sqrtMinusD_sq
  have hc := H.conj_sqrtMinusD
  rw [h1, AlgEquiv.one_apply] at hc
  have h0 : H.sqrtMinusD = 0 := by linear_combination (1 / 2 : H.E) * hc
  rw [h0] at hsq
  have h4 : (H.d : H.E) = 0 := by linear_combination hsq
  have h5 : H.d = 0 := by exact_mod_cast h4
  have := H.qd_big.2
  omega
end GlobalTheory.Proof.SemisimpleRepresentationIntegralConjugate
