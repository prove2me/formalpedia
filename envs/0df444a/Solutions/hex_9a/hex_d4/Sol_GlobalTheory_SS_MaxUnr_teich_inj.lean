-- Prove2me | solution 1 for GlobalTheory.SS.MaxUnr.teich_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:56.476486+00:00
-- url     : https://prove2.me/submissions/fd7741fb-2cef-40b0-bd82-78da411f5409

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_6b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteEtaleLocalSurjectiveOfIsSeparable
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_0f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompositumFiniteNormalIsPGroup
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KummerTwistRelationAndFixedField
import Definitions.hex_67.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArithFrobeniusAbsGalois
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_5e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMaxUnramifiedFrobeniusTame
import Theorems.hex_bb.hex_30.Thm_GlobalTheory_SS_MaxUnr_pow_pow_mul_eq
import Theorems.hex_a5.hex_11.Thm_GlobalTheory_SS_MaxUnr_one_lt_card
import Theorems.hex_ca.hex_ae.Thm_GlobalTheory_SS_MaxUnr_exists_prime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.MaxUnr
open IsLocalRing Polynomial
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Finite (ResidueField V)]
namespace GlobalTheory.SS.MaxUnr
theorem _root_.solution {S : Type*} [CommRing S] [IsLocalRing S] [Algebra V S] [IsLocalHom (algebraMap V S)]
    {t u : S} (ht : t ∈ Teich (Nat.card (ResidueField V)) S)
    (hu : u ∈ Teich (Nat.card (ResidueField V)) S) (h : t - u ∈ maximalIdeal S) : t = u := by
  obtain ⟨f, hf, ht⟩ := ht
  obtain ⟨g, hg, hu⟩ := hu
  have h1 := pow_pow_mul_eq ht g
  have h2 := pow_pow_mul_eq hu f
  rw [mul_comm] at h2
  obtain ⟨p, n, hp, hpm, hq⟩ := exists_prime (V := V)
  have hN : ((Nat.card (ResidueField V) ^ (f * g) : ℕ) : ResidueField S) = 0 := by
    have hp0 : (p : ResidueField S) = 0 := by
      have : residue S (algebraMap V S p) = 0 := (residue_eq_zero_iff _).2 (map_nonunit _ _ hpm)
      simpa using this
    have hn : n ≠ 0 := by
      rintro rfl
      have := one_lt_card (V := V)
      simp [hq] at this
    have := Nat.mul_pos hf hg
    rw [hq, ← pow_mul, Nat.cast_pow, hp0, zero_pow (by positivity)]
  generalize Nat.card (ResidueField V) ^ (f * g) = N at h1 h2 hN
  have h3 := geom_sum₂_mul t u N
  rw [h1, h2] at h3
  have h4 : (∑ i ∈ Finset.range N, t ^ i * u ^ (N - 1 - i)) ∈ maximalIdeal S := by
    have h5 : residue S t = residue S u := by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact h
    rw [← residue_eq_zero_iff, map_sum]
    simp only [map_mul, map_pow, h5]
    rw [geom_sum₂_self, hN, zero_mul]
  have h6 := isUnit_one_sub_self_of_mem_nonunits _ h4
  rw [← sub_eq_zero, ← h6.mul_right_eq_zero, sub_mul, h3, one_mul, sub_self]
end GlobalTheory.SS.MaxUnr
