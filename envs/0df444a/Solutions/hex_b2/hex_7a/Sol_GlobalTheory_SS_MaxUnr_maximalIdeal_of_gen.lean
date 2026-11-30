-- Prove2me | solution 1 for GlobalTheory.SS.MaxUnr.maximalIdeal_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:33:22.005127+00:00
-- url     : https://prove2.me/submissions/c8e3b876-fbd6-4372-8c23-c52c53a3f4c9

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
import Theorems.hex_a5.hex_11.Thm_GlobalTheory_SS_MaxUnr_one_lt_card
import Theorems.hex_b2.hex_c3.Thm_GlobalTheory_SS_MaxUnr_teich_quot_of_gen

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
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace GlobalTheory.SS.MaxUnr
theorem _root_.solution [Finite (ResidueField V)] {S : Type*} [CommRing S] [Algebra V S]
    [IsLocalRing S] [IsLocalHom (algebraMap V S)]
    (hS : Algebra.adjoin V (Teich (Nat.card (ResidueField V)) S) = ⊤) :
    (maximalIdeal V).map (algebraMap V S) = maximalIdeal S := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun v hv => map_nonunit _ v hv) fun x hx => ?_
  obtain ⟨f, hf, h⟩ := teich_quot_of_gen hS _ le_rfl (Ideal.Quotient.mk _ x)
  rw [← map_pow, Ideal.Quotient.eq] at h
  obtain ⟨N, hN⟩ : ∃ N, Nat.card (ResidueField V) ^ f = N + 2 :=
    Nat.exists_eq_add_of_le' (Nat.one_lt_pow (by omega) one_lt_card)
  have hu : IsUnit (1 - x ^ (N + 1)) :=
    isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem (maximalIdeal S) hx _ (by omega))
  rw [← Ideal.unit_mul_mem_iff_mem _ hu]
  have e : (1 - x ^ (N + 1)) * x = -(x ^ (N + 2) - x) := by ring
  rw [e, ← hN]
  exact neg_mem h
end GlobalTheory.SS.MaxUnr
