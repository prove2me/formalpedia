-- Prove2me | solution 1 for GlobalTheory.SS.MaxUnr.exists_stage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:52:41.079856+00:00
-- url     : https://prove2.me/submissions/a7d76405-2e6c-45bd-82a8-e31de0cd5e03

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
import Theorems.hex_f6.hex_88.Thm_GlobalTheory_SS_MaxUnr_isLocalRing_of_isIntegral
import Theorems.hex_fb.hex_e0.Thm_GlobalTheory_SS_MaxUnr_isLocalHom_of_injective
import Theorems.hex_12.hex_5a.Thm_GlobalTheory_SS_MaxUnr_isIntegral_of_gen
import Theorems.hex_b2.hex_7a.Thm_GlobalTheory_SS_MaxUnr_maximalIdeal_of_gen
import Theorems.hex_37.hex_5a.Thm_GlobalTheory_SS_MaxUnr_gen_adjoin
import Theorems.hex_a6.hex_b4.Thm_GlobalTheory_SS_MaxUnr_dvr_of_gen
import Theorems.hex_c1.hex_15.Thm_GlobalTheory_SS_MaxUnr_exists_level
import Theorems.hex_b3.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_T0_FiniteAlgebraLocalCompletion_isAdicComplete_finite_algebra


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
  [IsAdicComplete (maximalIdeal V) V] [Finite (ResidueField V)]
namespace GlobalTheory.SS.MaxUnr
theorem _root_.solution {S : Type} [CommRing S] [IsDomain S] [Algebra V S] [FaithfulSMul V S]
    (hS : Algebra.adjoin V (Teich (Nat.card (ResidueField V)) S) = ⊤) (s : Finset S) :
    ∃ (W : Subalgebra V S) (_ : IsDiscreteValuationRing W), (↑s : Set S) ⊆ W ∧
      IsAdicComplete (maximalIdeal W) W ∧ Module.Finite V W ∧ IsLocalHom W.val.toRingHom ∧
      (maximalIdeal V).map (algebraMap V W) = maximalIdeal W ∧
      ∃ f, 1 ≤ f ∧ W = Algebra.adjoin V {t : S | t ^ Nat.card (ResidueField V) ^ f = t} := by
  classical
  set q := Nat.card (ResidueField V) with hq
  have hI := isIntegral_of_gen hS
  choose F hF hF' using fun x : S => exists_level (V := V) (q := q) (x := x) (hS ▸ Algebra.mem_top)
  have hf : 1 ≤ ∏ x ∈ s, F x := Finset.one_le_prod' fun x _ => hF x
  set f := ∏ x ∈ s, F x with hfdef
  have hT : {t : S | t ^ q ^ f = t} ⊆ Teich q S := fun t ht => ⟨f, hf, ht⟩
  have hfin : {t : S | t ^ q ^ f = t}.Finite := by
    have hm : (X ^ q ^ f - X : S[X]).Monic := by
      refine monic_X_pow_sub (lt_of_le_of_lt degree_X_le ?_)
      exact_mod_cast Nat.one_lt_pow (by omega) (one_lt_card (V := V))
    refine (X ^ q ^ f - X : S[X]).roots.finite_toSet.subset fun t ht => ?_
    have ht' : t ^ q ^ f = t := ht
    simp [mem_roots hm.ne_zero, ht']
  set W := Algebra.adjoin V {t : S | t ^ q ^ f = t} with hW
  have hWfin : Module.Finite V W :=
    Algebra.finite_adjoin_of_finite_of_isIntegral hfin fun x _ => Algebra.IsIntegral.isIntegral x
  have hloc : IsLocalRing W := isLocalRing_of_isIntegral (V := V) W
  have hg : Algebra.adjoin V (Teich q W) = ⊤ := gen_adjoin hT
  have hfa : FaithfulSMul V W := (faithfulSMul_iff_algebraMap_injective V W).2 fun a b h =>
    FaithfulSMul.algebraMap_injective V S (congrArg Subtype.val h)
  have : IsLocalHom (algebraMap V W) :=
    isLocalHom_of_injective (Algebra.ofId V W) (FaithfulSMul.algebraMap_injective V W)
  have hm := maximalIdeal_of_gen hg
  have hc := ReciprocityTheory.ChartRestriction.G.T0.FiniteAlgebraLocalCompletion.isAdicComplete_finite_algebra (R := V) W
  rw [hm] at hc
  refine ⟨W, dvr_of_gen hg, fun x hx => ?_, hc, hWfin,
    isLocalHom_of_injective W.val Subtype.val_injective, hm, f, hf, rfl⟩
  obtain ⟨g, hg⟩ : F x ∣ f := Finset.dvd_prod_of_mem F hx
  rw [hW, hg]
  exact hF' x g
end GlobalTheory.SS.MaxUnr
