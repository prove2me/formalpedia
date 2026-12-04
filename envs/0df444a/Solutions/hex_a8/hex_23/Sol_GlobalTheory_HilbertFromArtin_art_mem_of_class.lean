-- Prove2me | solution 1 for GlobalTheory.HilbertFromArtin.art_mem_of_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:30:08.746785+00:00
-- url     : https://prove2.me/submissions/5d728298-dbbe-4576-b562-c0734344f4d8

import Mathlib
import Definitions.hex_5b.hex_f8.Def_ReciprocityTheory_NeutralLocalFields_HilbertClassField
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_14.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsoluteGaloisAbelianizationEqOneOfMemOpenSubgro
import Definitions.hex_5c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIdeleSubgroupContainsCongruenceUnits
import Definitions.hex_76.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusRestrictScalarsPowModInertia
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntValuationNormEqSumResidueDegreeMul
import Definitions.hex_8f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormCloseToOneOfCloseAbovePlace
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetPlacesOverFinsetPlaces
import Definitions.hex_f2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdeleClassGroupHomOpenKernel
import Definitions.hex_41.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaElementEqOneOrLiesAboveFinitePlace
import Definitions.hex_ef.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormNearNegOneAtRealPlaceStatement
import Definitions.hex_fa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfIdeleNegOneNotMemClosurePrincipalIdentityCompStatement
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HilbertClassFieldOfGlobalArtinReciprocity
import Theorems.hex_41.hex_45.Thm_GlobalTheory_HilbertFromArtin_art_diag
import Theorems.hex_a6.hex_c6.Thm_GlobalTheory_HilbertFromArtin_infPart_mul_finPart
import Theorems.hex_e6.hex_23.Thm_GlobalTheory_HilbertFromArtin_art_sign_eq
import Theorems.hex_f6.hex_2d.Thm_GlobalTheory_HilbertFromArtin_exists_conj
import Theorems.hex_d9.hex_5d.Thm_GlobalTheory_FrobDense_eq_one_of_local
import Theorems.hex_ad.hex_71.Thm_GlobalTheory_Mem_LocTriv_eq_one_of_local
import Theorems.hex_7f.hex_d8.Thm_GlobalTheory_Mem_UnitIndex_ker_classHom_le
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver
import Theorems.hex_f7.hex_4c.Thm_ReciprocityTheory_Neutral_Bridge_HCFR_mem_of_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.NormCompat Neutral.HilbertClassField
open GlobalTheory GlobalTheory.HilbertFromArtin
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {art : Ideles E →* Gab E Ω}
namespace GlobalTheory.HilbertFromArtin
theorem _root_.solution (ha : IsGlobalArtin art) (U : Subgroup (Gab E Ω)) (hU : IsOpen (U : Set (Gab E Ω)))
    (hI : ∀ (A : ValuationSubring Ω), ∀ σ ∈ Ine (F := E) A, GlobalTheory.HeckeGal.toAb E Ω σ ∈ U)
    (hC : ∀ c : G E Ω, IsComplexConjugation c → GlobalTheory.HeckeGal.toAb E Ω c ∈ U)
    (x : Ideles E) (hx : GlobalTheory.Mem.UnitIndex.classHom E x = 1) : art x ∈ U := by
  haveI : IsGalois E Ω := {}
  haveI : DiscreteTopology (Gab E Ω ⧸ U) := QuotientGroup.discreteTopology hU
  haveI : Finite (Gab E Ω ⧸ U) := U.quotient_finite_of_isOpen hU
  let ψ : Ideles E →* Gab E Ω ⧸ U := (QuotientGroup.mk' U).comp art
  have hψU : ∀ y, ψ y = 1 ↔ art y ∈ U := fun y => QuotientGroup.eq_one_iff _
  have hψ : Continuous ψ := QuotientGroup.continuous_mk.comp ha.quot.continuous
  refine (hψU x).1 ((sup_le (fun u hu => ?_) ?_ : _ ≤ ψ.ker) (GlobalTheory.Mem.UnitIndex.ker_classHom_le E hx))
  · rw [← infPart_mul_finPart u]
    refine mul_mem (mem_of_pow E ψ.ker (Nat.card (Gab E Ω ⧸ U)) Nat.card_pos (fun y => ?_) (fun w hw => ?_) _ rfl) ?_
    · rw [MonoidHom.mem_ker, map_pow, pow_card_eq_one']
    · obtain ⟨j, c, hc, rfl⟩ := exists_conj (Ω := Ω) w hw
      rw [MonoidHom.mem_ker, hψU, art_sign_eq ha j c hc]
      exact hC c ⟨j, hc⟩
    · refine GlobalTheory.FrobDense.eq_one_of_local ψ hψ _ rfl fun v => ?_
      obtain ⟨A, hA⟩ := exists_isPlaceOver Ω v
      obtain ⟨σ, hσ, e⟩ := (ha.ine v A hA _).1 ⟨Units.map (GlobalTheory.Mem.LocTriv.ev v) (Units.map (finPart E) u), hu v, rfl⟩
      rw [hψU, ← e]
      exact hI A σ hσ
  · rintro _ ⟨k, rfl⟩
    rw [MonoidHom.mem_ker, hψU, art_diag ha]
    exact U.one_mem
end GlobalTheory.HilbertFromArtin
