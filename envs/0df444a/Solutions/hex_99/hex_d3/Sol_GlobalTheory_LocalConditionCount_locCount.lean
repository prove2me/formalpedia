-- Prove2me | solution 1 for GlobalTheory.LocalConditionCount.locCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:16:25.779866+00:00
-- url     : https://prove2.me/submissions/55d37a6f-e1bc-400f-a2c3-fdb4781c72c4

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ea.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteContinuousCocyclesLocalGaloisRep
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastPowNeZero
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalGaloisRepInvariantsFromFractionRing
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_82.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisEmbeddingCount
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralNormLe
import Definitions.hex_ac.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountOfSetup
import Theorems.hex_4d.hex_ea.Thm_GlobalTheory_LocalConditionCount_card_local
import Theorems.hex_3a.hex_9b.Thm_GlobalTheory_LocalConditionCount_continuous_Tgl
import Theorems.hex_a2.hex_52.Thm_GlobalTheory_LocalConditionCount_noInv
import Theorems.hex_b1.hex_30.Thm_GlobalTheory_LocalConditionCount_sum_h1fDim
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8b.hex_38.Thm_GlobalTheory_BKDimNoInv_localGaloisRep_invariants_from_fractionRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.LocalConditionCount
namespace GlobalTheory.LocalConditionCount
theorem _root_.solution : LocalFiniteness → LocalTateDuality → LocalEulerChar → Gen.ArchimedeanSignatureMatching → ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X) (i : X.Tw) (s : X.Sig i) (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Algebra (X.O0 i) Λ] (κ : GE N →* Λˣ) (Q : Finset (PlE D.host)), Setup bkP i s κ Q → LocCount bkP i s κ := by
  intro _ _ _ h4 D N X bkP i s Λ _ _ _ κ Q ⟨hG, hloc, hfin, _, _, hκ, _⟩ K _ _ _ _ hK
  classical
  obtain ⟨I, hI, ⟨eK⟩⟩ := isSimpleModule_iff_quot_maximal.1 hK
  obtain rfl := IsLocalRing.eq_maximalIdeal hI
  have hkill : ∀ a ∈ IsLocalRing.maximalIdeal (X.O0 i), ∀ b : K, algebraMap (X.O0 i) Λ a • b = 0 := fun a ha b => by
    apply eK.injective
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (eK b)
    rw [map_smul, map_zero, ← hc]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right c _ (map_nonunit _ a ha))
  haveI := X.twistBaseCoefficientRing_residueField_finite i
  haveI : Finite (IsLocalRing.ResidueField Λ) := IsLocalRing.ResidueField.finite_of_finite (R := X.O0 i) inferInstance
  haveI : Finite K := Finite.of_injective (β := IsLocalRing.ResidueField Λ) eK eK.injective
  haveI : Finite (placesOver D.host.E (X.l i)) := ((X.S0 i).finite_toSet.subset (X.twistExcludedPlaces_contains_residueChar i)).to_subtype
  letI : Fintype (placesOver D.host.E (X.l i)) := Fintype.ofFinite _
  rw [← finprod_set_coe_eq_finprod_mem, ← finprod_set_coe_eq_finprod_mem, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, ← sum_h1fDim bkP i s hG, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [bkOn, dif_pos u.2]
  refine card_local (bkP.br i u.1 u.2) (X.twistBaseCoefficientRing_isAdic i) h4.2.2.2.1 (D.loc (X.l i)) ((Tgl i s).comp (DecV N u.1).subtype)
    ((continuous_Tgl i s).comp continuous_subtype_val)
    (GlobalTheory.BKDimNoInv.localGaloisRep_invariants_from_fractionRing _ _ (noInv bkP i s hG.1 u.1)) hkill _ fun g x a => ?_
  have := hκ u.1 u.2 _ (N.plOm.2 u.1) g.1 g.2
  change ((κ g.1 : Λˣ) : Λ) • (_ : K) = _
  rw [this, Units.val_one, one_smul]
  rfl
end GlobalTheory.LocalConditionCount
