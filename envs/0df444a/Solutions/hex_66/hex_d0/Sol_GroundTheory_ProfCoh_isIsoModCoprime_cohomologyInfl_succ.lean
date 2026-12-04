-- Prove2me | solution 1 for GroundTheory.ProfCoh.isIsoModCoprime_cohomologyInfl_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:08:39.264284+00:00
-- url     : https://prove2.me/submissions/8a41717a-eb47-4b75-8e15-b65b1e9874ad

import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_c9.hex_94.Def_GroundTheory_ProfiniteCohomology_KummerBasic
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_80.hex_69.Thm_GroundTheory_ProfCoh_cohomologyMap_nsmul_id_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_f5.hex_d4.Thm_GroundTheory_ProfCoh_subsingleton_cohomology_one_galUnits
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_33.hex_0b.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__5de6903b6f2d
import Theorems.hex_cd.hex_78.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__bae5173fa4e3
import Theorems.hex_f7.hex_89.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__fb61531df879
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Mathlib
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Definitions.hex_6f.hex_c1.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_HighInfl
import Theorems.hex_06.hex_15.Thm_GroundTheory_ProfCoh_IsIsoModCoprime_of_bijective
import Theorems.hex_f8.hex_cc.Thm_GroundTheory_ProfCoh_IsIsoModCoprime_of_comp_surjective
import Theorems.hex_da.hex_ea.Thm_GroundTheory_ProfCoh_IsIsoModCoprime_congr
import Theorems.hex_75.hex_76.Thm_GroundTheory_ProfCoh_isIsoModCoprime_cohomologyMap_of_injective
import Theorems.hex_10.hex_fc.Thm_GroundTheory_ProfCoh_coindInvQuotToInvariants_injective
import Theorems.hex_9f.hex_e9.Thm_GroundTheory_ProfCoh_exists_coindInvQuotToInvariants_eq
import Theorems.hex_6a.hex_cb.Thm_P2M_GroundTheory_ProfCoh_cohomologyInfl___coindInvQuot_c2ddd74ba51f
import Theorems.hex_b5.hex_39.Thm_GroundTheory_ProfCoh_coindShortComplex_shortExact
import Theorems.hex_a1.hex_1d.Thm_GroundTheory_ProfCoh_isZero_cohomology_discreteCoind
import Theorems.hex_bd.hex_13.Thm_GroundTheory_ProfCoh_isZero_cohomology_quotientToInvariants_discreteCoind
import Theorems.hex_fb.hex_e3.Thm_P2M_GroundTheory_ProfCoh_isIso___of_isZero_5ab139153291


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (ℓ n : ℕ)
    (h1 : ∀ y : cohomology (Rep.res N.subtype A) 1, ∃ m : ℕ, m.Coprime ℓ ∧ m • y = 0)
    (hC : IsIsoModCoprime ℓ (cohomologyInfl (coindCokernel A) N (n + 1)).hom.toAddMonoidHom) :
    IsIsoModCoprime ℓ (cohomologyInfl A N (n + 1 + 1)).hom.toAddMonoidHom := by
  have hT := coindInvQuotShortComplex_shortExact A N
  have hX := coindShortComplex_shortExact A
  have hδT := isIso_δ_of_isZero hT n
    (isZero_cohomology_quotientToInvariants_discreteCoind (k := k) A N n)
    (isZero_cohomology_quotientToInvariants_discreteCoind (k := k) A N (n + 1))
  have hδX := isIso_δ_of_isZero hX n (isZero_cohomology_discreteCoind k G A n)
    (isZero_cohomology_discreteCoind k G A (n + 1))
  have hι := isIsoModCoprime_cohomologyMap_of_injective (coindInvQuotToInvariants A N)
    (coindInvQuotToInvariants_injective A N) ℓ (exists_coindInvQuotToInvariants_eq A N ℓ h1)
    (j := n + 1) (by omega)
  have hbij : Function.Bijective (δ hX (n + 1) (n + 1 + 1) rfl).hom :=
    ⟨(ModuleCat.mono_iff_injective _).1 inferInstance, (ModuleCat.epi_iff_surjective _).1 inferInstance⟩
  have hsurj : Function.Surjective (δ hT (n + 1) (n + 1 + 1) rfl).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hcomp := (IsIsoModCoprime.of_bijective (ℓ := ℓ)
    (f := (δ hX (n + 1) (n + 1 + 1) rfl).hom.toAddMonoidHom) hbij).comp (hC.comp hι)
  refine IsIsoModCoprime.of_comp_surjective
    (e := (δ hT (n + 1) (n + 1 + 1) rfl).hom.toAddMonoidHom) (hcomp.congr fun x => ?_) hsurj
  exact (cohomologyInfl_δ_coindInvQuot A N (n + 1) (n + 1 + 1) rfl x).symm
end GroundTheory.ProfCoh
