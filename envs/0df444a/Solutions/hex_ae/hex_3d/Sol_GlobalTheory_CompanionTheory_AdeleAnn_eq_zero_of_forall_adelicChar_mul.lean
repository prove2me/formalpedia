-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdeleAnn.eq_zero_of_forall_adelicChar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:24.97755+00:00
-- url     : https://prove2.me/submissions/610fade4-7ed3-42ca-bf78-7cb526270891

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_ed.hex_19.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsInfiniteAdelicCharNeOne
import Definitions.hex_28.hex_3b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FactorialTendstoZero
import Definitions.hex_a2.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnitaryAnnihilator
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Theorems.hex_0a.hex_d7.Thm_GlobalTheory_CompanionTheory_AdeleAnn_exists_infiniteAdelicChar_ne_one
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_67.hex_8e.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_of_ne
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_1a.hex_65.Thm_GroundTheory_Global_finitePlaceIncl_apply
import Theorems.hex_89.hex_4c.Thm_GroundTheory_Global_infinitePlaceIncl_fst
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_9a.hex_86.Thm_GroundTheory_Global_localAdelicChar_apply
import Theorems.hex_2e.hex_d0.Thm_GroundTheory_Global_localAdelicChar_ne_one
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_fa.hex_db.Thm_P2M_GroundTheory_Global_infiniteAdelicChar_apply__5e4b54b2c0db
import Theorems.hex_86.hex_00.Thm_UpperTheory_Reformulated_B_Rd3_exists_infiniteAdelicChar_ne_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd



set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdeleAnn
open GroundTheory.Global
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.AdeleAnn
theorem _root_.solution {y : AdeleRing (𝓞 F) F}
    (h : ∀ z, adelicChar F (y * z) = 1) : y = 0 := by
  classical
  refine Prod.ext (α := InfiniteAdeleRing F) (β := FiniteAdeleRing (𝓞 F) F) ?_ ?_
  · funext w
    by_contra hw
    have hw' : y.1 w ≠ 0 := hw
    obtain ⟨z, hz⟩ := exists_infiniteAdelicChar_ne_one w
    apply hz
    rw [infiniteAdelicChar_apply', ← h (infinitePlaceIncl w ((y.1 w)⁻¹ * z))]
    congr 1
    refine Prod.ext (α := InfiniteAdeleRing F) (β := FiniteAdeleRing (𝓞 F) F) ?_ ?_
    · funext u
      change (infinitePlaceIncl w z).1 u = y.1 u * (infinitePlaceIncl w ((y.1 w)⁻¹ * z)).1 u
      rw [infinitePlaceIncl_fst, infinitePlaceIncl_fst]
      by_cases hu : u = w
      · subst hu
        rw [Pi.single_eq_same, Pi.single_eq_same, mul_inv_cancel_left₀ hw']
      · rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hu, mul_zero]
    · rw [adeleRing_mul_snd, infinitePlaceIncl_snd, infinitePlaceIncl_snd, mul_zero]
  · refine Subtype.ext (funext fun v => ?_)
    by_contra hv
    have hv' : y.2 v ≠ 0 := hv
    apply localAdelicChar_ne_one (K := F) v
    refine DFunLike.ext _ _ fun z => ?_
    rw [AddChar.one_apply, localAdelicChar_apply, ← h (finitePlaceIncl v ((y.2 v)⁻¹ * z))]
    congr 1
    refine Prod.ext (α := InfiniteAdeleRing F) (β := FiniteAdeleRing (𝓞 F) F) ?_ ?_
    · rw [adeleRing_mul_fst, finitePlaceIncl_apply, finitePlaceIncl_apply, finiteAdeleInr_fst,
        finiteAdeleInr_fst, mul_zero]
    · refine Subtype.ext (funext fun u => ?_)
      change finiteAdeleSingleAdd v z u = y.2 u * finiteAdeleSingleAdd v ((y.2 v)⁻¹ * z) u
      by_cases hu : u = v
      · subst hu
        rw [finiteAdeleSingleAdd_apply_self, finiteAdeleSingleAdd_apply_self,
          mul_inv_cancel_left₀ hv']
      · rw [finiteAdeleSingleAdd_apply_of_ne hu, finiteAdeleSingleAdd_apply_of_ne hu, mul_zero]
end GlobalTheory.CompanionTheory.AdeleAnn
