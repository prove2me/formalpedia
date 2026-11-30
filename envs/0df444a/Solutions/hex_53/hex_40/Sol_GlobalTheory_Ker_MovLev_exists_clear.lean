-- Prove2me | solution 1 for GlobalTheory.Ker.MovLev.exists_clear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:00:43.894135+00:00
-- url     : https://prove2.me/submissions/b63cb469-30c6-4c99-b92a-d5e88a17aa97

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCommonSmulMem
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Theorems.hex_82.hex_55.Thm_GlobalTheory_Ker_MovLev_mul_at
import Theorems.hex_0c.hex_ab.Thm_GlobalTheory_Ker_MovLev_val_coe
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Ker_MovLev_coe_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.MovLev
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.AdLat.Translate
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (Af singleV)
open scoped TensorProduct Matrix Classical
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.Ker.MovLev
theorem _root_.solution (P : Submonoid (𝓞 F)) (a : FiniteAdeleRing (𝓞 F) F)
    (h : ∀ v, a v ∈ v.adicCompletionIntegers F ∨ ∃ s ∈ P, s ∈ v.asIdeal) :
    ∃ s ∈ P, ∀ v, (algebraMap F (Af F) (s : F) * a) v ∈ v.adicCompletionIntegers F := by
  have h1 : ∀ v, ∃ s ∈ P, (algebraMap F (Af F) (s : F) * a) v ∈ v.adicCompletionIntegers F := by
    intro v
    rcases h v with h | ⟨s, hs, hv⟩
    · exact ⟨1, one_mem _, mul_mem (coe_int 1 v) h⟩
    · by_cases h0 : Valued.v (a v) = 0
      · refine ⟨1, one_mem _, mul_mem (coe_int 1 v) ?_⟩
        exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h0.le.trans zero_le_one)
      · obtain ⟨n, hn⟩ := exists_pow_lt₀ ((v.intValuation_lt_one_iff_mem s).2 hv) (Units.mk0 _ h0)⁻¹
        refine ⟨s ^ n, pow_mem hs n, ?_⟩
        rw [HeightOneSpectrum.mem_adicCompletionIntegers, mul_at, map_mul, val_coe, map_pow]
        rw [Units.val_inv_eq_inv_val, Units.val_mk0] at hn
        exact (mul_le_mul_left hn.le _).trans (inv_mul_cancel₀ h0).le
  choose s hs hv using h1
  have hfin : {v | a v ∉ v.adicCompletionIntegers F}.Finite := Filter.eventually_cofinite.1 a.2
  refine ⟨∏ w ∈ hfin.toFinset, s w, prod_mem fun w _ => hs w, fun v => ?_⟩
  by_cases hw : v ∈ hfin.toFinset
  · rw [← Finset.prod_erase_mul _ _ hw]
    change (algebraMap F (Af F) (algebraMap (𝓞 F) F _) * a) v ∈ _
    rw [map_mul, map_mul, mul_assoc]
    exact mul_mem (coe_int _ v) (hv v)
  · exact mul_mem (coe_int _ v) (not_not.1 fun h => hw (hfin.mem_toFinset.2 h))
end GlobalTheory.Ker.MovLev
