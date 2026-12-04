-- Prove2me | solution 1 for GlobalTheory.SphScalar.fixS_simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:42:21.161594+00:00
-- url     : https://prove2.me/submissions/a323d801-c613-49f8-9708-8df60414bf9e

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeCombinationsCommuteFixedVectorsStatement
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_98.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTranslatesEqDoubleCosetAverageStatement
import Definitions.hex_a9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankLeAleph0SmoothIrreducibleUnitaryAdelicStatement
import Definitions.hex_d2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeScalarOnSphericalVectors
import Theorems.hex_1f.hex_6a.Thm_GlobalTheory_SphScalar_avg
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
open GlobalTheory GlobalTheory.SphScalar
open GlobalTheory.SphLabelOps
variable {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M]
namespace GlobalTheory.SphScalar
theorem _root_.solution (ρ : G →* Module.End ℂ M) (S : Submodule ℂ M) (hS : ∀ g, ∀ x ∈ S, ρ g x ∈ S)
    (hirr : ∀ S' : Submodule ℂ M, S' ≤ S → (∀ g, ∀ x ∈ S', ρ g x ∈ S') → S' = ⊥ ∨ S' = S)
    (K : Subgroup G) (Loc Away : Set G) (hdec : ∀ g, ∃ a ∈ Loc, ∃ b ∈ Away, g = a * b)
    (R : G → Finset G) (hR : ∀ a ∈ Loc, Reps K a (R a))
    (W : Submodule ℂ M) (hW : W ≤ fixS ρ S K) (hW0 : W ≠ ⊥)
    (hWR : ∀ a ∈ Loc, ∀ x ∈ W, ∑ γ ∈ R a, ρ γ x ∈ W)
    (hWb : ∀ b ∈ Away, ∀ x ∈ W, ρ b x ∈ W) : W = fixS ρ S K := by
  obtain ⟨w0, hw0W, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  refine le_antisymm hW fun m hm => ?_
  set O : Submodule ℂ M := Submodule.span ℂ (Set.range fun g => ρ g w0) with hOdef
  have hOS : O ≤ S := Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hS g w0 (hW hw0W).1)
  have hOst : ∀ g, ∀ x ∈ O, ρ g x ∈ O := by
    intro g x hx
    have : O.map (ρ g) ≤ O := by
      rw [hOdef, Submodule.map_span_le]
      rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨g * h, by show ρ (g * h) w0 = ρ g (ρ h w0); rw [map_mul, Module.End.mul_apply]⟩
    exact this (Submodule.mem_map_of_mem hx)
  have hO : O = S := by
    rcases hirr O hOS hOst with h | h
    · exfalso
      apply hw0
      have : w0 ∈ O := Submodule.subset_span ⟨1, by show ρ 1 w0 = w0; rw [map_one, Module.End.one_apply]⟩
      rw [h] at this
      exact (Submodule.mem_bot ℂ).1 this
    · exact h
  have hmO : m ∈ O := hO ▸ hm.1
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmO
  choose! aa haa bb hbb hab using hdec
  have key : m = ∑ g ∈ c.support, ρ (aa g) (c g • ρ (bb g) w0) := by
    rw [← hc, Finsupp.sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, ← Module.End.mul_apply, ← map_mul, ← hab g]
  have hwW : ∀ g, c g • ρ (bb g) w0 ∈ W := fun g => W.smul_mem _ (hWb _ (hbb g) _ hw0W)
  have hwK : ∀ g ∈ c.support, ∀ k ∈ K, ρ k (c g • ρ (bb g) w0) = c g • ρ (bb g) w0 := fun g _ k hk =>
    (hW (hwW g)).2 k hk
  have hmK : ∀ k ∈ K, ρ k (∑ g ∈ c.support, ρ (aa g) (c g • ρ (bb g) w0)) =
      ∑ g ∈ c.support, ρ (aa g) (c g • ρ (bb g) w0) := by
    rw [← key]; exact hm.2
  have e := avg ρ K c.support aa (fun g => R (aa g)) (fun g => c g • ρ (bb g) w0) (fun g _ => hR _ (haa g)) hwK hmK
  rw [key, e]
  exact W.sum_mem fun g _ => W.smul_mem _ (hWR _ (haa g) _ (hwW g))
end GlobalTheory.SphScalar
