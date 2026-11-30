-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.measurable_awayFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:04.294822+00:00
-- url     : https://prove2.me/submissions/dd9ed4c2-079f-454f-a22c-478ea63080a9

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Theorems.hex_13.hex_f2.Thm_GroundTheory_Automorphic_GodementSection_isOpen_awayIntegral
import Theorems.hex_50.hex_1b.Thm_GroundTheory_Automorphic_GodementSection_continuous_awayPart
import Theorems.hex_92.hex_01.Thm_GroundTheory_Automorphic_GodementSection_continuous_finMod
import Theorems.hex_02.hex_95.Thm_GroundTheory_Automorphic_GodementSection_finMod_eq
import Theorems.hex_85.hex_ec.Thm_GroundTheory_Automorphic_GodementSection_finMod_pos
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_98.hex_aa.Thm_GroundTheory_Global_IdeleGroup_continuous_ofFinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution (μ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) (z : ℂ) :
    Measurable (awayFactor μ S z) := by
  have hA : MeasurableSet {b : (FiniteAdeleRing (𝓞 K) K)ˣ |
      (b : FiniteAdeleRing (𝓞 K) K) ∈ awayIntegral S} :=
    ((isOpen_awayIntegral S).preimage Units.continuous_val).measurableSet
  have hc1 : Continuous fun b : (FiniteAdeleRing (𝓞 K) K)ˣ ↦
      (μ.toIdele (ofFinite (awayPart S b)) : ℂ) :=
    continuous_subtype_val.comp (μ.continuous_toIdele.comp (continuous_ofFinite.comp
      (continuous_awayPart S)))
  have hc2 : Continuous fun b : (FiniteAdeleRing (𝓞 K) K)ˣ ↦
      ((finiteModule (ofFinite (awayPart S b)) : ℝ) : ℂ) ^ z := by
    have h : (fun b : (FiniteAdeleRing (𝓞 K) K)ˣ ↦ finiteModule (ofFinite (awayPart S b))) =
        fun b ↦ finMod (awayPart S b) := funext fun b ↦ (finMod_eq _).symm
    rw [show (fun b : (FiniteAdeleRing (𝓞 K) K)ˣ ↦
        ((finiteModule (ofFinite (awayPart S b)) : ℝ) : ℂ) ^ z) =
        fun b ↦ ((finMod (awayPart S b) : ℝ) : ℂ) ^ z from funext fun b ↦ by rw [← finMod_eq]]
    exact (Complex.continuous_ofReal.comp (continuous_finMod.comp (continuous_awayPart S))).cpow
      continuous_const fun b ↦ Complex.ofReal_mem_slitPlane.2 (finMod_pos _)
  unfold awayFactor
  exact ((Measurable.ite hA measurable_const measurable_const).mul hc1.measurable).mul hc2.measurable
end GroundTheory.Automorphic.GodementSection
