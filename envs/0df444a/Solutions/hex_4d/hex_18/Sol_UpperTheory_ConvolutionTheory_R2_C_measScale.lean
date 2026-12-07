-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.C.measScale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:15:55.557941+00:00
-- url     : https://prove2.me/submissions/bb175605-17b4-4568-b23a-5f7261045c1c

import Definitions.hex_53.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_NApply
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_cc.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_MeasScale
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_04.hex_6d.Thm_GroundTheory_Automorphic_GJGlobal_Modulus_map_vecMul_diagonal
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.C
namespace UpperTheory.ConvolutionTheory.R2.C
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] (a : (A F)ˣ) (f : V4 F → ℂ), ∫ v, f (fun i => (a : A F) * v i) ∂(adeleMeasurePi F) = (((ab a)⁻¹ ^ 4 : ℝ) : ℂ) * ∫ v, f v ∂(adeleMeasurePi F) := by
  intro F _ _ a f
  have hpos : 0 ≤ ((IdeleGroup.ideleModule F a : ℝ))⁻¹ := inv_nonneg.mpr (IdeleGroup.ideleModule F a).2.le
  have hmap := GroundTheory.Automorphic.GJGlobal.Modulus.map_vecMul_diagonal (K := F) (n := 4) (fun _ => a)
  have hf : (fun x : V4 F => x ᵥ* Matrix.diagonal (fun _ : Fin 4 => ((a : (A F)ˣ) : A F))) =
      fun x i => (a : A F) * x i := by
    funext x i
    rw [vecMul_diagonal, mul_comm]
  let e : V4 F ≃ᵐ V4 F := MeasurableEquiv.piCongrRight fun _ => (Homeomorph.smul a).toMeasurableEquiv
  have he : (e : V4 F → V4 F) = fun x i => (a : A F) * x i := rfl
  have h1 : ∫ v, f (fun i => (a : A F) * v i) ∂(adeleMeasurePi F) =
      ∫ v, f v ∂((adeleMeasurePi F).map (fun x : V4 F => fun i => (a : A F) * x i)) := by
    rw [← he]
    exact (e.measurableEmbedding.integral_map f).symm
  rw [h1, ← hf, hmap, integral_smul_measure, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hpos, ENNReal.toReal_ofReal (pow_nonneg hpos 4), Complex.real_smul]
  rfl
end UpperTheory.ConvolutionTheory.R2.C
