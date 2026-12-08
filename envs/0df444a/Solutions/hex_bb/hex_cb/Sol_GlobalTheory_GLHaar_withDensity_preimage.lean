-- Prove2me | solution 1 for GlobalTheory.GLHaar.withDensity_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:58:55.181349+00:00
-- url     : https://prove2.me/submissions/dfa17896-e789-44ad-8e28-918c21c7345b

import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarGLRealPointsDensityDetInv
import Theorems.hex_2b.hex_e9.Thm_GlobalTheory_GLHaar_lmul_jG_inv
import Theorems.hex_06.hex_b0.Thm_GlobalTheory_GLHaar_lmul_inv_jG
import Theorems.hex_54.hex_4d.Thm_GlobalTheory_GLHaar_dL_jG_ne
import Theorems.hex_1a.hex_7f.Thm_GlobalTheory_GLHaar_ofReal_mul_rho
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.GLHaar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
open scoped ENNReal NNReal
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [MeasurableSpace (glG E a)] [BorelSpace (glG E a)] (ν : Measure (Lie E a)) [hν : ν.IsAddHaarMeasure]
namespace GlobalTheory.GLHaar
theorem _root_.solution (g : glG E a) {A : Set (Lie E a)} (hA : MeasurableSet A) :
    ν.withDensity rho (lmul (jG g) ⁻¹' A) = ν.withDensity rho A := by
  set L := lmul (jG g)
  have hsurj : L '' (L ⁻¹' A) = A := Set.image_preimage_eq A (fun x => ⟨lmul (jG g⁻¹) x, lmul_jG_inv g x⟩)
  have hinj : Function.Injective L := fun x y h => by
    rw [← lmul_inv_jG g x, ← lmul_inv_jG g y]
    exact congrArg _ h
  have hS : MeasurableSet (L ⁻¹' A) := hA.preimage L.continuous.measurable
  rw [withDensity_apply _ hA, withDensity_apply _ hS]
  conv_rhs => rw [← hsurj]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul ν hS (fun x _ => L.hasFDerivAt.hasFDerivWithinAt)
    hinj.injOn]
  refine setLIntegral_congr_fun hS (fun x _ => ?_)
  exact (ofReal_mul_rho (jG g) x (dL_jG_ne g)).symm
end GlobalTheory.GLHaar
