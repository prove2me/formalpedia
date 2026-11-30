-- Prove2me | solution 1 for GlobalTheory.TraceClasses.det_gramRat_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:27:17.117286+00:00
-- url     : https://prove2.me/submissions/2bea4180-68bd-4a95-9f02-8bec34889148

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_de.hex_16.Thm_GlobalTheory_TraceClasses_gram_tmul
import Theorems.hex_ee.hex_c6.Thm_GlobalTheory_TraceClasses_det_gram
import Theorems.hex_5a.hex_57.Thm_GlobalTheory_TraceClasses_det_gramRat_one_ne_zero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField GlobalTheory.HermLocal
open scoped TensorProduct Matrix ComplexConjugate
open GlobalTheory GlobalTheory.TraceClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (P : SelfRecip E r)
variable (B : Module.Basis (Fin r) E (Fld P)) (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k]
variable {B} {b : Module.Basis (Fin r) (maximalRealSubfield E) (plus P)} (hB : ∀ i, B i = b i)
include hB
namespace GlobalTheory.TraceClasses
theorem _root_.solution {t : plus P} (ht : t ≠ 0) : (gramRat P B t).det ≠ 0 := by
  intro h
  have h1 := det_gram P (maximalRealSubfield E) hB (1 ⊗ₜ t)
  have h2 : (gram P B (maximalRealSubfield E) (1 ⊗ₜ t)).det = (1 : (maximalRealSubfield E)) ⊗ₜ[(maximalRealSubfield E)] (gramRat P B t).det := by
    rw [gram_tmul]
    exact (RingHom.map_det (Algebra.TensorProduct.includeRight :
      E →ₐ[(maximalRealSubfield E)] (maximalRealSubfield E) ⊗[(maximalRealSubfield E)] E).toRingHom _).symm
  rw [h2, h, TensorProduct.tmul_zero] at h1
  refine IsUnit.ne_zero (IsUnit.mul ?_ ?_) h1.symm
  · exact ((ht.isUnit.map (Algebra.TensorProduct.includeRight :
      plus P →ₐ[(maximalRealSubfield E)] (maximalRealSubfield E) ⊗[(maximalRealSubfield E)] plus P)).map (Algebra.norm (maximalRealSubfield E))).map _
  · exact (det_gramRat_one_ne_zero P hB).isUnit.map (Algebra.TensorProduct.includeRight :
      E →ₐ[(maximalRealSubfield E)] (maximalRealSubfield E) ⊗[(maximalRealSubfield E)] E)
end GlobalTheory.TraceClasses
