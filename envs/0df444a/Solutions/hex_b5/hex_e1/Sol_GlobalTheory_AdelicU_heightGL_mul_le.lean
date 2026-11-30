-- Prove2me | solution 1 for GlobalTheory.AdelicU.heightGL_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:24:41.635558+00:00
-- url     : https://prove2.me/submissions/1904daba-45e2-4c8e-8183-a22d41e90318

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_bc.hex_a6.Thm_GlobalTheory_AdelicU_htOf_mul_le
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_AdelicU_normFin_mul_le
import Theorems.hex_7b.hex_84.Thm_GlobalTheory_AdelicU_normInf_mul_le
import Theorems.hex_5f.hex_75.Thm_GlobalTheory_AdelicU_finite_mulSupport_htFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.AdelicU
theorem _root_.solution (g h : GL n (AF F ⊗[F] E)) : heightGL F (g * h) ≤ heightGL F g * heightGL F h := by
  have hN : ∀ w, htInf F w (bc (compInf F E w) (g * h)) ≤
      htInf F w (bc (compInf F E w) g) * htInf F w (bc (compInf F E w) h) := fun w => by
    rw [map_mul]
    exact htOf_mul_le (normInf_mul_le F w) _ _
  have hM : ∀ v, htFin F v (bc (compFin F E v) (g * h)) ≤
      htFin F v (bc (compFin F E v) g) * htFin F v (bc (compFin F E v) h) := fun v => by
    rw [map_mul]
    exact htOf_mul_le (normFin_mul_le F v) _ _
  have fg := finite_mulSupport_htFin F (g * h)
  have fg1 := finite_mulSupport_htFin F g
  have fh1 := finite_mulSupport_htFin F h
  have e1 : (∏ w, htInf F w (bc (compInf F E w) (g * h))) ≤
      (∏ w, htInf F w (bc (compInf F E w) g)) * ∏ w, htInf F w (bc (compInf F E w) h) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun w _ => hN w
  have e2 : (∏ᶠ v, htFin F v (bc (compFin F E v) (g * h))) ≤
      (∏ᶠ v, htFin F v (bc (compFin F E v) g)) * ∏ᶠ v, htFin F v (bc (compFin F E v) h) := by
    rw [← finprod_mul_distrib fg1 fh1]
    exact finprod_le_finprod fg (fun _ => zero_le) ((fg1.union fh1).subset (Function.mulSupport_mul _ _)) hM
  unfold heightGL
  calc _ ≤ _ := mul_le_mul' e1 e2
    _ = _ := mul_mul_mul_comm _ _ _ _
end GlobalTheory.AdelicU
