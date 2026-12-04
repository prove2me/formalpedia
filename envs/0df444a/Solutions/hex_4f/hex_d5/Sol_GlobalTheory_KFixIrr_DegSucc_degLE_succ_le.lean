-- Prove2me | solution 1 for GlobalTheory.KFixIrr.DegSucc.degLE_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:40:03.092266+00:00
-- url     : https://prove2.me/submissions/10ba42be-fa4e-40e6-b7e0-f451bb1a0807

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeSuccSpanMultiplication
import Theorems.hex_a4.hex_40.Thm_GlobalTheory_KFixIrr_DegSucc_monomial_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.DegSucc
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}
namespace GlobalTheory.KFixIrr.DegSucc
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ} (k : ℕ),
    GlobalTheory.KFixIrr.degLE ι P Q R S (k + 1) ≤ GlobalTheory.KFixIrr.degLE ι P Q R S k ⊔ Submodule.span ℂ
      {T' | ∃ (w : ι) (l : Formalism.BasicNotions.TH.Ln P Q R S), ∃ T ∈ GlobalTheory.KFixIrr.degLE ι P Q R S k,
        T' = GlobalTheory.RealLift.atPl (V := fun _ : ι => Formalism.BasicNotions.TH.Pol P Q R S) w
          (LinearMap.mulLeft ℂ (MvPolynomial.X l : Formalism.BasicNotions.TH.Pol P Q R S)) T} := by
  intro ι _ _ P Q R S k
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, hf, rfl⟩
  have hf' : PiTensorProduct.tprod ℂ f = PiTensorProduct.tprod ℂ
      (fun w => ∑ s ∈ (f w).support, (monomial s (coeff s (f w)) : Formalism.BasicNotions.TH.Pol P Q R S)) := by
    congr 1; funext w; exact (f w).as_sum
  rw [SetLike.mem_coe, hf', MultilinearMap.map_sum_finset]
  refine Submodule.sum_mem _ fun r hr => ?_
  rw [Fintype.mem_piFinset] at hr
  apply monomial_mem k r (fun w => coeff (r w) (f w))
  exact le_trans (Finset.sum_le_sum fun w _ => le_totalDegree (hr w)) hf
end GlobalTheory.KFixIrr.DegSucc
