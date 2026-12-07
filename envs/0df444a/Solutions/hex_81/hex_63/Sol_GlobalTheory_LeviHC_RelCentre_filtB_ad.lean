-- Prove2me | solution 1 for GlobalTheory.LeviHC.RelCentre.filtB_ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:09:34.951242+00:00
-- url     : https://prove2.me/submissions/62dbf094-6ac1-4030-b1e6-81a66fc38cb9

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_2a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeCentre
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_19.hex_7b.Thm_GlobalTheory_SmoothForms_filt_ad
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open Matrix GlobalTheory.SmoothForms
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.RelCentre
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {X : Fin n → Fin n → A}
namespace GlobalTheory.LeviHC.RelCentre
theorem _root_.solution (hX : Formalism.REAL.GlRel X) {B : Subalgebra ℂ A} (hB : ∀ b ∈ B, ∀ i j, X i j * b = b * X i j) (d : ℕ)
    (a c : Fin n) {y : A} (hy : y ∈ filt X d * Subalgebra.toSubmodule B) :
    X a c * y - y * X a c ∈ filt X d * Subalgebra.toSubmodule B := by
  refine Submodule.mul_induction_on hy (fun u hu v hv => ?_) fun x y hx hy => ?_
  · have e : X a c * (u * v) - u * v * X a c = (X a c * u - u * X a c) * v := by
      rw [sub_mul, mul_assoc u v, ← hB v hv, ← mul_assoc, ← mul_assoc]
    rw [e]
    exact Submodule.mul_mem_mul (filt_ad hX d a c hu) hv
  · have e : X a c * (x + y) - (x + y) * X a c = (X a c * x - x * X a c) + (X a c * y - y * X a c) := by
      rw [mul_add, add_mul]; abel
    rw [e]; exact add_mem hx hy
end GlobalTheory.LeviHC.RelCentre
