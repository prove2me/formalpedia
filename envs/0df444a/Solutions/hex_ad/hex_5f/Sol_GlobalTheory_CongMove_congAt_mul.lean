-- Prove2me | solution 1 for GlobalTheory.CongMove.congAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:44:55.767406+00:00
-- url     : https://prove2.me/submissions/22d367a8-a4b1-483d-a151-15e8d14492d6

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_11.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceMoveRationalFrame
import Theorems.hex_c9.hex_35.Thm_GlobalTheory_CongMove_intAtA_add
import Theorems.hex_60.hex_84.Thm_GlobalTheory_CongMove_intAtA_mul
import Theorems.hex_49.hex_b2.Thm_GlobalTheory_CongMove_intAtA_sum
import Theorems.hex_95.hex_4e.Thm_GlobalTheory_CongMove_intAtA_of_congAt
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongMove
open GlobalTheory.TwU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ} {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.CongMove
theorem _root_.solution (n : ℕ) {k k' : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)} (h : CongAt P n k) (h' : CongAt P n k') :
    CongAt P n (k * k') := by
  intro a b
  have hk' := intAtA_of_congAt n h'
  set K := (k : Matrix (Fin N) (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
  set K' := (k' : Matrix (Fin N) (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
  have e : ((k * k' : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) : Matrix (Fin N) (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) - 1 =
      (K - 1) * K' + (K' - 1) := by
    rw [Units.val_mul, Matrix.sub_mul, Matrix.one_mul]; abel
  rw [e, Matrix.add_apply, Matrix.mul_apply, mul_add, Finset.mul_sum]
  refine intAtA_add (intAtA_sum _ _ fun j _ => ?_) (h' a b)
  rw [← mul_assoc]
  exact intAtA_mul (h a j) (hk' j b)
end GlobalTheory.CongMove
