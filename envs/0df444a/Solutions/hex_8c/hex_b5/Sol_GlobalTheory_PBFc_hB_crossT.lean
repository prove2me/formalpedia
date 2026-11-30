-- Prove2me | solution 1 for GlobalTheory.PBFc.hB_crossT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:10:48.950258+00:00
-- url     : https://prove2.me/submissions/3e884731-4140-4a96-87c3-30463f594a7a

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_a7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRule
import Theorems.hex_66.hex_ec.Thm_GlobalTheory_PBFc_vertS_hface
import Theorems.hex_d7.hex_37.Thm_GlobalTheory_PBFc_evD_crossT
import Theorems.hex_06.hex_17.Thm_GlobalTheory_EtC_CupSpec_sg_add
import Theorems.hex_c5.hex_b1.Thm_GlobalTheory_EtC_CupSpec_sg_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
open GlobalTheory GlobalTheory.PBFc
variable {R : Type} [CommRing R]
variable {E : Spc} {N : ℕ} (V : E ⟶ ofCat (glCat N)) {B : Spc} (ℓ : twX E V ⟶ (Functor.const SimplexCategoryᵒᵖ).obj B)
  {I J K : Cx R} (μ : Pair I J K) {n m k : ℤ} (hk : n + m = k) (α : Cochain ((chains R).obj E) I n)
  (z : Cochain ((chains R).obj B) J m)
namespace GlobalTheory.PBFc
theorem _root_.solution (w : ℤ) (a b : ℕ) (U : Scheme.{0}) (y : BSx (twX E V) a b U) :
    hB (crossT V ℓ μ hk α z) w a b U y = sg (m * a + m) • bisimplexFunctionBoundaryFirst (xv μ α z w) a b (baseS V y) (vertS V ℓ y) := by
  cases a with
  | zero => rw [hB, bisimplexFunctionBoundaryFirst, smul_zero]
  | succ a =>
    rw [hB, bisimplexFunctionBoundaryFirst, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evD_crossT, vertS_hface, smul_comm]
    congr 1
    rw [show m * ((a + 1 : ℕ) : ℤ) + m = m * a + (m + m) by push_cast; ring, sg_add, sg_add, sg_sq, mul_one]
end GlobalTheory.PBFc
