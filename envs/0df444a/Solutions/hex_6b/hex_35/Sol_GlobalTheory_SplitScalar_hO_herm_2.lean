-- Prove2me | solution 2 for GlobalTheory.SplitScalar.hO_herm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T01:44:21.230396+00:00
-- url     : https://prove2.me/submissions/e26eb64d-528f-4909-ab5d-0a9051b83466

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitScalar
open GlobalTheory.LatVac GlobalTheory.DualPairCheck
variable {D : D7}

theorem solution (S T : HSp D) (x y : WO S T) : cA D (hO S T x y) = hO S T y x := by
  have hσs : ∀ e : D.host.E, D.sp.cm.sig e = star e := fun e => rfl
  have hstar : ∀ (W : HSp D) (i j : Fin W.rank), star (W.gram i j) = W.gram j i := by
    intro W i j; exact LinearMap.isSymm_def.1 W.herm (W.frame i) (W.frame j)
  have hG : ∀ (W : HSp D), W.gramᴴ = W.gram := by
    intro W; ext i j; rw [Matrix.conjTranspose_apply, hstar]
  have hinv : ∀ (W : HSp D) (i j : Fin W.rank), star (W.gram⁻¹ i j) = W.gram⁻¹ j i := by
    intro W i j
    have h : (W.gram⁻¹)ᴴ = W.gram⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hG]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h j) i
  have hinc : ∀ e, cA D (incA D e) = incA D (star e) := by
    intro e; simp [cA, incA, sigR, inclR, hσs]
  have hinv2 : ∀ z, cA D (cA D z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r e => simp [cA, sigR, hσs]
    | add x y hx hy => simp only [map_add, hx, hy]
  have e1 : cA D (hO S T x y) =
      ∑ a, ∑ b, ∑ c, ∑ d, incA D (S.gram⁻¹ b a) * y c b * incA D (T.gram d c) * cA D (x d a) := by
    simp only [hO, map_sum, map_mul, hinc, hinv2, hinv, hstar]
  rw [e1, hO, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
  ring

