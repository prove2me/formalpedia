-- Prove2me | solution 1 for GlobalTheory.PlaceModel.symplO_skew
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T02:44:23.598073+00:00
-- url     : https://prove2.me/submissions/814cc14c-74b7-4a49-b5fe-c7f32d8915b0

import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_57.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LinearIndependentWave
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemHermitianStandardLatticeIffPairingIntegral
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Mathlib
import Mathlib.Tactic
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_db.hex_70.Thm_GlobalTheory_DualPairCheck_gram_star
import Theorems.hex_2c.hex_eb.Thm_GlobalTheory_DualPairCheck_star_purely_imaginary_eq_neg
import Theorems.hex_ce.hex_5d.Thm_GlobalTheory_DualPairCheck_trace_cA
import Theorems.hex_ae.hex_94.Thm_GlobalTheory_LatVac_gram_star
import Theorems.hex_21.hex_4d.Thm_GlobalTheory_WeilUnramifiedCompare_hT_coord
import Theorems.hex_4a.hex_69.Thm_GlobalTheory_WeilUnramifiedCompare_intAf_mul
import Theorems.hex_0b.hex_6f.Thm_GlobalTheory_WeilUnramifiedCompare_mem_hermitianStandardLattice_iff_pairing_integral
set_option maxHeartbeats 1000000

section
open GlobalTheory.PlaceModel Formalism.IndefR.Datum Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem aux_gram_herm {D : D7} (S : HSp D) (a b : Fin S.rank) :
    star (S.gram a b) = S.gram b a := by
  show star (S.hT (S.frame a) (S.frame b)) = S.hT (S.frame b) (S.frame a)
  exact S.herm.eq _ _

theorem aux_ginv {D : D7} (S : HSp D) (a b : Fin S.rank) :
    star (S.gram⁻¹ a b) = S.gram⁻¹ b a := by
  have h : S.gram.conjTranspose = S.gram := by
    ext i j; rw [Matrix.conjTranspose_apply]; exact aux_gram_herm S j i
  have h2 : (S.gram⁻¹).conjTranspose = S.gram⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, h]
  have := congrFun (congrFun h2 b) a
  rwa [Matrix.conjTranspose_apply] at this

theorem aux_cc {D : D7} (z : AE D) : cA D (cA D z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a e =>
    show a ⊗ₜ[D.host.F] (star (star e)) = a ⊗ₜ[D.host.F] e
    rw [star_star]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem aux_cinc {D : D7} (x : D.host.E) : cA D (incA D x) = incA D (star x) := rfl

theorem aux_hO_herm {D : D7} (S T : HSp D) (x y : WO S T) : cA D (hO S T x y) = hO S T y x := by
  letI := D.host.cmStar
  unfold hO
  simp only [map_sum, map_mul, aux_cc, aux_cinc, aux_ginv]
  have g : ∀ c d, star (T.gram c d) = T.gram d c := fun c d => aux_gram_herm T c d
  simp only [g]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun c _ => ?_))
  ring

theorem aux_hO_sl {D : D7} (S T : HSp D) (a : AE D) (x y : WO S T) : hO S T (a • x) y = a * hO S T x y := by
  unfold hO
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))))
  have e : (a • x : WO S T) s p = a * x s p := rfl
  rw [e]; ring

theorem aux_hO_sr {D : D7} (S T : HSp D) (a : AE D) (x y : WO S T) : hO S T x (a • y) = cA D a * hO S T x y := by
  unfold hO
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))))
  have e : (a • y : WO S T) r q = a * y r q := rfl
  rw [e, map_mul]; ring
end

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
open GlobalTheory GlobalTheory.PlaceModel
open GlobalTheory.DualPairCheck (cA_incA gram_star trace_cA star_purely_imaginary_eq_neg)
open GlobalTheory.WeilUnramifiedCompare (mem_hermitianStandardLattice_iff_pairing_integral hT_coord intAf_mul)
variable {D : D7} (S T : HSp D)
theorem _root_.solution (x y : WO S T) : symplO S T y x = -symplO S T x y  := by
  letI := D.host.cmStar
  unfold symplO
  have h1 : hO S T y x = cA D (hO S T x y) := (aux_hO_herm S T x y).symm
  have hx : cA D (incA D D.host.xi0) = - incA D D.host.xi0 := by
    rw [aux_cinc]
    have : star D.host.xi0 = - D.host.xi0 := GlobalTheory.DualPairCheck.star_purely_imaginary_eq_neg D
    rw [this, map_neg]
  have h2 : incA D D.host.xi0 * hO S T y x = - cA D (incA D D.host.xi0 * hO S T x y) := by
    rw [h1, map_mul, hx, neg_mul, neg_neg]
  rw [h2, map_neg, GlobalTheory.DualPairCheck.trace_cA]

