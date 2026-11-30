-- Prove2me | solution 1 for GlobalTheory.JR.SplitEt.norm_pi_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T18:09:45.632902+00:00
-- url     : https://prove2.me/submissions/31cc76d5-b104-4457-b2b1-502a3f392673

import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_ec.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitEtaleHermitianPairIsometry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.SplitEt
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]
  [Unram F E]
namespace GlobalTheory.JR.SplitEt
theorem _root_.solution (r : ℕ) (y : Fin r → E) (i : Fin r) :
    Algebra.norm (Fin r → F) y i = Algebra.norm F (y i) := by
  have h2 : Module.finrank F E = 2 := Unram.finrank_eq
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  classical
  let b := Module.finBasis F E
  let B := Module.Basis.ofEquivFun (piCoord b r)
  have hB : ∀ k, B k = fun _ => b k := by
    intro k; rw [Module.Basis.coe_ofEquivFun]; funext i; simp [piCoord, Pi.single_apply, ite_apply, ite_smul]
  have hBr : ∀ z k, B.repr z k = fun i => b.repr (z i) k := fun z k => by
    rw [Module.Basis.ofEquivFun_repr_apply]; rfl
  rw [Algebra.norm_eq_matrix_det B, Algebra.norm_eq_matrix_det b]
  rw [show (det (Algebra.leftMulMatrix B y)) i = Pi.evalRingHom (fun _ => F) i (det _) from rfl, RingHom.map_det]
  congr 1
  ext k l
  simp [RingHom.mapMatrix_apply, Algebra.leftMulMatrix_eq_repr_mul, hB, hBr]
end GlobalTheory.JR.SplitEt
