-- Prove2me | solution 1 for GlobalTheory.TwTopLaw.br_mul_of_LLz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:22:48.144488+00:00
-- url     : https://prove2.me/submissions/f8eab196-bdb9-4825-b4a0-b462056d1090

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
import Definitions.hex_e5.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopLevelDatumTransformAtTwistPrimeUnderLevels
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwTopLaw
open Matrix
variable {k K : Type} [CommRing k] [Field K]
namespace GlobalTheory.TwTopLaw
theorem _root_.solution {n r d : ℕ} (hn : n = r + d) (A B : Matrix (Fin n) (Fin n) k) (hA : LLz r A) :
    (A * B).submatrix (brI hn) (brI hn) = A.submatrix (brI hn) (brI hn) * B.submatrix (brI hn) (brI hn) := by
  subst hn
  ext s t
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_add, Matrix.mul_apply]
  have h0 : ∑ i : Fin r, A (brI rfl s) (Fin.castAdd d i) * B (Fin.castAdd d i) (brI rfl t) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [hA _ _ (show r ≤ (brI (rfl : r + d = r + d) s).1 from Nat.le_add_right _ _) (show (Fin.castAdd d i).1 < r from i.2), zero_mul]
  rw [h0, zero_add]
  rfl
end GlobalTheory.TwTopLaw
