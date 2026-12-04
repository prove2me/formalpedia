-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.capelli_key_second_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:46:39.382547+00:00
-- url     : https://prove2.me/submissions/81e52ce8-3afa-4d1c-a4bf-e4546ae235a8

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_f9.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepABorder
import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
import Theorems.hex_df.hex_b1.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_comb
import Theorems.hex_b3.hex_78.Thm_Formalism_FourierDecayAlt_P_CutMP_CapelliExpansionLemmas_capelli_key_second_term
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_e3.hex_ff.Thm_Formalism_FourierDecayAlt_P_Qx6_signed_double_expansion_block11
import Theorems.hex_be.hex_54.Thm_Formalism_FourierDecayAlt_P_Qx6_stp_uC_succ2
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)
namespace Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
theorem _root_.solution :
    (∑ s : Fin (mdim k r l.succ), ∑ t : Fin (mdim k r l.succ),
      ((((-1 : ℤ) ^ ((s : ℕ) + (t : ℕ)) : ℤ) : ℂ) * xbv k r z' l.succ s) •
        (mulB E l.succ (ho1 l hD) (aY z l.succ t) *
          ∑ w : Fin (mdim k r l.succ - 1), ∑ x : Fin (mdim k r l.succ - 1),
            ((((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ)) : ℂ) •
              (scaledRowVectorOperator E l hD z (skip1 s w) *
                mB E l.succ (ho1 l hD) (skip1 s ∘ skip1 w) (skip1 t ∘ skip1 x) (uC k r l.castSucc Y - 2) *
                (xv k r z' l.succ (skip1 t x) • 1)))) =
      mulB E l.succ (ho1 l hD) (aCi k l) * tB E l.succ (ho1 l hD) z z' Y 1 1 := by
  calc _ = mulB E l.succ (ho1 l hD) (aCi k l) * (∑ s : Fin (mdim k r l.succ), ∑ t : Fin (mdim k r l.succ), ∑ w : Fin (mdim k r l.succ - 1),
          ∑ x : Fin (mdim k r l.succ - 1),
          ((((sg2 s (skip1 s w) * sg2 t (skip1 t x) : ℤ) : ℂ) * xbv k r z' l.succ s *
            xv k r z' l.succ (skip1 t x)) •
            (mulB E l.succ (ho1 l hD) (aYb z l.succ (skip1 s w)) *
              (mulB E l.succ (ho1 l hD) (aY z l.succ t) * mB E l.succ (ho1 l hD) (skip1 s ∘ skip1 w) (skip1 t ∘ skip1 x) (uC k r l.castSucc Y - 2))))) := by
        simp only [Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
        exact capelli_key_second_term hD z z' s t w x _
    _ = mulB E l.succ (ho1 l hD) (aCi k l) * -(∑ w : Fin (mdim k r l.succ), ∑ w' : Fin (mdim k r l.succ), ∑ x : Fin (mdim k r l.succ),
          ∑ x' : Fin (mdim k r l.succ),
          if w ≠ w' ∧ x ≠ x' then (((sg2 w w' * sg2 x x' : ℤ) : ℂ) * (xv k r z' l.succ x' * xbv k r z' l.succ w')) •
            (mulB E l.succ (ho1 l hD) (aYb z l.succ w) * (mulB E l.succ (ho1 l hD) (aY z l.succ x) *
              mB E l.succ (ho1 l hD) (skip2 (min w w') (max w w')) (skip2 (min x x') (max x x')) (uC k r l.castSucc Y - 2))) else 0) := by
        exact congrArg (fun S => mulB E l.succ (ho1 l hD) (aCi k l) * S)
          (comb (fun s => xbv k r z' l.succ s) (fun x => xv k r z' l.succ x)
            (fun w x f b => mulB E l.succ (ho1 l hD) (aYb z l.succ w) * (mulB E l.succ (ho1 l hD) (aY z l.succ x) *
              mB E l.succ (ho1 l hD) f b (uC k r l.castSucc Y - 2))))
    _ = mulB E l.succ (ho1 l hD) (aCi k l) * tB E l.succ (ho1 l hD) z z' Y 1 1 := by
        rw [stp_uC_succ2, signed_double_expansion_block11, neg_neg]
end Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
