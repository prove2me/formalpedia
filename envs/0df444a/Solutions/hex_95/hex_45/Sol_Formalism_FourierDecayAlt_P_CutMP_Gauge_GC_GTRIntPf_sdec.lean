-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRIntPf.sdec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:14:54.49494+00:00
-- url     : https://prove2.me/submissions/30027105-adff-4a07-9f1e-6c4ef7ae1bdb

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Definitions.hex_2f.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NotCdomRaiseOfLt
import Definitions.hex_aa.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
import Definitions.hex_79.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommonEigenvectors
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_f7.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRInt
import Theorems.hex_f0.hex_a1.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_GTRIntPf_u_mono
import Theorems.hex_64.hex_33.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_GTRIntPf_u_int
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRIntPf
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRIntPf
theorem _root_.solution (P : M.Par) (hOK : P.OK) :
    SDec (fun j : Fin P.k => ((P.u ((j : ℕ) + 1) : ℝ) : ℂ) - (P.k : ℂ) / 2 + 1 / 2) := by
  intro a b hab
  have hab' : (a : ℕ) < b := hab
  obtain ⟨na, hna⟩ := u_int P hOK ((a : ℕ) + 1) (by omega) (by have := a.isLt; omega)
  obtain ⟨nb, hnb⟩ := u_int P hOK ((b : ℕ) + 1) (by omega) (by have := b.isLt; omega)
  have hm := u_mono P hOK ((a : ℕ) + 1) (by omega) ((b : ℕ) - a) (by have := b.isLt; omega)
  rw [show (a : ℕ) + 1 + ((b : ℕ) - a) = (b : ℕ) + 1 by omega] at hm
  have hba : (1 : ℝ) ≤ (((b : ℕ) - (a : ℕ) : ℕ) : ℝ) := by
    have : 1 ≤ (b : ℕ) - (a : ℕ) := by omega
    exact_mod_cast this
  have hdiff : P.u ((a : ℕ) + 1) - P.u ((b : ℕ) + 1) = ((na - nb : ℤ) : ℝ) := by
    push_cast; linarith
  have hge : (1 : ℤ) ≤ na - nb := by
    have : (1 : ℝ) ≤ ((na - nb : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨(na - nb - 1).toNat, ?_⟩
  have hN : (((na - nb - 1).toNat : ℕ) : ℤ) = na - nb - 1 := Int.toNat_of_nonneg (by omega)
  have hNR : (((na - nb - 1).toNat : ℕ) : ℝ) = ((na - nb : ℤ) : ℝ) - 1 := by
    have := congrArg (fun x : ℤ => (x : ℝ)) hN
    push_cast at this ⊢
    linarith
  have hNC : (((na - nb - 1).toNat : ℕ) : ℂ) = (((((na - nb - 1).toNat : ℕ) : ℝ)) : ℂ) := by push_cast; rfl
  rw [hNC, hNR, ← hdiff]
  push_cast
  ring
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTRIntPf
