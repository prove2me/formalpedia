-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_bData_nonempty_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:23.28895+00:00
-- url     : https://prove2.me/submissions/d15864b1-67dc-4ceb-a800-fd889dfc499a

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_34.hex_35.Thm_Formalism_MainNotions_S_Inh_amp_isKFinCoefH_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (Ch Cg : ℝ) (T T' : ℕ) (b dist : ℝ)
    (h : ∀ v : D.what₂.Tau, ∃ L : LocBessel D.R.k D.R.rS,
      LocOk D Ch Cg L (lamSH D.R (D.hc v)) (kaRe D) b (kaRe D) ∧ l1 L.lam (lamSH D.R (D.hc v)) ≤ dist ∧
      (Tz D.R.k D.R.rS L.z = T ∧ Tz D.R.k D.R.rS L.z' = T') ∧
      ∃ μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ, IsSection D.R.k D.R.rS L.z L.z' μsec) :
    Nonempty (BData D Ch Cg T T' b dist) := by
  choose L hL using h
  choose μsec hμ using fun v => (hL v).2.2.2
  exact ⟨{ L := L, f := fun v _ => 0, μsec := μsec, hL := fun v => (hL v).1, hnear := fun v => (hL v).2.1, hcoef := fun v => amp_isKFinCoefH_zero (L v), hsec := hμ, hT := fun v => (hL v).2.2.1 }⟩
end Formalism.MainNotions.S.Inh
