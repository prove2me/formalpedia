-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SkewHermitianParts.complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:41:27.661201+00:00
-- url     : https://prove2.me/submissions/18fd37d8-6919-470c-89a8-43cde1902d45

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Theorems.hex_1a.hex_43.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_complete0
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_mdim_last
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.SkewHermitianParts
open AnisotropicColumnSums
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.SkewHermitianParts
theorem _root_.solution {x : Fin (2 * r + k + 1) → ℂ} {Bs : Fin k → Fin (2 * r + k + 1) → ℂ} (hx : inWb k r x)
    (hxx : herm (Hpk k r) x x ≠ 0) (hB : IsFrameOf k r [x] Bs) {v : Fin (2 * r + k + 1) → ℂ} (hv : inWb k r v) :
    v = ∑ b, herm (Hpk k r) v (Bs b) • Bs b + (herm (Hpk k r) v x * (herm (Hpk k r) x x)⁻¹) • x := by
  conv_lhs => rw [complete0 hx hxx hB hv]
  rw [← Equiv.sum_comp (finCongr (mdim_last (k := k) (r := r)).symm), Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp [bcol, nrm]
  · simp [bcol, nrm]
end Formalism.FourierDecayAlt.P.SkewHermitianParts
