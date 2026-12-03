-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.Sm.cd_ysco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:01:36.595074+00:00
-- url     : https://prove2.me/submissions/1dce5c4f-858f-42f6-8872-59923df81736

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_8b.hex_68.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_hco
import Theorems.hex_a5.hex_b3.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_xco
import Theorems.hex_b3.hex_89.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_contDiffAt_dual_coordinates
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_aa.hex_27.Thm_Formalism_FourierDecayAlt_P_Mx6_generic
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
section generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {m n : Type*} [Fintype m] [Fintype n]
variable [DecidableEq m]
end generic
section specific
variable {r : ℕ} (T T' : ℝ)
variable (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T') (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU
end specific
section co
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r : ℕ}
private theorem contDiffAt_smul_of_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {c : E → ℂ}
    {v : E → F} (hc : ContDiffAt ℝ ∞' c x) (hv : ContDiffAt ℝ ∞' v x) :
    ContDiffAt ℝ ∞' (fun y => c y • v y) x := by
  have h : ContDiff ℝ ∞' (fun p : ℂ × F => p.1 • p.2) :=
    (contDiff_smul (𝕜 := ℂ) (F := F)).restrict_scalars ℝ
  exact h.contDiffAt.comp x (hc.prodMk hv)
end co
section coSpecific
variable {r : ℕ} (T T' : ℝ) (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T')
  (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU
end coSpecific
end
end Formalism.FourierDecayAlt.P.PBI.Sm
namespace Formalism.FourierDecayAlt.P.PBI
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBI.Sm
end Formalism.FourierDecayAlt.P.PBI
end

set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {r : ℕ} (T T' : ℝ) (Z0 : G.Mat (r + 1)) (hT : 0 < T) (hT' : 0 < T')
  (hU : 0 < gPoly (T * T') (Matrix.of Z0))
include hT hT' hU
namespace Formalism.FourierDecayAlt.P.PBI.Sm
theorem _root_.solution (b : Fin r) : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => ysco T T' (Matrix.of Z) b) Z0 := by
  unfold ysco
  exact (contDiffAt_dual_coordinates T T' Z0 hT hT' hU b).sub (contDiffAt_smul_of_contDiffAt contDiffAt_const (ContDiffAt.sum fun c _ =>
    contDiffAt_smul_of_contDiffAt (cd_hco T' (contDiffAt_dual_coordinates T T' Z0 hT hT' hU b) (contDiffAt_dual_coordinates T T' Z0 hT hT' hU c))
      (cd_xco T T' Z0 hT hT' hU c.castSucc)))
end Formalism.FourierDecayAlt.P.PBI.Sm
