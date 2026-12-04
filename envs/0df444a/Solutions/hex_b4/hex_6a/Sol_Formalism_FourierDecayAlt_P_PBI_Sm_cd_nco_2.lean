-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.Sm.cd_nco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:39:25.274273+00:00
-- url     : https://prove2.me/submissions/fc3cc61e-431e-4630-8b98-6888ebcdeb78

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Theorems.hex_24.hex_49.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_ofReal
import Theorems.hex_fc.hex_cf.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_div
import Theorems.hex_7a.hex_47.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_ph
import Theorems.hex_09.hex_96.Thm_P2M_Formalism_FourierDecayAlt_P_PBI_Sm_cd_sGT__4b0cdcf1dca1
import Theorems.hex_2c.hex_b1.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_pco
import Theorems.hex_aa.hex_27.Thm_Formalism_FourierDecayAlt_P_Mx6_generic
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp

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
theorem _root_.solution : ContDiffAt ℝ ∞' (fun Z : G.Mat (r + 1) => nco T T' (Matrix.of Z)) Z0 := by
  have hs : ((sGT' T T' (Matrix.of Z0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hU hT')).ne'
  unfold nco
  exact contDiffAt_smul_of_contDiffAt (cd_div (cd_ph T T' Z0 hT hT' hU) (cd_ofReal (cd_sGT' T T' Z0 hT hT' hU)) hs)
    (cd_pco T T' Z0 hT hT' hU)
end Formalism.FourierDecayAlt.P.PBI.Sm
