-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Bridge.adj_M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:28:21.594599+00:00
-- url     : https://prove2.me/submissions/aa459bc8-afaa-4425-8373-629d7a4d03f2

import Mathlib
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
import Theorems.hex_28.hex_f5.Thm_Formalism_L2_SG_Pf_Bridge_adj_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F F' : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
namespace Formalism.L2.SG.Pf.Bridge
theorem _root_.solution {m : ℕ} (s l : Fin m → ℂ) (hs : ∀ i, s i ≠ 0) (hl : ∀ i, l i ≠ 0) (Z : Matrix (Fin m) (Fin m) ℂ) :
    (Matrix.diagonal s * Z * Matrix.diagonal l).adjugate =
      Matrix.diagonal (fun i => (∏ j, l j) / l i) * Z.adjugate * Matrix.diagonal (fun i => (∏ j, s j) / s i) := by
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, adj_diag s hs, adj_diag l hl, Matrix.mul_assoc]
end Formalism.L2.SG.Pf.Bridge
