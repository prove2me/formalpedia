-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsPCount.res_Ep_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:29:28.693485+00:00
-- url     : https://prove2.me/submissions/aa73da86-e1b2-4d30-9ebc-e9f64ca49e4b

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
import Theorems.hex_2c.hex_53.Thm_Formalism_L2_SG_Pf_AllRowsPCount_res_coeff
import Theorems.hex_bf.hex_20.Thm_Formalism_L2_SG_Pf_AllRowsPCount_res_mul
import Theorems.hex_2c.hex_49.Thm_Formalism_L2_SG_Pf_AllRowsPCount_Ep_supp
import Theorems.hex_5a.hex_78.Thm_Formalism_L2_SG_Pf_AllRowsPCount_Ep_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
open Classical
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr Formalism.L2.SG.Pf.AllRowsWt
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA
variable {D : D7} (P : G0g D.nd) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ)
  (p : (Σ k : Fin 2, D.nd.PlG k) → Prop)
namespace Formalism.L2.SG.Pf.AllRowsPCount
theorem _root_.solution : res (Sub p) (Ep P ψ p) * res (Sub p) (Ep P ψ p) = res (Sub p) (Ep P ψ p) := by
  ext h
  rw [← res_mul _ _ (Ep_supp P ψ p) h, Ep_idem, res_coeff]
end Formalism.L2.SG.Pf.AllRowsPCount
