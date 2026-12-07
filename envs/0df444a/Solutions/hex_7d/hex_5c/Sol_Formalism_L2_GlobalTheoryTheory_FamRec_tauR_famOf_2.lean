-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.tauR_famOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:49:13.262468+00:00
-- url     : https://prove2.me/submissions/e72d71bb-b0bf-43fe-bea2-eb3fdee287dd

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_15.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_ramE_eq
import Theorems.hex_84.hex_11.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_ramIdx_pos__3b21bd58e338
import Theorems.hex_b8.hex_16.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauZ_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
variable (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hτ : TauNat L) (z : slopeLatticeData.FinPl D.what₂.LL) : (famOf L m A).tauR z = L.tau (plB D z) := by
  show (tauZ L z : ℝ) / LChain2.ramE z = _
  rw [tauZ_nat L hτ, ramE_eq]
  field_simp [(ramIdx_pos' (plB D z)).ne']
end Formalism.L2.GlobalTheoryTheory.FamRec
