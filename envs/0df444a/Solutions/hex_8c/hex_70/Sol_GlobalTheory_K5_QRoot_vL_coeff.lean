-- Prove2me | solution 1 for GlobalTheory.K5.QRoot.vL_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:46:36.998091+00:00
-- url     : https://prove2.me/submissions/7b945f0d-a962-4607-ba42-836ddbcf6a26

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
namespace GlobalTheory.K5.QRoot
theorem _root_.solution (a : Lau p) (i : ℤ) : (vL p n a).coeff ((p : ℤ) ^ n * i) = a.coeff i := by
  show (HahnSeries.embDomain _ a).coeff (mulN p n i) = _
  exact HahnSeries.embDomain_coeff
end GlobalTheory.K5.QRoot
