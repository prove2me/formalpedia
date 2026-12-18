-- Prove2me | solution 1 for GlobalTheory.dieuBase_isEt_of_isConn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:42:36.645743+00:00
-- url     : https://prove2.me/submissions/fc3cb273-7794-456a-8f2e-59f4ee4f7aa9

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_11.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtDualOfConn
import Definitions.hex_80.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleDieudonneBaseByCartierDuality
import Theorems.hex_b1.hex_e6.Thm_GlobalTheory_Dieu_exists_etDual_of_conn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
namespace GlobalTheory
theorem _root_.solution :
    ∀ (p : ℕ) [Fact p.Prime] (Bc : GlobalTheory.Dieu.Base p (fun _ _ G => G.IsConn)),
      ∃ Be : GlobalTheory.Dieu.Base p (fun _ _ G => G.IsEt), Be.EtDual Bc :=
  fun p _ Bc => GlobalTheory.Dieu.exists_etDual_of_conn p Bc
end GlobalTheory
