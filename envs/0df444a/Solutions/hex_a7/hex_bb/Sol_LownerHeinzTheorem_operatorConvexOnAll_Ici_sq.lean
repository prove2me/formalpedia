-- Prove2me | solution 1 for LownerHeinzTheorem.operatorConvexOnAll_Ici_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:00:47.422333+00:00
-- url     : https://prove2.me/submissions/9fd68016-b6e5-4054-a49e-86f7757e899d

import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_7d.hex_8b.Def_Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy
import Theorems.hex_10.hex_2f.Thm_LownerHeinzCore_Spectral_operatorConvexOn_rpow_Ici
import Theorems.hex_97.hex_6b.Thm_LownerHeinzCore_operatorConvexOn_rpow_Ici
import Theorems.hex_c6.hex_29.Thm_LownerHeinzTheorem_operatorConvexOn_rpow_Ici


set_option autoImplicit true
open CFC
open LownerHeinzTheorem
universe u
namespace LownerHeinzTheorem
theorem _root_.solution :
    OperatorConvexOnAll.{u} (Set.Ici 0) (fun x : ℝ ↦ x ^ (2 : ℕ)) := by
  intro K _ _ _ _
  simpa only [Real.rpow_two] using
    (operatorConvexOn_rpow_Ici (ℋ := K) 2 (by constructor <;> norm_num))
end LownerHeinzTheorem
