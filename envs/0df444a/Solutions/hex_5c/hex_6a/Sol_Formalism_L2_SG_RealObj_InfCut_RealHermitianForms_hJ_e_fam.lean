-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.RealHermitianForms.hJ_e_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:11:47.378102+00:00
-- url     : https://prove2.me/submissions/7789deb4-72f4-4306-a6b8-d0a9c7fdbf50

import Mathlib
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_e8.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RealHermitianForms
import Theorems.hex_3b.hex_a2.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_fam_last
import Theorems.hex_06.hex_c9.Thm_Formalism_L2_SG_RealObj_InfCut_RealHermitianForms_fam_cs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
variable {n r : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
theorem _root_.solution (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (hee : ∀ a b, hJ ε (e a) (e b) = 0)
    (hez : ∀ a, hJ ε (e a) z = 0) (c : Fin r) (b : Fin (r + 1)) : hJ ε (e c) (fam e z b) = 0 := by
  induction b using Fin.lastCases with
  | last => rw [fam_last]; exact hez c
  | cast a => rw [fam_cs]; exact hee c a
end Formalism.L2.SG.RealObj.InfCut.RealHermitianForms
