-- Prove2me | solution 1 for GlobalTheory.Cyc.norm_natCast_prime_padicComplex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T14:07:01.365941+00:00
-- url     : https://prove2.me/submissions/03e3d27c-e5d4-4262-b065-b89f855ff87b

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc
namespace GlobalTheory.Cyc
namespace _root_.GlobalTheory.Cyc
theorem _root_.solution (l : ℕ) [Fact l.Prime] :
    ‖(l : PadicComplex l)‖ = (l : ℝ)⁻¹ := by
  have h1 := PadicComplex.norm_extends l (algebraMap ℚ_[l] (PadicAlgCl l) l)
  rw [PadicAlgCl.norm_extends, Padic.norm_p, map_natCast] at h1
  rw [← h1]
  norm_cast
end _root_.GlobalTheory.Cyc
end GlobalTheory.Cyc
