-- Prove2me | solution 1 for GlobalTheory.RealPar.DerivedAdjoint.adjZ_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:15:17.77705+00:00
-- url     : https://prove2.me/submissions/8bb20b85-7b47-4169-b4ea-b96295e888d2

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix
noncomputable section
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.DerivedAdjoint
variable {p q : ℕ}
namespace GlobalTheory.RealPar.DerivedAdjoint
theorem _root_.solution (c : ℂ) (X : Mat p q) : adjZ (c • X) = star c • adjZ X := by
  unfold adjZ
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
end GlobalTheory.RealPar.DerivedAdjoint
