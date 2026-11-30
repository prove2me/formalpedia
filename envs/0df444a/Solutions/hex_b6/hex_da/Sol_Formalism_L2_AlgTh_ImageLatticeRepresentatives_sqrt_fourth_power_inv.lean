-- Prove2me | solution 1 for Formalism.L2.AlgTh.ImageLatticeRepresentatives.sqrt_fourth_power_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:22:11.106324+00:00
-- url     : https://prove2.me/submissions/592ca6cb-36bc-4fc4-b1a2-a07d57e46a55

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps IsSemiChar imgLat Th alphaQ opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData TripleData tripleMu)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.ImageLatticeRepresentatives
variable {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.L2.AlgTh.ImageLatticeRepresentatives
theorem _root_.solution (r : ℕ) :
    ((Real.sqrt ((r ^ 4 : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ = (((Real.sqrt r : ℝ) : ℂ)⁻¹) ^ 4 := by
  have h1 : Real.sqrt ((r ^ 4 : ℕ) : ℝ) = (Real.sqrt r) ^ 4 := by
    rw [show ((r ^ 4 : ℕ) : ℝ) = ((r : ℝ) ^ 2) ^ 2 by push_cast; ring, Real.sqrt_sq (by positivity),
      show (Real.sqrt r) ^ 4 = ((Real.sqrt r) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]
  rw [h1]
  push_cast
  rw [inv_pow]
end Formalism.L2.AlgTh.ImageLatticeRepresentatives
