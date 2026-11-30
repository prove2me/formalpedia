-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_closed_b817f51e510f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:04.867033+00:00
-- url     : https://prove2.me/submissions/2d452d9c-07a2-4a11-8372-a1d3dd36cd2b

import Mathlib
import Definitions.hex_5a.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsLineEigenvalue
import Definitions.hex_1c.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PVecAtNeZero
import Definitions.hex_62.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineEigenvalue
import Theorems.hex_57.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineEigenvalue_proof_66015f12a39d
import Theorems.hex_a8.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_VecAtNeZero_proof_8dea7b49204d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix
noncomputable section
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [NumberField E]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
namespace LineEigenvalue
theorem _root_.solution (h : HermitianForm F E W) (v : Basis ι E W) :
    LineEigenvalue.Statement h v :=
  LineEigenvalue.proof h v (VecAtNeZero.proof v)
end LineEigenvalue
end GroundTheory.Heights₂.Heights.FiniteCovolume
