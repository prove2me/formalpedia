-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Twist.coe_invMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:57:21.907933+00:00
-- url     : https://prove2.me/submissions/4eef78cb-5456-4ef8-8d94-2c00c290e15f

import Mathlib
import Definitions.hex_a1.hex_81.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalModulus
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Definitions.hex_6f.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalPoisson

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Matrix
  GroundTheory.Global GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
  GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1000
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.GJGlobal.Twist
namespace GroundTheory.Automorphic.GJGlobal.Twist
theorem _root_.solution (g : GL (Fin n) 𝔸[K]) :
    (invMod g : ℝ) = ((detModule K n g : ℝ))⁻¹ := by
  rw [invMod, Real.coe_toNNReal _ (inv_nonneg.2 (IdeleGroup.ideleModule K _).2.le)]
  rfl
end GroundTheory.Automorphic.GJGlobal.Twist
