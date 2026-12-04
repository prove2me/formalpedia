-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.heckeAct_liftEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:59:02.988321+00:00
-- url     : https://prove2.me/submissions/920a0695-f343-4630-8c70-8957d94449f4

import Mathlib
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Definitions.hex_1b.hex_8d.Def_GroundTheory_AutomorphicForms_HeckeAlgebraLevel
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator
import Theorems.hex_60.hex_00.Thm_GroundTheory_Automorphic_GL2Classical_heckeSum_liftEquiv
import Theorems.hex_28.hex_6b.Thm_GroundTheory_Automorphic_mem_fixedVectors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped Pointwise MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {k : ℤ}
variable (N : ℕ) [NeZero N] (p : ℕ) [NeZero p]
variable [Fact p.Prime]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution [MeasurableSpace (FiniteAdelicGL ℚ 2)] [BorelSpace (FiniteAdelicGL ℚ 2)]
    (μ : Measure (FiniteAdelicGL ℚ 2)) [μ.IsHaarMeasure]
    (f : SlashInvariantForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    heckeAct μ finRightRep ((heckeSet N p).indicator fun _ => (1 : ℂ)) (liftEquiv N k f : AdelicGL ℚ 2 → ℂ) =
      (((μ.real (Gamma0Level N : Set (FiniteAdelicGL ℚ 2)) : ℝ) : ℂ) * heckeConst p k) •
        (liftEquiv N k (heckeSlash N p k f) : AdelicGL ℚ 2 → ℂ) := by
  rw [heckeAct_heckeSet N p μ (liftEquiv N k f).2.mem_fixedVectors, heckeSum_liftEquiv, smul_smul]
end GroundTheory.Automorphic.GL2Classical
